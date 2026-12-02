#!/usr/bin/env python3
"""rvv_ptr_lower: deterministic, rule-based pointer/A-normal-form lowering of RVV
intrinsic code, so that QCP never sees an RVV vector passed or returned by value.

The tool is type-directed: it asks clang (the pinned zig clang 20) for the typed
AST of the original file and decides every rewrite from AST node kinds and from
whether a type is an RVV builtin type (`__rvv_*_t`).  It never guesses from text.
Every construct outside the rule set aborts with an explicit rejection; nothing is
silently skipped.  Only statements that involve RVV values are edited; all other
bytes of the file (comments, formatting, macros) are copied unchanged.

Rules (see README.zh-CN.md for the full table and the semantic argument):
  R1  T v = f(args);           ->  T v; qcp_p_f(&v, args');
  R2  T v = u;                 ->  T v; qcp_p_copy_T(&v, &u);
  R3  v = f(args);   (v not a direct vector argument of f)
                               ->  qcp_p_f(&v, args');
  R4  v = f(args);   (v is a direct vector argument of f)
                               ->  T t; qcp_p_f(&t, args'); qcp_p_copy_T(&v, &t);
  R5  v = u;                   ->  qcp_p_copy_T(&v, &u);
  R6  nested vector-valued call g(...) used as an argument
                               ->  lifted, in left-to-right order, into a fresh
                                   temporary declared just before the statement
  R7  vector argument that is a variable u  ->  &u
  R8  intrinsic call with a non-vector result (store, scalar move, ...) whose
      arguments involve vectors  ->  qcp_p_f(args')   (still an expression)
  R9  statement that becomes several statements and is the direct body of
      if/else/for/while/do      ->  wrapped in { ... }
  R10 `if`/`switch` condition that needs lifting  ->  lifted statements are
      inserted immediately before the `if`/`switch` (condition evaluated once)
  R11 `const` on a vector local declared by R1/R2 is dropped (the variable is
      now initialised through a pointer); recorded per occurrence.
  R23 (v1.6, all ISAs) `T v = *p++;` / `x = *p++;` (p a plain local, single site)
                               ->  `T v = *p; p += 1;` (`--p`, `++p`, `p--` likewise;
                                   C11 6.5.2.4); anything else is rejected (R23)
  R23b (v1.11): see below the R24 entry
  R25 (v1.7, only with --entry F) delete the main file's functions outside F's call graph;
      address-taken and attribute-pinned functions (and their callees) are kept
  R26 (v1.7, --isa hvx) `*(T*)&v` (v a local vector variable, T a char class or the
      element type, offset 0, read only)  ->  qcp_p_lane0_<class>_<T>(&v); every other
      `&v` of a vector is rejected
  R27 (v1.8, all ISAs) asm statement with an empty template, input operands only (no outputs,
      clobbers or goto labels) and side-effect-free, non-volatile operand expressions
      (e.g. XNN_FORCE_REALIZATION)  ->  empty statement; also when the statement is the whole
      body of a function-like macro, whose invocation is then replaced; anything else
      is rejected as before (ASM, or MACRO inside a macro expansion)
  R28 (v1.9, all ISAs) hexadecimal floating literal of the main file  ->  its exact decimal
      expansion, suffix and type kept; the value is read back and compared bit for bit, a
      literal that is not exactly representable in its type (float with `f`, double without
      suffix) is rejected (R28); long double is rejected
  R29 (v1.9, x86) a pure call nested in the arguments of another call  ->  lifted depth-first
      into `const T qcpv_hN = g(...);` in the same compound statement; memory-writing calls
      stay outermost; under `?:`, `&&`, `||`, comma, `sizeof`, in control statements, next to
      other side effects or with an unknown/impure nested callee the statement is rejected (R29)
  R30 (v1.9, x86; other ISAs by config switch, default off) call with by-value vector variable
      arguments  ->  `/*@ where <param>=&<var>, ... */` before the `;` (comment only, token
      sequence self-checked); an argument that is not a plain variable is rejected (R30);
      on x86 R30 replaces R22
  R31 (v1.10, x86, X-C) by-value vector call  `T v = f(a, b, imm);`  ->  `T v; qcpo_f(&v, &a, &b, imm);`;
      `v = f(..)` -> `qcpo_f(&v, ..)`, or `{ T t; qcpo_f(&t, ..); qcp_copy_T(&v, &t); }` when v is an
      operand; store-class calls take `&v` for vector arguments; macro intrinsics are one operation.
      Rejected: vector calls in control headers or under ?:, &&, ||, comma, sizeof; addresses of
      vector variables outside these forms; vector-typed expressions of any other kind; other
      declarators next to a vector declarator; vector fields and file-scope vector variables
  R32 (v1.10, x86, X-C) vector copy `T d = s;` / `d = s;`  ->  `T d; qcp_copy_T(&d, &s);` /
      `qcp_copy_T(&d, &s);`; self-assignment is rejected
  R24 (v1.10, x86, X-C) static function defined in the unit with a by-value vector parameter or
      result  ->  `const T *qcpp_x` parameters, `T *qcp_r` first parameter, `return e;` ->
      `*qcp_r = e; return;`, call-site vector arguments `&var`; writes to a vector parameter,
      external linkage, address-taken functions are rejected.  X-C runs after R29 and replaces
      R30 (and R21/R22 are not needed) on x86; `enable_xc` is x86-only.
  R23b (v1.11, all ISAs) R23 generalised: several `*p++`-like sites per statement (each pointer a
      distinct plain local occurring once), sites inside call arguments (`h(*p++, 2)`), a site on
      the left of `=` (`*a++ = *b++;`), multi-declarator declarations with exactly one site per
      declarator; all updates follow (post) or precede (pre) the statement in site order.  Sites
      under `?:`, `&&`, `||`, comma, sizeof, in callee position, in control headers stay rejected
      (NEON maxpool/argmaxpool).
  R33 (v1.11, x86, `--preprocessed`, needs enable_xc) in-unit intrinsic wrapper definitions (static
      or inline, always_inline, name in pure_regex/heap_write_regex, a by-value vector in the
      signature, not the entry) are deleted after the redirect, so their bodies (builtins, casts) are
      never lowered; calls to them are operations.  Inert without enable_xc.
  R37 (v1.11, --isa hvx) vector store `*((VT *)p) = v;`  ->  `qcp_p_store_VT_elem(p, &v);` (p a
      non-const pointer to a char class or void, no vector code and no side effect in p; v a variable,
      an intrinsic call or a load, lifted to a temporary first).
  R38 (v1.12, X-C) declared-only by-value-vector prototypes (and their contract comments) that
      are unreferenced after X-C are deleted, so the post-check sees no by-value vector.
  v1.12 also: X-C runs for --isa neon (qcp_neon_ptr_ops*.h, host header <arm_neon.h>); the
      X-C pointer-form exemption (`xc_ptrform`): the `&v` argument of a declared-only callee whose
      name matches heap_write_regex and whose parameter is `const V *` (e.g. qcp_vst1q_f32) is
      neither an escaping address nor a by-value use; `pure_extra` names declared-only callees
      (neon: __assert_fail) that are treated as pure; neon heap_write_regex includes ^qcp_vst.
      HVX has no X-C: it keeps the Lowerer path (qcp_p_* ops), where in-unit by-value helpers are rejected (VECPARAM).
  v1.11 also: R20 candidates are all-static (inline or always_inline) functions; R31 rejects a vector
  field record only if it is mentioned; the X-C implicit-declaration postcheck detects a callee that
  is not a TU-level declaration with type `int ()`; NEON `enable_r29: true` with a NEON pure_regex:
  intrinsics that expand to `__extension__ ({..})` macros are logical macro calls (macro-local
  assignments are exempt, effect-free function-like macros such as UINT32_C are plain); the R29
  visit skips macro-expansion bodies; a statement whose only nesting is a macro inside macro
  arguments is left untouched (no event), and rejected if something visible would be lifted.
  --isa hvx: the same pointer lowering for HVX_Vector/HVX_VectorPair; Q6_* forwarding
  macros and xnn_* header wrappers are operations (wrapper bodies are not lowered).
  Rejections: vector calls in loop conditions/increments/for-init, in operands of
  &&, ||, ?:, or comma (other than the first), side effects inside a lifted call's
  arguments, vector-typed function parameters/returns, non-intrinsic calls taking
  vectors, vector expressions of any other kind, and anything inside a macro
  expansion that would need rewriting.
  v1.14 (R34, R39-R42 are v1.13; see README.zh-CN.md for their rows):
  R43 (all ISAs, in the R28 stage) decimal floating literal without digits after the point
      (`0.f`, `1.e3f`, `2.`)  ->  a `0` is inserted after the point; same token value and type
      (QCP prints the real literal of `-0.f` as `(0.)`, which Coq cannot lex)
  R44 (NEON) uninitialised tuple local `T xN_t v;`, used only as `v.val[k]` (constant k) and as a
      whole argument of vqtbl*/vqtbx*/vtbl*/vtbx*  ->  N component locals `v_0..v_{N-1}`; the
      callee prototype's tuple parameters become N component parameters (prototype in the main
      file, no body); every other use, or any reference to the callee that is not converted, rejects
  R45 (all ISAs, before normalisation) function-local `static const float/double NAME[N] = {literals};`
      ->  file-scope `static const T qcp_<fn>_NAME[N]` before the function (a leading
      XNN_ALIGN(n) and the initialiser's trailing comma are dropped); address escape or a
      non-literal initialiser rejects (R45); other element types stay with R17
  R46 (x86 and NEON R29/R30/X-C) a function-like macro intrinsic written inside the arguments
      of another macro intrinsic is located in the main file's text (name and order, argument tokens
      verified) and handled like a nested call: lifted by R29 when pure; if it cannot be located
      the statement is rejected with the reason
  v1.22:
  R54 (--isa hvx) vector loads/stores `*((VT *)p)` through pointers to uint32_t/int32_t/int/float (as for char classes): element-typed library names
  R55 (non-preprocessed) `v = M(v);` with `#define M(x) x` in the main file (v a non-volatile non-aggregate variable)  ->  `;`
  R56 (non-preprocessed) `#define A(p..) F(p..)` in the main file (F a declared function, not a macro): uses `A(e..)` -> `F(e..)`
  R57 (R29 extension) `*E = (T) f(g(..));` with an effect-free `E`: the nested pure calls are lifted like for `x = f(g(..))`
  R67 (v1.23.9, opt-in, --hvx-typed-uvector, hvx only) `*(HVX_UVector*)E` with E a pointer to a 16/64-bit integer: byte-pointer lowering\n  R64b (v1.23.9) with --local-aligned-sidefile: `aligned(N) static const` local arrays with initialiser (then R17/R45) keep their alignment record\n  --lp64-view (v1.23.8, opt-in, hvx only, [VEKTO-M-ilp32]) R66 judges integer widths by QCP's LP64 view of the HVX unit; recorded in the result JSON\n  R17b (v1.23.7, opt-in, --trust-intrinsic-vocabulary, x86 --preprocessed) R17/R45 accept a body-less `_mm*` callee that the system intrinsic headers declare\n      with a pointer-to-const at the array's argument position (no pointer result)\n  R66 (v1.23.5, opt-in, --u64-conv-provider) `(ptrdiff_t|long long|int64_t) E`, E 64-bit unsigned -> `qcp_conv_u64_s64(E)` (QCP-017)\n  R65 (v1.23.4, opt-in, --unsigned-intptr-arith) `(intptr_t) p + e` with e unsigned and as wide -> `(uintptr_t) p + e` (QCP rejects the signed conversion)\n  R62-R64 (v1.23.3, opt-in) --drop-always-inline / --drop-fallthrough-attr / --local-aligned-sidefile: GNU attributes that QCP cannot parse are\n      removed (aligned(N) of a local array is recorded in <stem>.alignments.json, never dropped silently)\n  R61 (v1.23.2, opt-in, --drop-vector-self-assign) `v = v;` of an unqualified local vector variable is deleted (empty statement)
  R60 (v1.23.1, opt-in, --brace-case-body) the expression statement directly after `case N:`/`default:` is wrapped in `{ }` (for R23)
  R59 (v1.23, opt-in, --alpha-rename-shadowed) block-scope locals that shadow a local/parameter of an enclosing scope
      -> `<name>__s<depth>` (with all uses); refused for macros, static locals, labels/goto, address-of, unrecognised tokens
  R58 (opt-in, --do-while-normalise) `do { S } while (C);` -> `while (1) { S if (!(C)) break; }` (no `continue` bound to the loop, no capture of C by S)
  v1.18:
  R51 (all ISAs, before R23) `__builtin_expect(e, c)` / `__builtin_expect_with_probability(e, c, p)` -> `(e)` when the callee is clang's implicit
      builtin declaration, c (p) are constant expressions, e has an integer, bool or pointer type and the call is a condition (if/while/do/for/?:,
      operand of !, &&, ||, or of ==/!= with an integer literal); any other use is rejected (R51); macro-spelled calls are left alone
  v1.17:
  R49 (all ISAs, before R23) `restrict` inside the type name of an explicit cast is deleted at every pointer level
      (`(const float**restrict) e` -> `(const float**) e`); declarations, parameters, typedefs keep their restrict; const, volatile
      and the pointer levels are unchanged, the types of all casts are compared after the rewrite (C11 6.5.4p5, 6.7.3p8)
  v1.16:
  R48 (all ISAs, before R23) `T *r = cond ? *cur++ : fb;` (single pointer local in a compound statement, `cur` an
      ordinary non-volatile local whose address is never taken, `cond` and `fb` side-effect-free and mentioning
      neither `cur` nor `r`, no top-level qualifier on `r`, nothing from a macro)  ->  `T *r;` and
      `if (cond) { r = *cur; cur += 1; } else { r = fb; }` (C11 6.5.15p4, 6.5.2.4); a conditional initialiser with a
      `*p++`-like dereference in a branch that is not exactly this shape is rejected (R48)
  v1.15:
  R47 (X-C, x86 and NEON) a vector local declared without initialiser whose first reference (in
      evaluation order) is a read `T v;  ... f(v) ...`  ->  `T v; qcpo_vindet_<elem><lanes>(&v);`
      (after the declaration). MODELLING ASSUMPTION, not an equivalence: the read of an
      indeterminate value is modelled as "some arbitrary value" (C11 6.2.6.1p5, 6.7.9p10; under
      6.3.2.1p2 the read may be undefined behaviour). Applies only to a first read that sits in a
      direct child statement of the declaring block (no control flow); any other use of the
      variable (address, member, sizeof, macro body) or an unknown element type rejects (R47).
"""
import argparse
import hashlib
import json
import os
import re
import struct
import subprocess
import sys
import tempfile
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

TOOL_VERSION = "rvv_ptr_lower 1.23.10"
HERE = Path(__file__).resolve().parent


def find_repo():
    """Repository root = the directory holding the pinned toolchain (config paths are
    relative to it). $RVV_PTR_LOWER_REPO overrides; otherwise search upwards from the
    tool directory (tools/rvv_ptr_lower inside the repo, or a copy below it)."""
    env = os.environ.get("RVV_PTR_LOWER_REPO")
    if env:
        return Path(env).resolve()
    for d in HERE.parents:
        if (d / "research/sol-pipeline-comparison-20261030/tools/ziglang/zig").exists():
            return d
    return HERE.parents[1]


REPO = find_repo()
PTR_PREFIX = "qcp_p_"
TEMP_PREFIX = "qcpv_t"
RVV_TYPE = re.compile(r"^(?:const\s+|volatile\s+)*(__rvv_\w+_t)$")


class Reject(Exception):
    def __init__(self, rule, message, node=None):
        super().__init__(message)
        self.rule = rule
        self.message = message
        self.node = node


# ----------------------------------------------------------------------------
# clang AST acquisition


def cfg_for(cfg, isa):
    """Merge the ISA-specific parse settings (config 'isa' section) over the top level."""
    out = dict(cfg)
    out.update(cfg.get("isa", {}).get(isa, {}))
    out["_isa"] = isa
    return out


def resolve_include(inc):
    """Config include paths are relative to the repository root; '@tool/x' is relative
    to the tool directory."""
    return HERE / inc[len("@tool/"):] if inc.startswith("@tool/") else REPO / inc


R33_DROP = [frozenset()]   # R33: in-unit intrinsic wrapper definitions that X-C deletes; the other rules skip their bodies
LENIENT = [False]   # parse accepting calls of undeclared functions (X-C output refers to the contract library's qcpo_* names)


def clang_command(cfg, profile, src, preprocessed=False):
    cmd = [str(REPO / cfg["clang"][0])] + cfg["clang"][1:]
    lenient = ["-Wno-implicit-function-declaration"] if LENIENT[0] else []
    if preprocessed:
        # self-contained, already preprocessed unit: no system/user include path, no prelude
        pre = [x for h in PRE_INCLUDES for x in ("-include", h)]
        return cmd + cfg["target_flags"] + lenient + ["-fsyntax-only", "-nostdinc"] + pre + ["-x", "c", str(src)]
    cmd += cfg["target_flags"] + lenient + ["-fsyntax-only", "-nostdinc",
                                  "-isystem", str(REPO / cfg["clang_resource_include"])]
    for inc in cfg["libc_includes"]:
        cmd += ["-isystem", str(REPO / inc)]
    for inc in cfg["user_includes"]:
        cmd += ["-I" + str(resolve_include(inc))]
    for h in cfg["profiles"][profile]:
        cmd += ["-include", h]
    for h in PRE_INCLUDES:
        cmd += ["-include", h]
    return cmd + [str(src)]


def clang_env():
    env = dict(os.environ)
    env.setdefault("ZIG_GLOBAL_CACHE_DIR", "/tmp/rvv-ptr-lower-zig")
    env.setdefault("ZIG_LOCAL_CACHE_DIR", "/tmp/rvv-ptr-lower-zig")
    return env


def parse(cfg, src, extra_includes=(), preprocessed=False):
    """Return (profile, ast). Tries the fixed profile order; first clean parse wins.
    A preprocessed unit is parsed alone (profile name 'preprocessed')."""
    errors = {}
    for profile in (["preprocessed"] if preprocessed else cfg["profile_order"]):
        cmd = clang_command(cfg, profile, src, preprocessed)
        for h in extra_includes:
            cmd[-1:-1] = ["-include", str(h)]
        p = subprocess.run(cmd + ["-Xclang", "-ast-dump=json"], capture_output=True,
                           text=True, env=clang_env())
        if p.returncode == 0:
            return profile, json.loads(p.stdout), cmd
        errors[profile] = [l for l in p.stderr.splitlines() if "error" in l][:5]
    raise Reject("PARSE", "clang could not parse the file under any profile: " + json.dumps(errors))


def annotate_files(node, state):
    """clang JSON elides `file` when unchanged from the previously printed location.
    Walk in print order (dict order) and record the effective file on each plain loc."""
    if isinstance(node, dict):
        if "offset" in node and "spellingLoc" not in node:
            if "file" in node:
                state["file"] = node["file"]
            node["_file"] = state["file"]
        for v in node.values():
            annotate_files(v, state)
    elif isinstance(node, list):
        for v in node:
            annotate_files(v, state)


# ----------------------------------------------------------------------------
# helpers over AST nodes


def kids(n):
    return n.get("inner", []) or []


def is_rvv_type(t):
    if not t:
        return False
    q = t.get("desugaredQualType", t.get("qualType", ""))
    return bool(RVV_TYPE.match(q.strip())) or bool(RVV_TYPE.match(t.get("qualType", "").strip()))


def canonical(t):
    """Canonical type spelling; RVV builtin types use their riscv_vector.h names."""
    q = (t or {}).get("desugaredQualType", (t or {}).get("qualType", "")).strip()
    return re.sub(r"\b__rvv_(\w+)_t\b", r"v\1_t", q)


def node_is_rvv(n):
    return is_rvv_type(n.get("type"))


def strip(n):
    while n.get("kind") in ("ImplicitCastExpr", "ParenExpr"):
        n = kids(n)[0]
    return n


def callee_name(call):
    c = strip(kids(call)[0])
    if c.get("kind") == "DeclRefExpr":
        return c.get("referencedDecl", {}).get("name")
    return None


def callee_type(call):
    c = strip(kids(call)[0])
    return c.get("type", {}).get("qualType")


def is_intrinsic_call(n):
    return n.get("kind") == "CallExpr" and (callee_name(n) or "").startswith("__riscv_")


def is_vsetvl_builtin(n):
    # clang's riscv_vector.h defines __riscv_vsetvl*/__riscv_vsetvlmax* as macros over
    # these builtins; they only compute a length from their arguments.
    return n.get("kind") == "CallExpr" and re.match(r"__builtin_rvv_vsetvli(max)?$", callee_name(n) or "")


def involves_rvv(n):
    """True if the subtree contains any RVV-typed value. Taking the address of a
    vector variable (`&v`, the pointer form this tool produces) yields a pointer, not a
    vector value, so it does not count."""
    if n.get("kind") == "UnaryOperator" and n.get("opcode") == "&":
        return False
    if node_is_rvv(n) and n.get("kind") not in ("DeclStmt",):
        return True
    return any(involves_rvv(k) for k in kids(n))


SIDE_EFFECT_KINDS = {"CompoundAssignOperator"}


def decl_refs(n):
    out = set()
    if n.get("kind") == "DeclRefExpr":
        out.add(n.get("referencedDecl", {}).get("id"))
    for c in kids(n):
        out |= decl_refs(c)
    return out


def has_side_effect(n):
    k = n.get("kind")
    if k in SIDE_EFFECT_KINDS:
        return True
    if k == "UnaryOperator" and n.get("opcode") in ("++", "--"):
        return True
    if k == "BinaryOperator" and n.get("opcode") == "=":
        return True
    if k == "CallExpr" and not is_intrinsic_call(n) and not is_vsetvl_builtin(n):
        return True
    if k == "CallExpr" and is_intrinsic_call(n) and re.match(r"__riscv_vs(e|se|oxei|uxei|seg|sseg)\d", callee_name(n) or ""):
        return True
    return any(has_side_effect(c) for c in kids(n))


CHAR_CLASS = {"char", "signed char", "unsigned char"}
LOAD_POINTEES = CHAR_CLASS | {"void"}
# v1.22 (R37b): element types of the other pointee classes accepted for HVX vector loads/stores. Desugared names;
# `uint32_t`/`int32_t` desugar to these on every target of this tool (32-bit types).
LOAD_POINTEES_WORD = {"unsigned int", "int", "float"}
# v1.23.9 (R67, opt-in `--hvx-typed-uvector`): the other integer pointees of an HVX_UVector access (16/64-bit; `long`, 32-bit on Hexagon); 32-bit int/unsigned
# keep their typed library names (R54) also under the flag
R67_INTEGERS = {"short", "unsigned short", "long", "unsigned long", "long long", "unsigned long long"}


def parse_macro_defs(dm_text):
    """Function-like macros of a `clang -E -dM` dump: name -> (params, body)."""
    out = {}
    for line in dm_text.splitlines():
        m = re.match(r"#define\s+(\w+)\(([^)]*)\)\s+(.*)$", line)
        if m:
            out[m.group(1)] = ([p.strip() for p in m.group(2).split(",") if p.strip()], m.group(3).strip())
    return out


def dump_macros(cfg, profile, src, preprocessed=False):
    cmd = clang_command(cfg, profile, src, preprocessed)
    cmd = [c for c in cmd if c != "-fsyntax-only"]
    cmd[-1:-1] = ["-E", "-dM"]
    p = subprocess.run(cmd, capture_output=True, text=True, env=clang_env())
    if p.returncode != 0:
        raise Reject("PARSE", "clang -E -dM failed: " + p.stderr[:300])
    return parse_macro_defs(p.stdout)


class Lowerer:
    def __init__(self, text, main_file, cfg=None, ast=None, macros=None):
        self.text = text
        self.main_file = main_file
        self.cfg = cfg
        self.hvx = bool(cfg and cfg.get("_isa") == "hvx")
        self.macros = macros or {}
        self.edits = []          # (start, end, replacement, seq)
        self.log = []
        self.ops = {}            # ptr-op name -> signature record
        self.copy_types = set()
        self.temp_counter = 0
        self.lifted = []
        self.fn = None
        self.idents = set(re.findall(r"\b[A-Za-z_]\w*\b", text))
        self.r67_nodes = set()   # R67: HVX_UVector accesses lowered through a byte pointer
        self.puns = {}           # id(`*` node) -> pun description (R26)
        self.pun_amps = set()
        self.vars = {}
        if self.hvx:
            self.fdecls = {d["id"]: d for d in kids(ast) if d.get("kind") == "FunctionDecl"}
            self.main_defs = {d["name"] for d in kids(ast) if d.get("kind") == "FunctionDecl"
                              and has_body(d) and node_file(d) == main_file}
            self.defs = {}
            for d in kids(ast):
                if d.get("kind") == "FunctionDecl" and has_body(d):
                    self.defs.setdefault(d["name"], d)
            self.vec_typedefs = {d["name"] for d in kids(ast)
                                 if d.get("kind") == "TypedefDecl" and is_vec(cfg, d.get("type"))}
            self.typedefs = {d["name"]: (d.get("type", {}).get("desugaredQualType") or d.get("type", {}).get("qualType", ""))
                             for d in kids(ast) if d.get("kind") == "TypedefDecl"}
            self.pure_memo = {}
            self.heap_rx = re.compile(cfg["heap_write_regex"])

    # ---- ISA hooks (RVV: the module-level functions; HVX: configured vector types) --------
    def vt(self, t):
        return is_vec(self.cfg, t) if self.hvx else is_rvv_type(t)

    def nv(self, n):
        return self.vt(n.get("type"))

    def inv(self, n):
        if not self.hvx:
            return involves_rvv(n)
        k = n.get("kind")
        if k == "UnaryOperator" and n.get("opcode") == "&":
            return False
        if id(n) in self.puns:
            return True
        if self.nv(n) and k != "DeclStmt":
            return True
        return any(self.inv(c) for c in kids(n))

    def is_op(self, n):
        if not self.hvx:
            return is_intrinsic_call(n)
        if n.get("kind") == "CallExpr":
            c = strip(kids(n)[0])
            return (c.get("kind") == "DeclRefExpr" and c.get("referencedDecl", {}).get("kind") == "FunctionDecl"
                    and c["referencedDecl"]["name"] not in self.main_defs)
        return self.load_info(n) is not None

    def fx(self, n):
        if not self.hvx:
            return has_side_effect(n)
        k = n.get("kind")
        if k in SIDE_EFFECT_KINDS:
            return True
        if k == "UnaryOperator" and n.get("opcode") in ("++", "--"):
            return True
        if k == "BinaryOperator" and n.get("opcode") == "=":
            return True
        if k == "CallExpr":
            if not self.is_op(n) or self.op_effect(n):
                return True
        return any(self.fx(c) for c in kids(n))

    def op_effect(self, call):
        name = callee_name(call)
        if name.startswith("__builtin_"):
            return bool(self.heap_rx.match(name))
        return not self.pure_fn(name)

    def pure_fn(self, name, stack=()):
        """A header function is pure when its body writes nothing but its own locals and
        parameters, has no inline asm, and calls only pure functions or non-heap-writing
        builtins. Unknown bodies, recursion and function-pointer calls are effectful."""
        if name in self.pure_memo:
            return self.pure_memo[name]
        d = self.defs.get(name)
        if d is None or name in stack:
            return False
        res = [True]

        def local(x):
            x = strip(x)
            if x.get("kind") != "DeclRefExpr":
                return False
            r = x.get("referencedDecl", {})
            if r.get("kind") == "ParmVarDecl":
                return True
            return r.get("kind") == "VarDecl" and r["id"] in loc_ids

        loc_ids = set()

        def collect(x):
            if x.get("kind") == "VarDecl" and x.get("storageClass") not in ("static", "extern"):
                loc_ids.add(x["id"])
            for c in kids(x):
                collect(c)
        collect(d)

        def walk(x):
            k = x.get("kind")
            if k in ("GCCAsmStmt", "MSAsmStmt"):
                res[0] = False
            elif k == "CompoundAssignOperator" or (k == "BinaryOperator" and x.get("opcode") == "=") or \
                    (k == "UnaryOperator" and x.get("opcode") in ("++", "--")):
                if not local(kids(x)[0]):
                    res[0] = False
            elif k == "CallExpr":
                c = strip(kids(x)[0])
                cn = c.get("referencedDecl", {}).get("name") if c.get("kind") == "DeclRefExpr" else None
                if cn is None or c["referencedDecl"].get("kind") != "FunctionDecl":
                    res[0] = False
                elif cn == "__assert_fail":
                    pass
                elif cn.startswith("__builtin_"):
                    if self.heap_rx.match(cn):
                        res[0] = False
                elif not self.pure_fn(cn, stack + (name,)):
                    res[0] = False
            for c in kids(x):
                walk(c)
        walk(d)
        self.pure_memo[name] = res[0]
        return res[0]

    # ---- HVX types ----------------------------------------------------------
    def cls(self, t):
        """Canonical vector class name (the type the pointer-form ops are declared over)."""
        q = (t or {}).get("desugaredQualType", (t or {}).get("qualType", "")).strip()
        q = re.sub(r"\s+", " ", re.sub(r"\b(?:const|volatile)\b", "", q)).strip()
        c = self.cfg.get("vector_canonical", {}).get(q)
        if c is None:
            raise Reject("TYPE", f"unknown HVX vector class {q!r}")
        return c

    def decl_type(self, t):
        """Spelling used to declare a variable of vector type t."""
        if not self.hvx:
            return self.type_text(t)
        q = re.sub(r"^(?:(?:const|volatile)\s+)+", "", t.get("qualType", "")).strip()
        q = self.cfg.get("vector_spelling", {}).get(q, q)
        if not re.fullmatch(r"\w+", q):
            raise Reject("TYPE", f"unexpected vector type spelling {q!r}")
        return q

    # ---- source positions -------------------------------------------------
    def plain(self, loc):
        return loc is not None and "spellingLoc" not in loc and loc.get("_file") == self.main_file

    def argtoken(self, loc):
        """A token of the main file that was written as a macro argument."""
        return (loc is not None and "spellingLoc" in loc and loc["spellingLoc"].get("_file") == self.main_file
                and loc.get("expansionLoc", {}).get("isMacroArgExpansion"))

    def macro_body(self, loc):
        """Expansion offset of a token spelled in a macro body (not a macro argument)."""
        if loc is not None and "spellingLoc" in loc and not self.argtoken(loc) \
                and loc.get("expansionLoc", {}).get("_file") == self.main_file \
                and not loc["expansionLoc"].get("isMacroArgExpansion") and not loc.get("isMacroArgExpansion"):
            return loc["expansionLoc"]["offset"]
        return None

    def nested_body(self, loc):
        """A token spelled in a macro body of another file whose expansion is a macro argument of
        the main file: the expansion of a function-like macro written inside macro arguments."""
        return (loc is not None and "spellingLoc" in loc and loc["spellingLoc"].get("_file") not in (None, self.main_file)
                and loc.get("expansionLoc", {}).get("_file") == self.main_file
                and bool(loc["expansionLoc"].get("isMacroArgExpansion") or loc.get("isMacroArgExpansion")))

    def define_name_at(self, loc):
        """Name of the function-like macro whose `#define` logical line contains the spelling
        location `loc` (None if the location is not inside such a line)."""
        sp = loc["spellingLoc"]
        f, off = sp["_file"], sp["offset"]
        cache = self.__dict__.setdefault("_hdr_cache", {})
        if f not in cache:
            try:
                cache[f] = Path(f).read_bytes()
            except OSError:
                cache[f] = b""
        t = cache[f]
        if not 0 <= off <= len(t):
            return None
        a = t.rfind(b"\n", 0, off) + 1
        while a >= 2 and t[a - 2:a - 1] == b"\\":
            a = t.rfind(b"\n", 0, a - 1) + 1
        b = t.find(b"\n", off)
        b = len(t) if b < 0 else b
        while b < len(t) and t[b - 1:b] == b"\\":
            b = t.find(b"\n", b + 1)
            b = len(t) if b < 0 else b
        m = re.match(rb"[ \t]*#[ \t]*define[ \t]+([A-Za-z_]\w*)\(", t[a:b])
        return m.group(1).decode() if m else None

    def q6_builtin(self, name):
        """(builtin callee, parameter count) if `name` is a macro whose whole body is
        `__BUILTIN_VECTOR_WRAP(__builtin_HEXAGON_V6_x)(params, in order)`, else None."""
        d = self.macros.get(name)
        w = self.macros.get("__BUILTIN_VECTOR_WRAP")
        if not d or not w or w[0] != ["a"] or re.sub(r"\s+", "", w[1]) != "a##_128B":
            return None
        params, body = d
        m = re.fullmatch(r"__BUILTIN_VECTOR_WRAP\((__builtin_HEXAGON_V6_\w+)\)\(([^()]*)\)", body)
        if not m:
            return None
        args = [x.strip() for x in m.group(2).split(",")] if m.group(2).strip() else []
        if args != params or len(set(params)) != len(params):
            return None
        return m.group(1) + "_128B", len(params)

    def paren_args(self, i):
        """Argument spans of the call whose '(' is at text[i]; returns (spans, close index)."""
        t = self.text
        assert t[i] == "("
        spans, depth, cur, j = [], 0, i + 1, i + 1
        while j < len(t):
            c = t[j]
            if c in "\"'":
                q = c
                j += 1
                while t[j] != q:
                    j += 2 if t[j] == "\\" else 1
            elif t.startswith("/*", j):
                j = t.index("*/", j) + 1
            elif t.startswith("//", j):
                j = t.index("\n", j)
            elif c in "([{":
                depth += 1
            elif c in ")]}":
                if depth == 0:
                    last = (cur, j)
                    if t[cur:j].strip() or spans:
                        spans.append(last)
                    fixed = []
                    for s, e in spans:
                        while s < e and t[s].isspace():
                            s += 1
                        while e > s and t[e - 1].isspace():
                            e -= 1
                        fixed.append((s, e))
                    return fixed, j
                depth -= 1
            elif c == "," and depth == 0:
                spans.append((cur, j))
                cur = j + 1
            j += 1
        raise Reject("ARGTEXT", "unbalanced parentheses in a call")

    def macro_end(self, off, node):
        """End offset (just after ')') of the verified trivial Q6 macro invocation at `off`."""
        m = re.match(r"[A-Za-z_]\w*", self.text[off:])
        if not m or not self.q6_builtin(m.group(0)):
            raise Reject("MACRO", f"macro {m.group(0) if m else '?'} at a node needing rewrite is not a "
                                  "trivial HVX forwarding macro", node)
        i = off + m.end()
        while self.text[i].isspace():
            i += 1
        if self.text[i] != "(":
            raise Reject("MACRO", "macro invocation without '('", node)
        _, close = self.paren_args(i)
        return close + 1

    def edge(self, loc, is_end, n):
        if self.plain(loc):
            return loc["offset"] + loc["tokLen"] if is_end else loc["offset"]
        if self.hvx:
            if self.argtoken(loc):
                s = loc["spellingLoc"]
                return s["offset"] + s["tokLen"] if is_end else s["offset"]
            off = self.macro_body(loc)
            if off is not None:
                return self.macro_end(off, n) if is_end else off
        raise Reject("MACRO", "node needing rewrite is inside a macro expansion or another file", n)

    def span(self, n, what="node"):
        r = n.get("range", {})
        b, e = r.get("begin"), r.get("end")
        if self.hvx:
            return self.edge(b, False, n), self.edge(e, True, n)
        if not (self.plain(b) and self.plain(e)):
            raise Reject("MACRO", f"{what} needing rewrite is inside a macro expansion or another file", n)
        return b["offset"], e["offset"] + e["tokLen"]

    def src(self, n):
        s, e = self.span(n)
        return self.text[s:e]

    def line_of(self, n):
        b = n.get("range", {}).get("begin", {})
        for loc in (b, b.get("expansionLoc")):
            if loc and "offset" in loc and loc.get("_file") == self.main_file:
                return self.text.count("\n", 0, loc["offset"]) + 1
        return None

    def stmt_end(self, n):
        """End offset including the terminating ';' of an expression/return statement."""
        _, e = self.span(n)
        i = e
        t = self.text
        while i < len(t):
            if t[i].isspace():
                i += 1
            elif t.startswith("//", i):
                i = t.index("\n", i)
            elif t.startswith("/*", i):
                i = t.index("*/", i) + 2
            elif t[i] == ";":
                return i + 1
            else:
                break
        raise Reject("SHAPE", "could not find ';' terminating the statement", n)

    def indent_at(self, offset):
        ls = self.text.rfind("\n", 0, offset) + 1
        m = re.match(r"[ \t]*", self.text[ls:offset])
        return m.group(0) if m and m.group(0) == self.text[ls:offset][:len(m.group(0))] else ""

    def edit(self, start, end, repl, rule, n, original=None):
        self.edits.append((start, end, repl, len(self.edits)))
        self.log.append({"function": self.fn, "rule": rule, "line": self.text.count("\n", 0, start) + 1,
                         "original": self.text[start:end] if original is None else original,
                         "rewritten": repl})

    # ---- names -------------------------------------------------------------
    def fresh(self):
        while True:
            self.temp_counter += 1
            name = f"{TEMP_PREFIX}{self.temp_counter}"
            if name not in self.idents:
                self.idents.add(name)
                return name

    def type_text(self, t):
        """Canonical vector class name used for temporaries and copy ops."""
        if self.hvx:
            return self.cls(t)
        q = t.get("qualType", "")
        q = re.sub(r"^(?:const\s+|volatile\s+)+", "", q).strip()
        # builtin result types print as __rvv_X_t; riscv_vector.h names them vX_t
        q = re.sub(r"^__rvv_(\w+)_t$", r"v\1_t", q)
        if not re.fullmatch(r"\w+", q):
            raise Reject("TYPE", f"unexpected vector type spelling {q!r}")
        return q

    def copy_op(self, tname):
        self.copy_types.add(tname)
        return f"{PTR_PREFIX}copy_{tname}"

    # ---- HVX: loads, lane-0 puns (R26), call sites ----------------------------
    def load_info(self, n):
        """`*((VT *)p)` read as a vector value, p a pointer to a char class or void."""
        n = strip(n)
        if not self.hvx or n.get("kind") != "UnaryOperator" or n.get("opcode") != "*" or not self.nv(n):
            return None
        cast = strip(kids(n)[0])
        if cast.get("kind") != "CStyleCastExpr" or not kids(cast):
            return None
        ptr = kids(cast)[0]
        pt = ptr.get("type", {})
        q = (pt.get("desugaredQualType") or pt.get("qualType", "")).strip()
        if "volatile" in q:
            return None
        bare = re.sub(r"\b(?:const|restrict|__restrict)\b", "", q)
        m = re.fullmatch(r"\s*([\w ]+?)\s*\*\s*", bare)
        if not m:
            return None
        elem = m.group(1).strip()
        seen = set()
        while re.fullmatch(r"\w+", elem) and elem in self.typedefs and elem not in seen:
            seen.add(elem)
            elem = re.sub(r"\b(?:const|volatile)\b", "", self.typedefs[elem]).strip()
        byte_view = False
        if elem not in LOAD_POINTEES and elem not in LOAD_POINTEES_WORD:
            # R67 (opt-in `--hvx-typed-uvector`): a pointer to another integer type (16/64 bit, `long`) is read and written as the bytes it points to
            if self.cfg and self.cfg.get("hvx_typed_uvector") and elem in R67_INTEGERS:
                byte_view = True
            else:
                return None
        spelled = re.sub(r"\b(?:const|volatile|restrict|__restrict)\b", "", pt.get("qualType", ""))
        spelled = re.sub(r"\*", "", spelled).strip()
        if not byte_view and not re.fullmatch(r"\w+", spelled):
            return None
        const = bool(re.search(r"\bconst\b", q.rsplit("*", 1)[0]))
        info = {"vt": self.decl_type(n["type"]), "cls": self.cls(n["type"]), "elem": spelled,
                "elem_desugared": elem, "ptr": ptr, "const": const}
        if byte_view:
            if "uint8_t" not in self.typedefs:
                raise Reject("R67", "uint8_t is not declared in the unit (the byte view is spelled with it)", n)
            info.update({"elem": "uint8_t", "elem_desugared": "unsigned char", "cast": "(const uint8_t*)" if const else "(uint8_t*)"})
            self.r67_nodes.add(id(n))
        return info

    def byte_ptr(self, info, txt):
        """Pointer argument of the library operation: for R67 the typed pointer is converted to a byte pointer."""
        if not info.get("cast"):
            return txt
        if re.fullmatch(r"\w+", txt):
            return info["cast"] + " " + txt
        depth = 0
        for i, ch in enumerate(txt):
            depth += ch == "("
            depth -= ch == ")"
            if depth == 0 and i < len(txt) - 1:
                break
        else:
            if txt.startswith("(") and txt.endswith(")"):       # already one parenthesised unit: `(out + 64)`
                return info["cast"] + txt
        return info["cast"] + "(" + txt + ")"

    def pun_info(self, n):
        """R26: `*(T *)&v` with v a local automatic vector variable, T a char class or the
        vector's element type (offset 0 by construction)."""
        if n.get("kind") != "UnaryOperator" or n.get("opcode") != "*" or self.nv(n):
            return None
        cast = strip(kids(n)[0])
        if cast.get("kind") != "CStyleCastExpr" or not kids(cast):
            return None
        amp = strip(kids(cast)[0])
        if amp.get("kind") != "UnaryOperator" or amp.get("opcode") != "&":
            return None
        ref = strip(kids(amp)[0])
        if ref.get("kind") != "DeclRefExpr" or not self.nv(ref):
            return None
        var = self.vars.get(ref.get("referencedDecl", {}).get("id"))
        if var is None or var.get("storageClass") in ("static", "extern") or "volatile" in var["type"].get("qualType", ""):
            return None
        vq = var["type"].get("desugaredQualType") or var["type"].get("qualType", "")
        elem = re.sub(r"^(?:const\s+|volatile\s+)+", "", _strip_attrs(vq).strip()).strip()
        base = re.sub(r"^unsigned\s+", "", elem)
        tq = n["type"].get("desugaredQualType") or n["type"].get("qualType", "")
        target = re.sub(r"^(?:const\s+|volatile\s+)+", "", tq.strip()).strip()
        if target not in CHAR_CLASS | {base, "unsigned " + base}:
            return None
        spelled = re.sub(r"^(?:const\s+|volatile\s+)+", "", n["type"].get("qualType", "")).strip()
        if not re.fullmatch(r"\w+", spelled):
            return None
        return {"var": ref["referencedDecl"]["name"], "cls": self.cls(var["type"]), "target": target,
                "spelled": spelled, "amp": amp}

    def prescan(self, body):
        """HVX: find the R26 pun sites of a function and reject every other address-of a
        vector (the pointer form is the tool's own output; a user `&v` would alias it)."""
        self.puns, self.pun_amps, self.vars = {}, set(), {}

        def collect(x):
            if x.get("kind") == "VarDecl":
                self.vars[x["id"]] = x
            for c in kids(x):
                collect(c)
        collect(body)

        def scan(x, chain):
            k = x.get("kind")
            if k == "UnaryOperator" and x.get("opcode") == "*":
                info = self.pun_info(x)
                if info:
                    j = len(chain) - 1
                    while j >= 0 and chain[j].get("kind") == "ParenExpr":
                        j -= 1
                    if j < 0 or chain[j].get("kind") != "ImplicitCastExpr" or chain[j].get("castKind") != "LValueToRValue":
                        raise Reject("R26", "lane-0 pun `*(T*)&v` is not a plain value read", x)
                    self.puns[id(x)] = info
                    self.pun_amps.add(id(info["amp"]))
            if k == "UnaryOperator" and x.get("opcode") == "&" and id(x) not in self.pun_amps:
                if self.nv(strip(kids(x)[0])):
                    raise Reject("ADDROF", "address of a vector variable (only the R26 lane-0 read "
                                           "`*(T*)&v` is supported)", x)
            for c in kids(x):
                scan(c, chain + [x])
        scan(body, [])

    def pun_text(self, n):
        info = self.puns[id(n)]
        name = f"{PTR_PREFIX}lane0_{info['cls']}_{info['spelled']}"
        rec = {"kind": "lane0", "intrinsic": None, "callee": None, "macro": None, "ptr_op": name,
               "return_type": info["target"], "params": [info["cls"]], "vector_params": [True],
               "out_param": None}
        old = self.ops.get(name)
        if old and old != rec:
            raise Reject("TYPE", f"inconsistent lane-0 operations for {name}", n)
        self.ops[name] = rec
        text = f"{name}(&{info['var']})"
        s, e = self.span(n)
        self.log.append({"function": self.fn, "rule": "R26", "line": self.text.count("\n", 0, s) + 1,
                         "original": self.text[s:e], "rewritten": text})
        return text

    def call_site(self, call, bound=None):
        """(start, end, macro name or None, argument spans) of an HVX call. A call written
        through a trivial forwarding macro must be that macro's whole invocation."""
        callee = strip(kids(call)[0])
        b = call["range"]["begin"]
        t = self.text
        if self.plain(b) or self.argtoken(b):
            s, e = self.span(call, "call")
            if bound is not None and bound != (s, e):
                raise Reject("MACRO", "nested call does not coincide with the macro argument", call)
            _, ce = self.span(callee, "callee")
            i = ce
            while t[i].isspace():
                i += 1
            if t[i] != "(":
                raise Reject("ARGTEXT", "call text is not NAME(...)", call)
            spans, close = self.paren_args(i)
            if close + 1 != e:
                raise Reject("ARGTEXT", "call text does not end at its closing parenthesis", call)
            macro = None
        else:
            if bound is not None:
                s, e = bound
            else:
                s, e = self.macro_body(b), None
                if s is None:
                    raise Reject("MACRO", "call inside a macro expansion that is not a trivial forwarding macro", call)
            m = re.match(r"[A-Za-z_]\w*", t[s:s + 128])
            macro = m.group(0) if m else None
            q = self.q6_builtin(macro) if macro else None
            if not q:
                raise Reject("MACRO", f"call through macro {macro} which is not a trivial HVX forwarding macro", call)
            if callee_name(call) != q[0]:
                raise Reject("MACRO", f"macro {macro} does not forward to {callee_name(call)}", call)
            i = s + m.end()
            while t[i].isspace():
                i += 1
            if t[i] != "(":
                raise Reject("ARGTEXT", "macro invocation without '('", call)
            spans, close = self.paren_args(i)
            if e is not None and close + 1 != e:
                raise Reject("MACRO", "nested macro call does not coincide with the macro argument", call)
            e = close + 1
            if len(spans) != q[1]:
                raise Reject("ARGTEXT", f"macro {macro} invocation has {len(spans)} arguments, expected {q[1]}", call)
        if len(spans) != len(kids(call)) - 1:
            raise Reject("ARGTEXT", f"argument text split gives {len(spans)} pieces, AST has {len(kids(call)) - 1}", call)
        return s, e, macro, spans

    def op_args(self, call, bound=None):
        """(argument nodes, argument texts, argument spans or None, macro name or None)."""
        if not self.hvx:
            return kids(call)[1:], self.arg_texts(call), None, None
        info = self.load_info(call) if call.get("kind") != "CallExpr" else None
        if info:
            p = info["ptr"]
            if self.inv(p):
                raise Reject("VECEXPR", "vector code in the address of a vector load", p)
            s, e = self.span(p, "load address")
            return [p], [self.byte_ptr(info, self.text[s:e])], [(s, e)], None
        _, _, macro, spans = self.call_site(call, bound)
        return kids(call)[1:], [self.text[s:e] for s, e in spans], spans, macro

    def record_op_h(self, call, out_type, parts):
        info = self.load_info(call) if call.get("kind") != "CallExpr" else None
        if info:
            name = f"{PTR_PREFIX}load_{info['vt']}_{info['elem']}"
            rec = {"kind": "load", "intrinsic": None, "callee": None, "macro": None, "ptr_op": name,
                   "return_type": info["cls"], "params": [f"const {info['elem_desugared']} *"],
                   "vector_params": [False], "out_param": out_type, "load_type": info["vt"]}
        else:
            callee = callee_name(call)
            macro = parts[3]
            kind = "builtin" if callee.startswith("__builtin_") else "wrapper"
            base = macro or (callee if kind == "wrapper" else callee[len("__builtin_"):])
            args = parts[0]
            vec = [self.vt(a.get("type")) for a in args]
            params = [self.cls(a["type"]) if v else canonical(a.get("type")) for a, v in zip(args, vec)]
            if any(not p for p in params):
                raise Reject("TYPE", f"cannot read the argument types of {callee}", call)
            ret = self.cls(call["type"]) if self.nv(call) else canonical(call.get("type"))
            rec = {"kind": kind, "intrinsic": callee, "callee": callee, "macro": macro,
                   "ptr_op": PTR_PREFIX + base, "return_type": ret, "params": params,
                   "vector_params": vec, "out_param": out_type}
        old = self.ops.get(rec["ptr_op"])
        if old and old != rec:
            raise Reject("TYPE", f"inconsistent signatures for {rec['ptr_op']}", call)
        self.ops[rec["ptr_op"]] = rec
        return rec["ptr_op"]

    def record_store(self, info, node):
        name = f"{PTR_PREFIX}store_{info['vt']}_{info['elem']}"
        rec = {"kind": "store", "intrinsic": None, "callee": None, "macro": None, "ptr_op": name,
               "return_type": "void", "params": [f"{info['elem_desugared']} *", info["cls"]],
               "vector_params": [False, True], "out_param": None, "load_type": info["vt"]}
        old = self.ops.get(name)
        if old and old != rec:
            raise Reject("TYPE", f"inconsistent signatures for {name}", node)
        self.ops[name] = rec
        return name

    def vector_store(self, n, parent_kind, s, e, lhs, rhs, pre):
        """R37 (hvx): `*((VT *)p) = v;` as a statement, p a non-const pointer to a char class or void,
        no side effect in p -> `qcp_p_store_<VT>_<elem>(p, &v);` (rhs through the usual operand lowering)."""
        info = self.load_info(lhs)
        if info is None:
            raise Reject("VECEXPR", "assignment to a vector lvalue that is not a local variable or a `*(VT *)p` store", n)
        p = info["ptr"]
        if info["const"]:
            raise Reject("VECEXPR", "vector store through a pointer to const", n)
        if self.inv(p):
            raise Reject("VECEXPR", "vector code in the address of a vector store", p)

        def effect(x):
            return x.get("kind") in ("CallExpr", "CompoundAssignOperator") or \
                (x.get("kind") == "BinaryOperator" and x.get("opcode") == "=") or \
                (x.get("kind") == "UnaryOperator" and x.get("opcode") in ("++", "--")) or any(effect(c) for c in kids(x))
        if effect(p):
            raise Reject("VECEXPR", "side effect in the address of a vector store", p)
        ps, pe = self.span(p, "store address")
        u = self.vec_operand(rhs, pre)
        op = self.record_store(info, n)
        self.emit_stmt(n, parent_kind, s, e, pre + [f"{op}({self.byte_ptr(info, self.text[ps:pe])}, &{u});"], "R37")

    def record_op(self, call, out_type, parts=None):
        if self.hvx:
            return self.record_op_h(call, out_type, parts)
        name = callee_name(call)
        # RVV intrinsics are clang builtins ('<builtin fn type>'), so the signature is
        # read from the call: clang converts every argument to its parameter type with
        # an implicit cast, so the outermost argument type is the parameter type.
        # Clang omits the cast when argument and parameter types are canonically equal
        # (e.g. int vs int32_t), so signatures are recorded with canonical types.
        args = kids(call)[1:]
        params = [canonical(a.get("type")) for a in args]
        if any(not p for p in params):
            raise Reject("TYPE", f"cannot read the argument types of {name}", call)
        vec = [self.vt(a.get("type")) for a in args]
        rec = {"intrinsic": name, "ptr_op": PTR_PREFIX + name[len("__riscv_"):],
               "return_type": canonical(call.get("type")),
               "params": params, "vector_params": vec,
               "out_param": out_type}
        old = self.ops.get(rec["ptr_op"])
        if old and old != rec:
            raise Reject("TYPE", f"inconsistent signatures for {name}", call)
        self.ops[rec["ptr_op"]] = rec
        return rec["ptr_op"]

    # ---- expression lowering ----------------------------------------------
    def vec_operand(self, n, pre, bound=None):
        """Lower an RVV-typed argument to the name of a variable holding it (R6/R7)."""
        s = strip(n)
        k = s.get("kind")
        if k == "DeclRefExpr":
            d = s.get("referencedDecl", {})
            if d.get("kind") == "ParmVarDecl":
                raise Reject("VECPARAM", "vector-typed function parameter", s)
            if d.get("kind") != "VarDecl":
                raise Reject("VECEXPR", f"vector reference to {d.get('kind')}", s)
            return d["name"]
        if self.is_op(s) and self.nv(s):
            self.lifted.append(s)
            t = self.fresh()
            tname = self.type_text(s["type"])
            pre.append(f"{tname} {t};")
            pre.append(self.call_into(s, t, pre, bound=bound) + ";")
            return t
        if k == "CallExpr":
            raise Reject("VECCALL", f"non-intrinsic call {callee_name(s)} producing a vector", s)
        raise Reject("VECEXPR", f"unsupported vector expression kind {k}", s)

    def arg_texts(self, call):
        """Source text of each argument, split at top-level commas of the call's own
        parentheses. Arguments that are macro invocations (e.g. UINT32_C(1)) are copied
        verbatim; the split must yield exactly the AST's argument count."""
        s, e = self.span(call, "call")
        _, ce = self.span(kids(call)[0], "callee")
        t = self.text
        i = ce
        while t[i].isspace():
            i += 1
        if t[i] != "(" or t[e - 1] != ")":
            raise Reject("ARGTEXT", "call text is not NAME(...)", call)
        parts, depth, cur, j = [], 0, i + 1, i + 1
        while j < e - 1:
            c = t[j]
            if c in "\"'":
                q = c
                j += 1
                while t[j] != q:
                    j += 2 if t[j] == "\\" else 1
            elif t.startswith("/*", j):
                j = t.index("*/", j) + 1
            elif t.startswith("//", j):
                j = t.index("\n", j)
            elif c in "([{":
                depth += 1
            elif c in ")]}":
                depth -= 1
            elif c == "," and depth == 0:
                parts.append(t[cur:j].strip())
                cur = j + 1
            j += 1
        tail = t[cur:e - 1].strip()
        if tail or parts:
            parts.append(tail)
        if len(parts) != len(kids(call)) - 1:
            raise Reject("ARGTEXT", f"argument text split gives {len(parts)} pieces, AST has {len(kids(call)) - 1}", call)
        return parts

    def lifted_args(self, parts, pre):
        """Arguments of a call in pointer form (R7); nested vector calls are lifted (R6).
        Reordering safety of the lifts is checked per statement by check_lifts.
        `parts` is op_args(call): (argument nodes, texts, spans or None, macro)."""
        nodes, texts, spans, _ = parts
        out = []
        for i, (a, txt) in enumerate(zip(nodes, texts)):
            sp = spans[i] if spans else None
            if self.vt(a.get("type")):
                out.append("&" + self.vec_operand(a, pre, sp))
            elif self.inv(a):
                out.append(self.scalar_expr(a, pre, bound=sp))
            else:
                out.append(txt)
        return out

    def call_into(self, call, target, pre, top=False, bound=None):
        """Text of `qcp_p_f(&target, args')`; nested lifts are appended to pre."""
        parts = self.op_args(call, bound)
        op = self.record_op(call, self.type_text(call["type"]), parts)
        args = self.lifted_args(parts, pre)
        return f"{op}(&{target}" + "".join(", " + a for a in args) + ")"

    def scalar_expr(self, n, pre, top=False, bound=None):
        """Lower a non-vector expression that may contain vector subexpressions."""
        if self.nv(n):
            raise Reject("VECEXPR", "vector value in scalar context", n)
        if not self.inv(n):
            return self.src(n)
        if id(n) in self.puns:
            return self.pun_text(n)
        k = n.get("kind")
        if k == "CallExpr":
            if not self.is_op(n):
                raise Reject("VECCALL", f"non-intrinsic call {callee_name(n)} with vector arguments", n)
            parts = self.op_args(n, bound)
            op = self.record_op(n, None, parts)
            return f"{op}(" + ", ".join(self.lifted_args(parts, pre)) + ")"
        if k == "BinaryOperator" and n.get("opcode") in ("&&", "||", ","):
            if any(self.inv(c) for c in kids(n)[1:]):
                raise Reject("CONDEVAL", f"vector call in conditionally evaluated operand of {n['opcode']}", n)
        if k == "ConditionalOperator" and any(self.inv(c) for c in kids(n)[1:]):
            raise Reject("CONDEVAL", "vector call in a branch of ?:", n)
        # generic splice: keep the node's text, replacing each child that changes
        s, e = self.span(n)
        pieces, cur = [], s
        for c in kids(n):
            if not self.inv(c):
                continue
            cs, ce = self.span(c)
            pieces.append(self.text[cur:cs])
            pieces.append(self.scalar_expr(c, pre))
            cur = ce
        pieces.append(self.text[cur:e])
        return "".join(pieces)

    # ---- statements --------------------------------------------------------
    def check_lifts(self, n):
        """R6 safety: lifted calls are evaluated before the rest of the statement.
        This is unobservable when (a) lifted calls have no side effects (they are pure
        or loads; stores are void and never lifted), (b) the rest of the statement
        writes only named variables (++, --, =, op=) apart from a top-level assignment
        or initialisation, which C sequences after its operands anyway, and (c) no
        variable written by the rest is read by a lifted call."""
        lifted, self.lifted = self.lifted, []
        if not lifted:
            return
        for c in lifted:
            if self.fx(c):
                raise Reject("SIDEEFFECT", f"lifted call {callee_name(c)} has side effects", c)
        lifted_ids = {id(c) for c in lifted}
        root_call = None
        if self.hvx:
            if n.get("kind") == "DeclStmt":
                ds = kids(n)
                root_call = strip(kids(ds[0])[0]) if len(ds) == 1 and kids(ds[0]) else None
            elif n.get("kind") == "ReturnStmt":
                root_call = strip(kids(n)[0])
            else:
                root_call = strip(n)
        reads = set()
        for c in lifted:
            reads |= decl_refs(c)
        writes = set()

        def walk(x, top):
            if id(x) in lifted_ids:
                return
            k = x.get("kind")
            if k == "CallExpr" and not self.is_op(x) and not is_vsetvl_builtin(x):
                raise Reject("SIDEEFFECT", f"call to {callee_name(x)} in a statement with lifted vector calls", x)
            if self.hvx and k == "CallExpr" and self.op_effect(x) and x is not root_call:
                raise Reject("SIDEEFFECT", f"effectful call {callee_name(x)} is not the whole statement "
                                           "in a statement with lifted vector calls", x)
            if k in ("BinaryOperator", "CompoundAssignOperator") and (x.get("opcode") == "=" or k == "CompoundAssignOperator") \
                    or (k == "UnaryOperator" and x.get("opcode") in ("++", "--")):
                lhs = strip(kids(x)[0])
                if top and k == "BinaryOperator":
                    pass  # the statement's own assignment happens after all operands
                elif lhs.get("kind") == "DeclRefExpr":
                    writes.add(lhs.get("referencedDecl", {}).get("id"))
                else:
                    raise Reject("SIDEEFFECT", "memory write inside a statement with lifted vector calls", x)
            for c in kids(x):
                walk(c, False)
        root = n
        if root.get("kind") == "DeclStmt":
            for d in kids(root):
                for c in kids(d):
                    walk(c, False)
        else:
            walk(root, True)
        if reads & writes:
            raise Reject("SIDEEFFECT", "a lifted call reads a variable written elsewhere in the statement", n)

    def emit_stmt(self, n, parent_kind, start, end, stmts, rule, note=None):
        self.check_lifts(n)
        ind = self.indent_at(start)
        if len(stmts) > 1 and parent_kind != "CompoundStmt":
            repl = "{ " + " ".join(stmts) + " }"
            rule = rule + "+R9"
        else:
            repl = ("\n" + ind).join(stmts)
        self.edit(start, end, repl, rule, n)
        if note:
            self.log[-1]["note"] = note

    def decl_stmt(self, n, parent_kind):
        decls = kids(n)
        if not any(self.inv(d) or self.vt(d.get("type")) for d in decls):
            return
        rvv_decls = [d for d in decls if self.vt(d.get("type"))]
        if len(decls) != 1:
            if all(not kids(d) for d in decls):
                return  # several vector declarations without initialisers: nothing to do
            if len(rvv_decls) != len(decls):
                raise Reject("SHAPE", "declaration mixing vector and non-vector declarators", n)
            # R13: split `T a = x, b = y;` into one declaration per declarator, in order
            # (C initialises declarators in order and each is in scope after its own).
            s, e = self.span(n, "declaration")
            stmts, rules = [], []
            for d in decls:
                st, rule = self.vec_declarator(d, [])
                stmts += st
                rules.append(rule)
            self.emit_stmt(n, parent_kind, s, e, stmts, "R13(" + ",".join(rules) + ")")
            return
        d = decls[0]
        s, e = self.span(n, "declaration")
        if d.get("kind") != "VarDecl":
            raise Reject("SHAPE", f"vector declaration of kind {d.get('kind')}", n)
        init = kids(d)[0] if kids(d) else None
        if not rvv_decls:
            # scalar declaration whose initialiser contains vector code
            pre = []
            if d.get("init") != "c":
                raise Reject("SHAPE", "unsupported initialiser style", n)
            new_init = self.scalar_expr(init, pre)
            is_, ie = self.span(init)
            stmt = self.text[s:is_] + new_init + self.text[ie:e]
            self.emit_stmt(n, parent_kind, s, e, pre + [stmt], "R6/R8")
            return
        if init is None:
            return
        stmts, rule = self.vec_declarator(d, [])
        note = "R11: dropped const" if d["type"]["qualType"].strip().startswith("const") else None
        self.emit_stmt(n, parent_kind, s, e, stmts, rule, note)

    def vec_declarator(self, d, pre):
        """Statements for one vector declarator (R1/R2; uninitialised kept as is)."""
        if d.get("kind") != "VarDecl":
            raise Reject("SHAPE", f"vector declaration of kind {d.get('kind')}", d)
        tname = self.decl_type(d["type"])
        cname = self.type_text(d["type"])
        v = d["name"]
        init = kids(d)[0] if kids(d) else None
        if init is None:
            return [f"{tname} {v};"], "keep"
        if d.get("init") != "c":
            raise Reject("SHAPE", "unsupported initialiser style", d)
        si = strip(init)
        if self.is_op(si) and self.nv(si):
            call = self.call_into(si, v, pre, top=True)
            return [f"{tname} {v};"] + pre + [call + ";"], "R1"
        if si.get("kind") == "DeclRefExpr":
            u = self.vec_operand(si, pre)
            return [f"{tname} {v};", f"{self.copy_op(cname)}(&{v}, &{u});"], "R2"
        raise Reject("VECEXPR", f"vector initialiser of kind {si.get('kind')}", d)

    def expr_stmt(self, n, parent_kind):
        if not self.inv(n):
            return
        s, _ = self.span(n, "statement")
        e = self.stmt_end(n)
        x = strip(n)
        pre = []
        if self.nv(x):
            if not (x.get("kind") == "BinaryOperator" and x.get("opcode") == "="):
                raise Reject("VECEXPR", f"vector expression statement of kind {x.get('kind')}", n)
            lhs, rhs = kids(x)
            lhs = strip(lhs)
            if lhs.get("kind") != "DeclRefExpr" or lhs.get("referencedDecl", {}).get("kind") != "VarDecl":
                if self.hvx:
                    self.vector_store(n, parent_kind, s, e, lhs, rhs, pre)
                    return
                raise Reject("VECEXPR", "assignment to a vector lvalue that is not a local variable", n)
            v = lhs["referencedDecl"]["name"]
            tname = self.type_text(lhs["type"])
            r = strip(rhs)
            if r.get("kind") == "DeclRefExpr":
                u = self.vec_operand(r, pre)
                self.emit_stmt(n, parent_kind, s, e, [f"{self.copy_op(tname)}(&{v}, &{u});"], "R5")
                return
            if self.is_op(r):
                direct = set()
                for a in (kids(r)[1:] if r.get("kind") == "CallExpr" else []):
                    sa = strip(a)
                    if self.vt(a.get("type")) and sa.get("kind") == "DeclRefExpr":
                        direct.add(sa["referencedDecl"]["name"])
                if v in direct:
                    t = self.fresh()
                    call = self.call_into(r, t, pre, top=True)
                    self.emit_stmt(n, parent_kind, s, e,
                                   [f"{tname} {t};"] + pre + [call + ";", f"{self.copy_op(tname)}(&{v}, &{t});"], "R4")
                else:
                    call = self.call_into(r, v, pre, top=True)
                    self.emit_stmt(n, parent_kind, s, e, pre + [call + ";"], "R3")
                return
            raise Reject("VECEXPR", f"vector assignment from {r.get('kind')}", n)
        new = self.scalar_expr(n, pre, top=True)
        self.emit_stmt(n, parent_kind, s, e, pre + [new + ";"], "R6/R8")

    def return_stmt(self, n, parent_kind):
        if not self.inv(n):
            return
        val = kids(n)[0]
        if self.nv(val):
            raise Reject("VECRET", "function returns a vector by value", n)
        s, _ = self.span(n, "return")
        e = self.stmt_end(val)
        pre = []
        new = self.scalar_expr(val, pre)
        self.emit_stmt(n, parent_kind, s, e, pre + [f"return {new};"], "R6/R8")

    def cond_lift(self, stmt, cond, rule):
        """R10: lift vector code out of an if/switch condition."""
        pre = []
        new = self.scalar_expr(cond, pre)
        self.check_lifts(cond)
        cs, ce = self.span(cond, "condition")
        s, _ = self.span(stmt, "statement")
        ind = self.indent_at(s)
        self.edit(cs, ce, new, rule, cond)
        if pre:
            self.edit(s, s, ("\n" + ind).join(pre) + "\n" + ind, rule, stmt, original="")

    def stmt(self, n, parent_kind):
        k = n.get("kind")
        if k == "CompoundStmt":
            for c in kids(n):
                self.stmt(c, "CompoundStmt")
        elif k == "DeclStmt":
            self.decl_stmt(n, parent_kind)
        elif k == "ReturnStmt":
            if kids(n):
                self.return_stmt(n, parent_kind)
        elif k == "IfStmt":
            ch = kids(n)
            if n.get("hasInit") or n.get("hasVar"):
                raise Reject("SHAPE", "if with init/variable", n)
            cond, rest = ch[0], ch[1:]
            if self.inv(cond):
                if parent_kind != "CompoundStmt":
                    raise Reject("SHAPE", "if with vector condition outside a block", n)
                self.cond_lift(n, cond, "R10")
            for c in rest:
                self.stmt(c, "IfStmt")
        elif k == "SwitchStmt":
            ch = kids(n)
            if self.inv(ch[0]):
                if parent_kind != "CompoundStmt":
                    raise Reject("SHAPE", "switch with vector condition outside a block", n)
                self.cond_lift(n, ch[0], "R10")
            for c in ch[1:]:
                self.stmt(c, "SwitchStmt")
        elif k in ("ForStmt", "WhileStmt", "DoStmt"):
            ch = kids(n)
            body = ch[-1] if k != "DoStmt" else ch[0]
            heads = [c for c in ch if c is not body]
            for h in heads:
                if h and self.inv(h):
                    raise Reject("LOOPHEAD", f"vector code in the header/condition of a {k}", h)
            self.stmt(body, k)
        elif k in ("CaseStmt", "DefaultStmt", "LabelStmt"):
            ch = kids(n)
            for c in ch:
                if c.get("kind", "").endswith("Stmt") or c.get("kind") in ("CompoundStmt",):
                    self.stmt(c, k)
                elif c is ch[-1]:
                    self.stmt(c, k)
        elif k in ("NullStmt", "BreakStmt", "ContinueStmt", "GotoStmt"):
            return
        elif k and (k.endswith("Expr") or k.endswith("Operator") or k.endswith("Literal")):
            self.expr_stmt(n, parent_kind)
        else:
            if self.inv(n):
                raise Reject("SHAPE", f"vector code inside unsupported statement {k}", n)

    def function(self, fn):
        self.fn = fn["name"]
        ptype = fn.get("type", {}).get("qualType", "")
        for p in kids(fn):
            if p.get("kind") == "ParmVarDecl" and self.vt(p.get("type")):
                raise Reject("VECPARAM", f"function {fn['name']} has a vector parameter", p)
        m = re.match(r"^(.*?)\s*\(", ptype)
        if m and RVV_TYPE.match(m.group(1).strip()):
            raise Reject("VECRET", f"function {fn['name']} returns a vector", fn)
        if self.hvx and m:
            rt = re.sub(r"^(?:(?:const|volatile)\s+)+", "", m.group(1).strip())
            if rt in self.vec_typedefs or self.vt({"qualType": rt}):
                raise Reject("VECRET", f"function {fn['name']} returns a vector", fn)
        body = [c for c in kids(fn) if c.get("kind") == "CompoundStmt"]
        if body:
            if self.hvx:
                self.prescan(body[0])
            self.stmt(body[0], "FunctionDecl")

    def apply(self):
        ed = sorted(self.edits, key=lambda x: (x[0], x[1], x[3]))
        for a, b in zip(ed, ed[1:]):
            if b[0] < a[1]:
                raise Reject("INTERNAL", "overlapping edits")
        out, cur = [], 0
        for s, e, r, _ in ed:
            out.append(self.text[cur:s])
            out.append(r)
            cur = e
        out.append(self.text[cur:])
        return "".join(out)


# ----------------------------------------------------------------------------
# generated pointer-form header (real RVV semantics; for compiling/diff-testing)


ISA_INCLUDES = {"rvv": ["#include <riscv_vector.h>"],
                "hvx": ["#include <stddef.h>", "#include <stdint.h>", "#include <string.h>",
                        "#include <hexagon_types.h>"]}


def gen_header(ops, copy_types, isa="rvv"):
    """Pointer-form ops as macros over the real intrinsics. Macros (not functions) keep
    arguments that must be integer constant expressions (vget/vset index, vxrm
    rounding mode, ...) constant."""
    name_isa = {"rvv": "RVV", "hvx": "HVX"}[isa]
    lines = ["/* Generated by " + TOOL_VERSION + f". Pointer-form wrappers over the real {name_isa}",
             " * intrinsics: vector arguments are read through pointers and a vector result",
             " * is written through the first pointer. Used to compile and differentially",
             " * test the lowered program; the QCP proof uses a separate shim with the same",
             " * names and contracts. */",
             "#pragma once"] + ISA_INCLUDES[isa] + [""]
    for t in sorted(copy_types):
        lines.append(f"static inline void {PTR_PREFIX}copy_{t}({t} *qcp_r, const {t} *qcp_a) {{ *qcp_r = *qcp_a; }}")
    for name in sorted(ops):
        r = ops[name]
        kind = r.get("kind")
        if kind == "lane0":
            lines.append(f"/* {name}: lane 0 of {r['params'][0]} read as {r['return_type']} (R26) */")
            lines.append(f"static inline {r['return_type']} {name}(const {r['params'][0]} *qcp_a0) "
                         f"{{ {r['return_type']} qcp_r; memcpy(&qcp_r, qcp_a0, sizeof qcp_r); return qcp_r; }}")
            continue
        params, call = [], []
        if r["out_param"]:
            params.append("qcp_r")
        for i, isv in enumerate(r["vector_params"]):
            params.append(f"qcp_a{i}")
            call.append(f"*(qcp_a{i})" if isv else f"(qcp_a{i})")
        if kind == "load":
            inv = f"*(({r['load_type']} *)(qcp_a0))"
        elif kind == "store":
            inv = f"*(({r['load_type']} *)(qcp_a0)) = {call[1]}"
        else:
            inv = f"{r.get('macro') or r['intrinsic']}({', '.join(call)})"
        body = f"(*(qcp_r) = {inv})" if r["out_param"] else f"({inv})"
        sig = "; ".join(f"{p}{' (vector)' if v else ''}" for p, v in zip(r["params"], r["vector_params"]))
        lines.append(f"/* {name}: {('out ' + r['out_param'] + '; ') if r['out_param'] else ''}{sig} -> {r['return_type']} */")
        lines.append(f"#define {name}({', '.join(params)}) {body}")
    return "\n".join(lines) + "\n"

def gen_prototypes(ops, copy_types, isa="rvv"):
    """The pointer-form interface as C prototypes (canonical types). This is the list
    of functions the QCP shim must implement and specify."""
    lines = ["/* Generated by " + TOOL_VERSION + ". Pointer-form interface (prototypes). */",
             "#pragma once"] + ISA_INCLUDES[isa] + [""]
    for t in sorted(copy_types):
        lines.append(f"void {PTR_PREFIX}copy_{t}({t} *qcp_r, const {t} *qcp_a);")
    for name in sorted(ops):
        r = ops[name]
        ps = [f"{r['out_param']} *qcp_r"] if r["out_param"] else []
        for i, (pt, isv) in enumerate(zip(r["params"], r["vector_params"])):
            base = re.sub(r"^(?:const\s+)+", "", pt)
            ps.append(f"const {base} *qcp_a{i}" if isv else f"{pt} qcp_a{i}")
        ret = "void" if r["out_param"] else r["return_type"]
        lines.append(f"{ret} {name}({', '.join(ps) or 'void'});")
    return "\n".join(lines) + "\n"


# ----------------------------------------------------------------------------
# R12: expansion of kernel-local macros that contain vector code


def directives(text):
    """(start, end, directive, name) for every preprocessor directive, including
    backslash-continued lines."""
    out, pos = [], 0
    lines = text.splitlines(keepends=True)
    i = 0
    while i < len(lines):
        start = pos
        if re.match(r"[ \t]*#", lines[i]):
            j = i
            while lines[j].rstrip("\r\n").endswith("\\") and j + 1 < len(lines):
                j += 1
            end = start + sum(len(lines[k]) for k in range(i, j + 1))
            m = re.match(r"[ \t]*#[ \t]*(\w+)[ \t]*(\w*)", text[start:end])
            out.append((start, end, m.group(1) if m else "", m.group(2) if m else ""))
            pos = end
            i = j + 1
        else:
            pos += len(lines[i])
            i += 1
    return out


def target_macros(text, dirs):
    """Macros defined in this file whose body mentions RVV intrinsics or vector types,
    closed under 'body mentions another target macro'."""
    bodies = {}
    for s, e, d, name in dirs:
        if d == "define":
            body = re.sub(r"^[ \t]*#[ \t]*define[ \t]+\w+", "", text[s:e], count=1)
            bodies.setdefault(name, []).append((body, text[s:e]))
    targets = {n for n, bs in bodies.items()
               if any(re.search(r"__riscv_|\bv(?:float|int|uint|bool)\w*_t\b", b) for b, _ in bs)}
    changed = True
    while changed:
        changed = False
        for n, bs in bodies.items():
            if n not in targets and any(re.search(r"\b(" + "|".join(map(re.escape, targets)) + r")\b", b)
                                         for b, _ in bs) and targets:
                targets.add(n)
                changed = True
    function_like = {n: any(re.match(r"[ \t]*#[ \t]*define[ \t]+\w+\(", full) for _, full in bs)
                     for n, bs in bodies.items()}
    return targets, function_like


def invocation_sites(ast, text, main_file, targets, function_like):
    sites = set()

    def visit(n):
        if isinstance(n, dict):
            r = n.get("range", {})
            for loc in (r.get("begin"), r.get("end")):
                if loc and "expansionLoc" in loc and loc["expansionLoc"].get("_file") == main_file:
                    sites.add(loc["expansionLoc"]["offset"])
            for c in n.get("inner", []) or []:
                visit(c)
    visit(ast)
    out = []
    for o in sorted(sites):
        m = re.match(r"\w+", text[o:])
        if not m or m.group(0) not in targets:
            continue
        name = m.group(0)
        end = o + len(name)
        if function_like[name]:
            j = end
            while text[j].isspace():
                j += 1
            if text[j] != "(":
                raise Reject("MACRO", f"function-like macro {name} used without arguments")
            depth = 0
            while True:
                if text[j] == "(":
                    depth += 1
                elif text[j] == ")":
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            end = j + 1
        out.append((o, end, name))
    for a, b in zip(out, out[1:]):
        if b[0] < a[1]:
            raise Reject("MACRO", "nested target-macro invocation sites")
    return out


def expand_local_macros(cfg, text, ast, main_file, work_dir, header_defs=None, kind="R40"):
    """R12 (header_defs None): kernel-local macros with vector code. R40 (header_defs = name -> (params, body)
    of allow-listed header macros): the same expansion by clang's preprocessor, for header macros whose whole
    body is a declaration; a `;` that follows the invocation is absorbed into the expansion's own `;`."""
    dirs = directives(text)
    if header_defs is not None:
        targets, function_like = set(header_defs), {n: True for n in header_defs}
    else:
        targets, function_like = target_macros(text, dirs)
    if not targets:
        return text, []
    sites = invocation_sites(ast, text, main_file, targets, function_like)
    if not sites:
        return text, []
    # Derived file for clang's preprocessor: only the target macros' #define/#undef
    # survive; every other directive (includes, other macros, conditionals) is blanked,
    # so header macros (UINT32_C, XNN_*, assert) stay unexpanded and are expanded later
    # by the real compile exactly as before.
    keep = [(s, e) for s, e, d, name in dirs if d in ("define", "undef") and name in targets]
    if header_defs is not None:
        keep = []
    blank = [(s, e) for s, e, d, name in dirs if (s, e) not in keep]
    edits = [(s, e, re.sub(r"[^\n]", " ", text[s:e])) for s, e in blank]
    edits += [(s, s, f" QCPX_B{i} ") for i, (s, _, _) in enumerate(sites)]
    edits += [(e, e, f" QCPX_E{i} ") for i, (_, e, _) in enumerate(sites)]
    edits.sort(key=lambda x: (x[0], x[1]))
    derived, cur = [], 0
    for s, e, r in edits:
        derived.append(text[cur:s])
        derived.append(r)
        cur = e
    derived.append(text[cur:])
    if header_defs is not None:
        derived.insert(0, "".join(f"#define {n}({', '.join(ps)}) {bd}\n" for n, (ps, bd) in sorted(header_defs.items())))
    dpath = work_dir / (f"{kind.lower()}-derived.c" if header_defs is not None else "r12-derived.c")
    dpath.write_bytes("".join(derived).encode("latin-1"))
    cmd = [str(REPO / cfg["clang"][0])] + cfg["clang"][1:] + cfg["target_flags"] + \
        ["-E", "-P", "-nostdinc", "-x", "c", str(dpath)]
    p = subprocess.run(cmd, capture_output=True, env=clang_env())
    if p.returncode != 0:
        raise Reject("MACRO", "preprocessing for R12 failed: " + p.stderr.decode("utf-8", "replace")[:300])
    pp = p.stdout.decode("latin-1")
    log, out, cur = [], [], 0
    for i, (s, e, name) in enumerate(sites):
        m = re.search(rf"\bQCPX_B{i}\b(.*?)\bQCPX_E{i}\b", pp, re.S)
        if not m:
            raise Reject("MACRO", f"could not locate the expansion of {name}")
        exp = " ".join(m.group(1).split())
        if header_defs is not None:
            if kind == "R39":
                md = re.fullmatch(r"do\s*(\{.*\})\s*while\s*\(\s*0\s*\)", exp)
                if not md:
                    raise Reject("R39", f"the expansion of {name} is not `do {{ S }} while (0)`: {exp[:80]!r}")
                exp = md.group(1)
            elif not re.fullmatch(r"(?:const\s+\w+\s+\w+\s*=[^;{}]*;\s*){1,2}", exp):
                raise Reject("R40", f"the expansion of {name} is not one or two `const T v = e;` declarations: {exp[:80]!r}")
            j = e
            while j < len(text) and text[j] in " \t":
                j += 1
            if j < len(text) and text[j] == ";":
                e = j + 1
        out.append(text[cur:s])
        out.append(exp)
        cur = e
        log.append({"rule": kind if header_defs is not None else "R12", "line": text.count("\n", 0, s) + 1,
                    "macro": name, "original": text[s:e], "rewritten": exp})
    out.append(text[cur:])
    new = "".join(out)
    if header_defs is not None:
        return new, log
    # The target macros are now unused; their #define/#undef lines are replaced by a
    # comment (same line count) so the proof input contains no vector code in macros.
    ndirs = directives(new)
    rest = new
    for s, e, d, name in sorted(ndirs, reverse=True):
        if d in ("define", "undef") and name in targets:
            nl = rest[s:e].count("\n")
            rest = rest[:s] + f"/* R12: #{d} {name} removed; expanded at its uses */" + "\n" * nl + rest[e:]
    for name in targets:
        body_free = re.sub(r"/\*.*?\*/", "", rest, flags=re.S)
        if re.search(rf"\b{re.escape(name)}\b", body_free):
            raise Reject("MACRO", f"target macro {name} still used after expansion")
    return rest, log


# ----------------------------------------------------------------------------
# QCP frontend normalisation, applied to both ISAs (NEON A and RVV Bopt):
#   R14 an inline asm statement whose only content is an alignment directive
#       (.balign/.p2align/.align N, no operands or clobbers) is replaced by an empty
#       statement: it only pads instruction layout and has no C-level effect.
#   R15 `do S while (OP v REL e);` / `do S while (OP v);` with OP in {++,--} applied
#       to a plain variable v, e free of side effects and of v, and no `continue`
#       binding to this loop  ->  `do { S OP v; } while (v REL e);` / `(v)`.
#       The condition is evaluated exactly once after each iteration of S, so moving
#       its side effect to the end of the body preserves the evaluation sequence.
#   Any other loop condition with ++/--/assignment is rejected (NORMCOND).

ASM_ALIGN = re.compile(r'^(?:asm|__asm__)\s*(?:volatile|__volatile__)?\s*\(\s*"\s*\.(?:p2align|balign|align)\s+\d+\s*"\s*\)\s*;$', re.S)
RELOPS = {"==", "!=", "<", "<=", ">", ">="}

# R27: an empty-template asm with input operands only. The JSON AST does not carry the
# template, the operand roles or the clobbers, so the shape is checked on the spelled text.
ASM_HEAD = re.compile(r'(?:asm|__asm__|__asm)\s*(?:volatile|__volatile__|__volatile)?\s*\(')
R27_PURE_KINDS = {"DeclRefExpr", "ImplicitCastExpr", "ParenExpr", "IntegerLiteral", "FloatingLiteral",
                  "CharacterLiteral", "MemberExpr", "ArraySubscriptExpr", "CStyleCastExpr"}
R27_PURE_UNARY = {"&", "-", "+", "~", "!"}
R27_PURE_BINARY = {"+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^", "<", "<=", ">", ">=", "==", "!=", "&&", "||"}


def empty_asm_shape(core):
    """True iff `core` (an asm statement without its ';') is `asm [volatile] ("" : : inputs)` with
    an empty template, no outputs, a non-empty input list, no clobbers and no goto labels."""
    m = ASM_HEAD.match(core)
    if not m or "/*" in core or "//" in core:
        return False
    body = core[m.end():]
    if not body.rstrip().endswith(")"):
        return False
    body = body.rstrip()[:-1]
    parts, cur, depth, i = [], [], 0, 0
    while i < len(body):
        c = body[i]
        if c in "\"'":
            j = i + 1
            while j < len(body) and body[j] != c:
                j += 2 if body[j] == "\\" else 1
            if j >= len(body):
                return False
            cur.append(body[i:j + 1])
            i = j + 1
            continue
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
            if depth < 0:
                return False
        if c == ":" and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(c)
        i += 1
    parts.append("".join(cur))
    return (depth == 0 and len(parts) == 3 and parts[0].strip() == '""'
            and parts[1].strip() == "" and parts[2].strip() != "")


def r27_pure_operand(n):
    """No side effect and no volatile access in an asm operand expression (whitelist)."""
    if "volatile" in (n.get("type") or {}).get("qualType", ""):
        return False
    k = n.get("kind")
    if k == "UnaryOperator":
        ok = n.get("opcode") in R27_PURE_UNARY
    elif k == "BinaryOperator":
        ok = n.get("opcode") in R27_PURE_BINARY
    else:
        ok = k in R27_PURE_KINDS
    return ok and all(r27_pure_operand(c) for c in kids(n))


def _cond_side_effect(n):
    k = n.get("kind")
    if k == "UnaryOperator" and n.get("opcode") in ("++", "--"):
        return True
    if k == "CompoundAssignOperator" or (k == "BinaryOperator" and n.get("opcode") == "="):
        return True
    return any(_cond_side_effect(c) for c in kids(n))


def _continue_binds(body):
    def rec(n):
        k = n.get("kind")
        if k == "ContinueStmt":
            return True
        if k in ("ForStmt", "WhileStmt", "DoStmt"):
            return False
        return any(rec(c) for c in kids(n))
    return any(rec(c) for c in kids(body))


def _loop_continue(body):
    """True if `body` contains a `continue` that binds to the enclosing loop (nested loops' own
    continues do not count; a switch does not capture continue)."""
    def rec(n):
        k = n.get("kind")
        if k == "ContinueStmt":
            return True
        if k in ("ForStmt", "WhileStmt", "DoStmt"):
            return False
        return any(rec(c) for c in kids(n))
    return rec(body)


def _loop_break(body):
    """True if `body` contains a `break` that binds to the enclosing loop (a nested loop or switch captures its own)."""
    def rec(n):
        k = n.get("kind")
        if k == "BreakStmt":
            return True
        if k in ("ForStmt", "WhileStmt", "DoStmt", "SwitchStmt"):
            return False
        return any(rec(c) for c in kids(n))
    return rec(body)


def _zero_literal(n):
    x = strip(n)
    return x.get("kind") == "IntegerLiteral" and x.get("value") == "0"


def r39_check(n):
    """R39 precondition: no break/continue that binds to this do-while(0)."""
    body = kids(n)[0]
    if _loop_continue(body) or _loop_break(body):
        raise Reject("R39", "do-while(0) body contains a break or continue that binds to the loop", n)


def r39_macro_names(ast, text, main_file):
    """R39 (macro form): names of the macros whose invocation in the main file is a do { S } while (0) statement."""
    names = set()

    def visit(n):
        if n.get("kind") == "DoStmt" and len(kids(n)) == 2 and _zero_literal(kids(n)[1]):
            b = n.get("range", {}).get("begin", {})
            loc = b.get("expansionLoc")
            if loc and loc.get("_file") == main_file and "spellingLoc" in b:
                m = re.match(r"[A-Za-z_]\w*", text[loc["offset"]:])
                if m:
                    r39_check(n)
                    names.add(m.group(0))
        for c in kids(n):
            visit(c)
    visit(ast)
    return names


# ----------------------------------------------------------------------------
# R55 / R56 (v1.22): forwarding macros defined in the main file.
#   R56  `#define A(p1, .., pn) F(p1, .., pn)` (F an ordinary function, never a macro), every code-level use `A(e1, .., en)`
#        -> `F(e1, .., en)` (only the identifier token A is replaced; arguments and parentheses stay).
#   R55  `#define M(x) x` (or `(x)`), the statement `v = M(v);` (v a non-volatile, non-aggregate variable) -> `;`.
# Both only fire on the exact shapes; any other use of the macro leaves it alone (no change, the later rules decide).

R56_KEYWORDS = frozenset(["sizeof", "_Alignof", "alignof", "__alignof__", "__alignof", "typeof", "__typeof__", "typeof_unqual",
                          "_Generic", "if", "while", "for", "switch", "return", "do", "else", "case", "default", "goto",
                          "__builtin_offsetof", "_Static_assert", "static_assert", "__attribute__", "__asm__", "asm", "__asm",
                          "defined", "__extension__"])
R56_ID = re.compile(r"[A-Za-z_]\w*")
R56_NUMBER = re.compile(r"\.?[0-9](?:[eEpP][+-]|[\w.])*")


def code_idents(text, dirs):
    """(offset, name) of every identifier token of the code: not in a comment, a string or character literal,
    or a preprocessor directive."""
    spans = sorted((s, e) for s, e, _, _ in dirs)
    out, i, n, k = [], 0, len(text), 0
    while i < n:
        while k < len(spans) and spans[k][1] <= i:
            k += 1
        if k < len(spans) and spans[k][0] <= i < spans[k][1]:
            i = spans[k][1]
            continue
        c = text[i]
        if text.startswith("/*", i):
            j = text.find("*/", i + 2)
            i = n if j < 0 else j + 2
        elif text.startswith("//", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif c in "\"'":
            j = i + 1
            while j < n and text[j] != c:
                j += 2 if text[j] == "\\" else 1
            i = j + 1
        elif c.isdigit() or (c == "." and i + 1 < n and text[i + 1].isdigit()):
            i = R56_NUMBER.match(text, i).end()
        elif c.isalpha() or c == "_":
            m = R56_ID.match(text, i)
            out.append((i, m.group(0)))
            i = m.end()
        else:
            i += 1
    return out


def _balanced(s):
    d = 0
    for ch in s:
        d += ch == "("
        d -= ch == ")"
        if d < 0:
            return False
    return d == 0


def forwarding_macros(text, dirs):
    """Candidates among the macros defined in the main file: name -> {kind: alias|identity, params, body, target, end}.
    A candidate has exactly one `#define` and no `#undef` in the file, written on one line without comments."""
    count, last = {}, {}
    for s, e, d, name in dirs:
        if d in ("define", "undef") and name:
            count[name] = count.get(name, 0) + (1 if d == "define" else 100)
            last[name] = (s, e)
    out = {}
    for name, c in count.items():
        if c != 1:
            continue
        s, e = last[name]
        full = text[s:e]
        if "\\\n" in full or "\\\r" in full or "/*" in full or "//" in full:
            continue
        m = re.fullmatch(r"[ \t]*#[ \t]*define[ \t]+(\w+)\(([^()]*)\)[ \t]+(.*?)[ \t]*\r?\n?", full, re.S)
        if not m or m.group(1) != name:
            continue
        params = [p.strip() for p in m.group(2).split(",")]
        if not params or not all(R56_ID.fullmatch(p) for p in params) or len(set(params)) != len(params):
            continue
        body = m.group(3)
        if len(params) == 1 and re.sub(r"\s+", "", body) in (params[0], "(" + params[0] + ")"):
            out[name] = {"kind": "identity", "params": params, "body": body, "end": e}
            continue
        mb = re.fullmatch(r"([A-Za-z_]\w*)\s*\((.*)\)", body, re.S)
        if mb and mb.group(1) not in R56_KEYWORDS and mb.group(1) != name and _balanced(mb.group(2)):
            args = split_top_commas(mb.group(2))
            if args == params:
                out[name] = {"kind": "alias", "params": params, "body": body, "target": mb.group(1), "end": e}
    return out


def macro_table_text(cfg, profile, src):
    """name -> raw definition line of the `clang -E -dM` dump of the main file (all macros, object-like too)."""
    cmd = clang_command(cfg, profile, src, False)
    cmd = [c for c in cmd if c != "-fsyntax-only"]
    cmd[-1:-1] = ["-E", "-dM"]
    p = subprocess.run(cmd, capture_output=True, text=True, env=clang_env())
    if p.returncode != 0:
        raise Reject("PARSE", "clang -E -dM failed: " + p.stderr[:300])
    table = {}
    for line in p.stdout.splitlines():
        m = re.match(r"#define\s+(\w+)(.*)$", line)
        if m:
            table[m.group(1)] = line
    return table


def _squash(s):
    return re.sub(r"\s+", "", s)


def forwarding_in_effect(cands, table, ast):
    """Keep the candidates whose definition is the one that is in effect at the end of the translation unit."""
    funcs = {d.get("name") for d in kids(ast) if d.get("kind") == "FunctionDecl"}
    ok = {}
    for name, c in cands.items():
        want = "#define " + name + "(" + ",".join(c["params"]) + ")" + c["body"]
        if _squash(table.get(name, "")) != _squash(want):
            continue
        if c["kind"] == "alias" and (c["target"] in table or c["target"] not in funcs):
            continue
        ok[name] = c
    return ok


def r56(cfg, text, ast, main_file, profile):
    """R56: replace the identifier A by F at every code-level use of an alias macro `#define A(p..) F(p..)`."""
    dirs = directives(text)
    cands = {n: c for n, c in forwarding_macros(text, dirs).items() if c["kind"] == "alias"}
    if not cands:
        return text, []
    cands = forwarding_in_effect(cands, macro_table_text(cfg, profile, Path(main_file)), ast)
    if not cands:
        return text, []
    low = Lowerer(text, main_file)
    toks = code_idents(text, dirs)
    plan = {}
    for name, c in cands.items():
        sites, good = [], True
        for o, nm in toks:
            if nm != name:
                continue
            j = o + len(name)
            while j < len(text) and text[j].isspace():
                j += 1
            if o < c["end"] or j >= len(text) or text[j] != "(":
                good = False
                break
            try:
                spans, close = low.paren_args(j)
            except (IndexError, ValueError):
                good = False
                break
            if len(spans) != len(c["params"]):
                good = False
                break
            sites.append(o)
        if good and sites:
            plan[name] = sites
    fn_of = {}
    for f in top_decls(ast, main_file):
        if f.get("kind") == "FunctionDecl" and has_body(f):
            r = f.get("range", {})
            b, e = r.get("begin", {}), r.get("end", {})
            if "offset" in b and "offset" in e:
                fn_of[f["name"]] = (b["offset"], e["offset"])
    for name, sites in sorted(plan.items()):
        for o in sites:
            low.fn = next((k for k, (b, e) in fn_of.items() if b <= o <= e), None)
            low.edit(o, o + len(name), cands[name]["target"], "R56", None)
    return low.apply(), low.log


def r55(cfg, text, ast, main_file, profile):
    """R55: delete the statement `v = M(v);` when M is the identity macro `#define M(x) x` of the main file."""
    dirs = directives(text)
    cands = {n: c for n, c in forwarding_macros(text, dirs).items() if c["kind"] == "identity"}
    if not cands:
        return text, []
    cands = forwarding_in_effect(cands, macro_table_text(cfg, profile, Path(main_file)), ast)
    if not cands:
        return text, []
    low = Lowerer(text, main_file)
    alt = "|".join(re.escape(n) for n in sorted(cands))

    def statement(c):
        if c.get("kind") != "BinaryOperator" or c.get("opcode") != "=" or len(kids(c)) != 2:
            return
        lhs, rhs = strip(kids(c)[0]), strip(kids(c)[1])
        if lhs.get("kind") != "DeclRefExpr" or rhs.get("kind") != "DeclRefExpr":
            return
        a, b = lhs.get("referencedDecl", {}), rhs.get("referencedDecl", {})
        if a.get("id") != b.get("id") or a.get("kind") not in ("VarDecl", "ParmVarDecl"):
            return
        for t in (lhs.get("type", {}), rhs.get("type", {}), a.get("type", {})):
            q = t.get("desugaredQualType") or t.get("qualType", "")
            if "volatile" in str(t) or re.search(r"\b(?:struct|union)\b|\[", q):
                return
        s = c.get("range", {}).get("begin", {})
        if not low.plain(s):
            return
        pat = re.compile(re.escape(a["name"]) + r"\s*=\s*(" + alt + r")\s*\(\s*" + re.escape(a["name"]) + r"\s*\)\s*;")
        m = pat.match(text, s["offset"])
        if not m:
            return
        low.edit(s["offset"], m.end(), "; /* R55 removed: " + " ".join(m.group(0).split()) + " */", "R55", c)

    def visit(n):
        k, ch = n.get("kind"), kids(n)
        if k == "CompoundStmt":
            for c in ch:
                statement(c)
        elif k == "IfStmt" and ch:
            for c in (ch[-2:] if n.get("hasElse") else ch[-1:]):   # the unbraced then/else bodies, never the condition
                statement(c)
        elif k in ("WhileStmt", "ForStmt") and ch:
            statement(ch[-1])
        elif k == "DoStmt" and ch:
            statement(ch[0])
        for c in ch:
            visit(c)

    for f in top_decls(ast, main_file):
        if f.get("kind") == "FunctionDecl" and has_body(f):
            low.fn = f["name"]
            visit(f)
    return low.apply(), low.log


# ----------------------------------------------------------------------------
# R58 (v1.22, opt-in: `--do-while-normalise`): `do { S } while (C);`  ->  `while (1) { S if (!(C)) break; }`.
# QCP 2.1.4 can crash (segmentation fault) in the second symbolic pass over a do-while body; the loop written this way is accepted.

R58_ID = re.compile(r"[A-Za-z_]\w*")


def _body_declared_names(body):
    """Names declared directly in the compound statement `body` (variables, typedefs, functions, enumerators)."""
    out = set()

    def walk_decl(d):
        if d.get("name"):
            out.add(d["name"])
        for c in kids(d):
            if c.get("kind") in ("EnumConstantDecl", "EnumDecl", "VarDecl", "TypedefDecl", "FunctionDecl"):
                walk_decl(c)
    for c in kids(body):
        if c.get("kind") == "DeclStmt":
            for d in kids(c):
                walk_decl(d)
        if c.get("kind") == "LabelStmt" and c.get("name"):
            out.add(c["name"])
    return out


def r58(text, ast, main_file):
    """R58: `do { S } while (C);` -> `while (1) { S if (!(C)) break; }`.
    Conditions (else the rule rejects): S is a block, no `continue` binds to this loop, C has no assignment or increment
    (R15/R16 have already moved those), C is spelled without line comments, no name declared at the top level of S
    occurs in C (the condition moves into the scope of S), the do/while keywords and the `while (C);` are plain text."""
    low = Lowerer(text, main_file)

    def handle(n):
        body, cond = kids(n)[0], kids(n)[1]
        rb, re_ = n.get("range", {}).get("begin"), n.get("range", {}).get("end")
        if not (low.plain(rb) and low.plain(re_)) and _zero_literal(cond):
            # v1.23.10: a `do { S } while (0)` that comes from a macro expansion (XNN_UNREACHABLE, XNN_FALLTHROUGH-style
            # wrappers) never iterates; it needs no rewrite and is left untouched. Any other macro-made do-while still
            # reaches low.span below and is rejected (MACRO).
            return
        if body.get("kind") != "CompoundStmt":
            raise Reject("R58", "do-while body is not a block", n)
        if _loop_continue(body):
            raise Reject("R58", "do-while body contains a continue that binds to the loop (it would skip the moved condition)", n)
        if _cond_side_effect(cond):
            raise Reject("R58", "do-while condition has an assignment or increment", n)
        s0, _ = low.span(n, "do-while statement")
        bs, be = low.span(body, "do-while body")
        ne = low.stmt_end(n)
        if not re.fullmatch(r"do\s*", low.text[s0:bs]):
            raise Reject("R58", "do-while with comments or unusual spelling before the body", n)
        m = re.fullmatch(r"\s*while\s*\((.*)\)\s*;", low.text[be:ne], re.S)
        if not m:
            raise Reject("R58", "do-while with comments or unusual spelling around the condition", n)
        c = m.group(1).strip()
        if not c or "//" in c or c.count("(") != c.count(")"):
            raise Reject("R58", "do-while condition text cannot be moved verbatim", n)
        clash = _body_declared_names(body) & set(R58_ID.findall(c))
        if clash:
            raise Reject("R58", f"the condition mentions {sorted(clash)}, which the body declares at its top level (capture)", n)
        low.edit(s0, bs, "while (1) ", "R58", n)
        close = be - 1
        assert low.text[close] == "}"
        ls = low.text.rfind("\n", 0, close) + 1
        if low.text[ls:close].strip() == "":
            ind = low.text[ls:close]
            low.edit(ls, ls, f"{ind}  if (!({c})) break;  /* R58: moved from the do-while condition */\n", "R58", body, original="")
        else:
            low.edit(close, close, f" if (!({c})) break; /* R58 */ ", "R58", body, original="")
        low.edit(be, ne, "", "R58", n)

    def visit(n):
        if n.get("kind") == "DoStmt" and len(kids(n)) == 2:
            handle(n)
        for c in kids(n):
            visit(c)

    for f in top_decls(ast, main_file):
        if f.get("kind") == "FunctionDecl" and has_body(f):
            low.fn = f["name"]
            visit(f)
    return low.apply(), low.log


# ----------------------------------------------------------------------------
# R59 (v1.23, opt-in: `--alpha-rename-shadowed`): alpha-renaming of block-scope locals that shadow a local or parameter of an
# enclosing scope of the same function. QCP names memory cells by variable name, so a shadowed outer local cannot be named in an
# Assert any more and the verification conditions of the inner scope are unbalanced (w35 T3, E1 c05). The rename is purely lexical.

def _tu_names(ast):
    names = set()

    def rec(n):
        if isinstance(n, dict):
            if isinstance(n.get("name"), str):
                names.add(n["name"])
            rd = n.get("referencedDecl")
            if isinstance(rd, dict) and isinstance(rd.get("name"), str):
                names.add(rd["name"])
            for c in n.get("inner", []) or []:
                rec(c)
    rec(ast)
    return names


def r59(text, ast, main_file):
    """R59: every local variable declared in a nested scope with the name of a local variable or parameter that is visible
    at that point (same function) is renamed, with all its uses, to `<name>__s<depth>` (made unique against every identifier
    of the program). Refused (R59): a declaration or a use of a renamed variable or of the shadowed variable that is not
    plain main-file text (macro expansion, macro argument, other file); `static`/`extern` locals; `&v` of a renamed variable or
    an array-typed renamed variable; a function with a label or `goto`; a token with the variable's name in its scope that is not
    a recognised use (member name, asm operand name, `typeof` operand, ...)."""
    low = Lowerer(text, main_file)
    used = set(re.findall(r"[A-Za-z_]\w*", text)) | _tu_names(ast)
    sites = []            # (decl, depth, shadowed decl, function name)
    uses = {}             # decl id -> [DeclRefExpr nodes]
    funcs_with_labels = set()

    def is_local(d):
        return d.get("kind") in ("VarDecl", "ParmVarDecl")

    def collect_function(f):
        fname = f["name"]
        has_label = [False]
        scopes = [{}]
        for p in kids(f):
            if p.get("kind") == "ParmVarDecl" and p.get("name"):
                scopes[0][p["name"]] = p

        def declare(d, scope_node):
            nm = d.get("name")
            if not nm:
                return
            for s in reversed(scopes):
                if nm in s:
                    sites.append((d, len(scopes) - 1, s[nm], fname, scope_node))
                    break
            scopes[-1][nm] = d

        def walk(n, scope_node):
            k = n.get("kind")
            if k in ("LabelStmt", "GotoStmt", "IndirectGotoStmt"):
                has_label[0] = True
            if k == "DeclRefExpr" and is_local(n.get("referencedDecl", {})):
                uses.setdefault(n["referencedDecl"]["id"], []).append(n)
            if k in ("CompoundStmt", "ForStmt"):
                scopes.append({})
                for c in kids(n):
                    walk(c, n)
                scopes.pop()
                return
            if k == "DeclStmt":
                for d in kids(n):
                    if d.get("kind") == "VarDecl":
                        declare(d, scope_node)
                    walk(d, scope_node)
                return
            for c in kids(n):
                walk(c, scope_node)
        for c in kids(f):
            if c.get("kind") == "CompoundStmt":
                walk(c, c)
        if has_label[0]:
            funcs_with_labels.add(fname)

    for f in top_decls(ast, main_file):
        if f.get("kind") == "FunctionDecl" and has_body(f):
            collect_function(f)
    if not sites:
        return text, []
    edits = {}            # offset -> (length, old name, new name, function)
    plan = []
    for d, depth, outer, fname, scope_node in sites:
        nm = d["name"]
        if fname in funcs_with_labels:
            raise Reject("R59", f"{fname} has a label or goto; the scope analysis does not cover it", d)
        for x in (d, outer):
            if x.get("storageClass") in ("static", "extern"):
                raise Reject("R59", f"{nm}: the shadowing or the shadowed declaration is {x['storageClass']}", d)
        if not (low.plain(d.get("loc")) and low.plain(outer.get("loc"))):
            raise Reject("R59", f"{nm}: the shadowing or the shadowed declaration is not plain main-file text (macro)", d)
        if "[" in (d.get("type", {}).get("qualType", "")):
            raise Reject("R59", f"{nm}: array-typed shadowing variable", d)
        refs = uses.get(d["id"], [])
        for r in refs:
            b = r.get("range", {}).get("begin")
            if not low.plain(b):
                raise Reject("R59", f"{nm}: a use is inside a macro expansion or a macro argument", r)
        new = f"{nm}__s{depth}"
        while new in used:
            new += "_"
        used.add(new)
        plan.append((d, refs, nm, new, fname, scope_node))
    address_taken = set()

    def addr(n):
        if n.get("kind") == "UnaryOperator" and n.get("opcode") == "&":
            v = strip(kids(n)[0])
            if v.get("kind") == "DeclRefExpr":
                address_taken.add(v.get("referencedDecl", {}).get("id"))
        for c in kids(n):
            addr(c)
    for f in top_decls(ast, main_file):
        if f.get("kind") == "FunctionDecl" and has_body(f):
            addr(f)
    for d, refs, nm, new, fname, scope_node in plan:
        if d["id"] in address_taken:
            raise Reject("R59", f"{nm}: the address of the renamed variable is taken", d)
        for node, length in [(d, None)] + [(r, None) for r in refs]:
            loc = node["loc"] if node is d else node["range"]["begin"]
            off, ln = loc["offset"], loc["tokLen"]
            if text[off:off + ln] != nm:
                raise Reject("R59", f"{nm}: the token at the recorded location is {text[off:off + ln]!r}", node)
            edits[off] = (ln, nm, new, fname)
    # every token spelled like a renamed variable inside its scope must be a recognised use
    toks = code_idents(text, directives(text))
    for d, refs, nm, new, fname, scope_node in plan:
        s = d["loc"]["offset"]
        e_loc = scope_node.get("range", {}).get("end", {})
        if not low.plain(e_loc):
            raise Reject("R59", f"{nm}: the end of the scope is not plain text", d)
        e = e_loc["offset"] + e_loc["tokLen"]
        for o, t in toks:
            if t == nm and s <= o < e and o not in edits:
                raise Reject("R59", f"{nm}: a token with this name inside its scope (offset {o}) is not a recognised use", d)
    for off, (ln, nm, new, fname) in sorted(edits.items()):
        low.fn = fname
        low.edit(off, off + ln, new, "R59", None)
    return low.apply(), low.log


# ----------------------------------------------------------------------------
# R62 / R63 / R64 (v1.23.3, opt-in): GNU attributes that QCP 2.1.4's front end cannot parse (w35 T11).
#   R62 (--drop-always-inline)      `__attribute__((__always_inline__))` on a function definition is deleted.
#   R63 (--drop-fallthrough-attr)   the statement `__attribute__((fallthrough));` (a null statement with the attribute) becomes `;`.
#   R64 (--local-aligned-sidefile)  `__attribute__((aligned(N)))` on a local array is deleted and recorded in `<stem>.alignments.json`.

ATTR_WRAP = re.compile(r"__attribute__\s*\(\s*\(\s*$")
ATTR_CLOSE = re.compile(r"^\s*\)\s*\)")
R63_TEXT = re.compile(r"(?:__attribute__\s*\(\(\s*(?:__)?fallthrough(?:__)?\s*\)\)|\[\[\s*(?:gnu\s*::\s*)?(?:__)?fallthrough(?:__)?\s*\]\])\s*;")
ALIGN_RECORDS = []


def _attr_wrap(text, b, e):
    """Span of `__attribute__(( <text[b:e]> ))` around the attribute text [b, e), or None if the attribute list has anything else in it."""
    m = ATTR_WRAP.search(text[max(0, b - 40):b])
    c = ATTR_CLOSE.match(text[e:e + 40])
    if not m or not c:
        return None
    return b - (len(text[max(0, b - 40):b]) - m.start()), e + c.end()


def _drop_span(text, s, e):
    """Delete text[s:e] together with the whitespace that follows it when whitespace precedes it (no double blanks)."""
    if s > 0 and text[s - 1].isspace():
        while e < len(text) and text[e] in " \t":
            e += 1
    return s, e


def _own_attrs(n, kind):
    return [c for c in kids(n) if c.get("kind") == kind and not c.get("inherited")]


def r62(text, ast, main_file):
    """R62: for a function defined in the main file, the attribute `__attribute__((__always_inline__))` (also `always_inline`) written in the
    definition itself is deleted (a pure inlining directive). Refused (R62): the attribute shares its list with others, or is spelled
    through a macro. Inherited attributes (from an earlier declaration) and other attributes are untouched."""
    low = Lowerer(text, main_file)
    for f in top_decls(ast, main_file):
        if f.get("kind") != "FunctionDecl" or not has_body(f):
            continue
        for a in _own_attrs(f, "AlwaysInlineAttr"):
            b, e = a.get("range", {}).get("begin", {}), a.get("range", {}).get("end", {})
            if not (low.plain(b) and low.plain(e)):
                raise Reject("R62", f"{f['name']}: always_inline comes from a macro expansion", f)
            w = _attr_wrap(text, b["offset"], e["offset"] + e["tokLen"])
            if w is None:
                raise Reject("R62", f"{f['name']}: always_inline is not written as the only attribute of its `__attribute__((...))`", f)
            s0, e0 = _drop_span(text, *w)
            low.fn = f["name"]
            low.edit(s0, e0, "", "R62", f)
    return low.apply(), low.log


def r63(text, ast, main_file):
    """R63: an attributed statement whose only attribute is `fallthrough` and whose substatement is a null statement,
    `__attribute__((fallthrough));` (or `[[fallthrough]];`), becomes the null statement `;`. Refused (R63): any other shape."""
    low = Lowerer(text, main_file)

    def visit(n, fn):
        if n.get("kind") == "AttributedStmt":
            ch = kids(n)
            attrs = [c.get("kind") for c in ch if c.get("kind", "").endswith("Attr")]
            if "FallThroughAttr" in attrs:
                if len(ch) != 2 or attrs != ["FallThroughAttr"] or ch[1].get("kind") != "NullStmt":
                    raise Reject("R63", "an attributed statement with a fallthrough attribute that is not `attribute; ` alone", n)
                b, e = n.get("range", {}).get("begin", {}), n.get("range", {}).get("end", {})
                if not (low.plain(b) and low.plain(e)):
                    raise Reject("R63", "the fallthrough statement comes from a macro expansion", n)
                s0, e0 = b["offset"], e["offset"] + e["tokLen"]
                if not R63_TEXT.fullmatch(text[s0:e0]):
                    raise Reject("R63", f"unexpected spelling of the fallthrough statement: {text[s0:e0]!r}", n)
                low.fn = fn
                low.edit(s0, e0, ";", "R63", n)
                return
        for c in kids(n):
            visit(c, fn)
    for f in top_decls(ast, main_file):
        if f.get("kind") == "FunctionDecl" and has_body(f):
            visit(f, f["name"])
    return low.apply(), low.log


def r64(text, ast, main_file):
    """R64: on a local array variable (block scope, automatic; or, R64b, `static const` with an initialiser, which R17/R45 then make automatic) the attribute `__attribute__((aligned(N)))` (N a constant integer) is deleted
    and recorded in ALIGN_RECORDS (written as `<stem>.alignments.json` by main). Refused (R64): the attribute on a non-array local, an
    unevaluable N, a spelling other than `__attribute__((aligned(N)))` alone in its list (`_Alignas`, several attributes, macros).
    Alignment attributes on globals and parameters are not touched."""
    low = Lowerer(text, main_file)
    done = set()

    def visit(n, fn):
        if n.get("kind") == "VarDecl" and fn is not None:
            for a in _own_attrs(n, "AlignedAttr"):
                q = n.get("type", {}).get("qualType", "")
                # R64b: a `static const` array with an initialiser (R17 / R45 turn it into an automatic array afterwards, under the same conditions: read-only,
                # address not escaping) keeps its alignment fact in the side file; the attribute is never dropped without the record
                static_const = (n.get("storageClass") == "static" and q.startswith("const ") and "volatile" not in q and "[" in q and
                                any(not c.get("kind", "").endswith("Attr") for c in kids(n)))
                if (n.get("storageClass") in ("static", "extern") and not static_const) or "[" not in q:
                    raise Reject("R64", f"{n.get('name')}: aligned on a local that is not an automatic array or a static const array with initialiser ({q})", n)
                vals = [x.get("value") for x in kids(a) if x.get("kind") in ("ConstantExpr", "IntegerLiteral")]
                if len(vals) != 1 or not str(vals[0]).isdigit() or int(vals[0]) == 0 or int(vals[0]) & (int(vals[0]) - 1):
                    raise Reject("R64", f"{n.get('name')}: the alignment of the attribute is not a constant power of two", n)
                b, e = a.get("range", {}).get("begin", {}), a.get("range", {}).get("end", {})
                if not (low.plain(b) and low.plain(e)):
                    raise Reject("R64", f"{n.get('name')}: the aligned attribute comes from a macro expansion", n)
                w = _attr_wrap(text, b["offset"], e["offset"] + e["tokLen"])
                if w is None:
                    raise Reject("R64", f"{n.get('name')}: aligned is not written as the only attribute of its `__attribute__((...))`", n)
                n_al = int(vals[0])
                if w not in done:
                    done.add(w)
                    low.fn = fn
                    low.edit(w[0], w[1], f"/* R64: aligned({n_al}) recorded in alignments.json */", "R64", n)
                ALIGN_RECORDS.append({"function": fn, "variable": n["name"], "type": q, "alignment": n_al,
                                      "line": text.count("\n", 0, n["loc"]["offset"]) + 1})
        for c in kids(n):
            visit(c, fn)
    for f in top_decls(ast, main_file):
        if f.get("kind") == "FunctionDecl" and has_body(f):
            visit(f, f["name"])
    return low.apply(), low.log


# ----------------------------------------------------------------------------
# R65 (v1.23.4, opt-in: `--unsigned-intptr-arith`): `(intptr_t) p + e` with `e` unsigned and as wide as `intptr_t` -> `(uintptr_t) p + e`.
# QCP 2.1.4 rejects the pointer -> signed 64-bit conversion ("Constant size is too large", the constant 2^64; same family as QCP-017) but accepts
# `(uintptr_t) p` (w37 T1: `weights = (const int8_t*)((intptr_t) weights + nc * kc);`).

R65_CAST = re.compile(r"\(\s*intptr_t\s*\)")
R65_SIGNED = {"short": 16, "int": 32, "long": None, "long long": 64}


def _desugared(t):
    return re.sub(r"\s+", " ", ((t or {}).get("desugaredQualType") or (t or {}).get("qualType") or "").strip())


def _r65_width(cfg, name):
    """Width in bits of a standard integer type (desugared spelling, signed or unsigned) on the ISA's target; None if unknown."""
    base = re.sub(r"^unsigned ", "", name)
    if base not in R65_SIGNED:
        return None
    if base == "long":
        flags = cfg.get("target_flags", [])
        triple = next((flags[i + 1] for i, f in enumerate(flags) if f == "-target" and i + 1 < len(flags)), "")
        return 64 if re.match(r"(?:x86_64|aarch64|riscv64)", triple) else 32
    return R65_SIGNED[base]


def r65(cfg, text, ast, main_file):
    """R65: in `A + B` or `A - B` (main-file text), an operand that is `(intptr_t) P` with P a pointer and that the usual arithmetic
    conversions convert to an unsigned integer type U of the same width as intptr_t is rewritten to `(uintptr_t) P`. Equal widths make
    the conversion of the N-bit signed value to U the identity on bits, which is also what `(uintptr_t) P` converted to U is, given that
    the pointer -> integer conversion keeps the bit pattern (implementation-defined, C11 6.3.2.3p6; GCC and clang document it).
    Refused (R65): `uintptr_t` is not an unsigned type of intptr_t's width; the cast is not spelled `(intptr_t)` in plain text.
    Left alone: `(intptr_t) p + 5`, signed or narrower or wider other operands, comparisons, other contexts."""
    low = Lowerer(text, main_file)
    utypes = {_desugared(d.get("type")) for d in kids(ast) if d.get("kind") == "TypedefDecl" and d.get("name") == "uintptr_t"}

    def visit(n, fn):
        if n.get("kind") == "BinaryOperator" and n.get("opcode") in ("+", "-"):
            for c in kids(n):
                ch = kids(c)
                if c.get("kind") != "ImplicitCastExpr" or c.get("castKind") != "IntegralCast" or not ch:
                    continue
                cast = strip(ch[0])
                if cast.get("kind") != "CStyleCastExpr" or cast.get("castKind") != "PointerToIntegral" or (cast.get("type") or {}).get("qualType") != "intptr_t":
                    continue
                signed, unsigned = _desugared(cast.get("type")), _desugared(c.get("type"))
                ws, wu = _r65_width(cfg, signed), _r65_width(cfg, unsigned)
                if signed.startswith("unsigned") or not unsigned.startswith("unsigned ") or ws is None or ws != wu:
                    continue                  # the sum is signed, or the conversion widens: nothing to do
                if len(utypes) != 1 or not all(u.startswith("unsigned ") and _r65_width(cfg, u) == ws for u in utypes):
                    raise Reject("R65", f"uintptr_t is not declared as an unsigned type of {ws} bits (found {sorted(utypes)})", n)
                b = cast.get("range", {}).get("begin", {})
                if not low.plain(b):
                    raise Reject("R65", "the (intptr_t) cast comes from a macro expansion", n)
                m = R65_CAST.match(text, b["offset"])
                if not m:
                    raise Reject("R65", "the cast is not written as `(intptr_t)`", n)
                low.fn = fn
                low.edit(m.start(), m.end(), "(uintptr_t)", "R65", cast)
        for c in kids(n):
            visit(c, fn)
    for f in top_decls(ast, main_file):
        if f.get("kind") == "FunctionDecl" and has_body(f):
            visit(f, f["name"])
    return low.apply(), low.log


# ----------------------------------------------------------------------------
# R66 (v1.23.5, opt-in: `--u64-conv-provider`): the explicit conversion `(ptrdiff_t) E` / `(long long) E` / `(int64_t) E` of an expression E of a
# 64-bit unsigned type becomes `qcp_conv_u64_s64(E)` (QCP-017: QCP 2.1.4 cannot translate the conversion, "Constant size is too large").
# The provider's contract is in the common library (v1.7.1); the tool emits no declaration (a parse-only pre-include declares it for clang).

R66_PROVIDER = "qcp_conv_u64_s64"
R66_SPELLINGS = {"ptrdiff_t", "long long", "long long int", "int64_t", "long", "long int", "ssize_t", "intptr_t", "intmax_t", "__int64_t"}
# `--lp64-view` ([VEKTO-M-ilp32]): the HVX unit is proved under QCP's LP64 reading (hvx_types.h: size_t = unsigned long long, ptrdiff_t = long long),
# although Hexagon is ILP32. In that view these typedef names (the spelling of the type as written, not its Hexagon desugaring) are 64-bit.
R66_LP64_SIGNED = {"ptrdiff_t", "intptr_t", "int64_t", "long long", "long long int"}
R66_LP64_UNSIGNED = {"size_t", "uintptr_t", "uint64_t", "unsigned long long", "unsigned long long int"}
R66_INT = re.compile(r"(?:unsigned )?(?:char|short|int|long|long long)|_Bool")
R66_TYPE = re.compile(r"\(\s*([A-Za-z_][\w ]*?)\s*\)\s*")
PRE_INCLUDES = []
PROVIDER_DECL = [None]


def _r66_end(low, loc):
    """(offset, token length, macro context) of an end of a cast in main-file text: a plain token (context None), or a token written as an argument
    of a macro invocation in the main file (context = offset of that invocation); None for tokens of a macro body or of another file."""
    if low.plain(loc):
        return loc["offset"], loc["tokLen"], None
    if low.argtoken(loc):
        sp = loc["spellingLoc"]
        return sp["offset"], sp["tokLen"], loc["expansionLoc"]["offset"]
    return None


def r66(cfg, text, ast, main_file):
    """R66: an explicit cast `(T) E` (CStyleCastExpr, IntegralCast) in main-file text, with T spelled ptrdiff_t / long long / int64_t / long /
    ssize_t / intptr_t / intmax_t and 64 bits wide on the target, signed, and E of a 64-bit unsigned type, becomes `qcp_conv_u64_s64(E)`.
    C11 6.3.1.3p3: the result is implementation-defined; GCC, clang and every target of the project give E modulo 2^64 read as two's complement,
    which is the contract of the provider. A cast written by hand as an argument of a macro invocation is rewritten; refused (R66): a cast whose
    text comes from a macro body or crosses a macro boundary; the program uses the provider's name itself.
    Left alone: other target or source widths, signed or smaller sources, implicit conversions, other spellings.
    With cfg["lp64_view"] (`--lp64-view`, hvx only) the widths are those of QCP's LP64 view: a cast whose target is spelled ptrdiff_t / intptr_t /
    int64_t / long long and whose operand type is spelled size_t / uintptr_t / uint64_t / unsigned long long is rewritten even though Hexagon
    is ILP32 ([VEKTO-M-ilp32]); an operand of any other spelling (`unsigned int`, `uint32_t`, an expression that lost its typedef name) is left alone."""
    low = Lowerer(text, main_file)
    if re.search(r"\b" + R66_PROVIDER + r"\b", text):
        raise Reject("R66", f"the program already mentions {R66_PROVIDER}")

    def visit(n, fn):
        if n.get("kind") == "CStyleCastExpr" and n.get("castKind") == "IntegralCast" and kids(n):
            tgt, src_t = _desugared(n.get("type")), _desugared((kids(n)[0].get("type")))
            std = tgt in ("long", "long long") and _r65_width(cfg, tgt) == 64 and src_t.startswith("unsigned ") and _r65_width(cfg, src_t) == 64
            # --lp64-view: judged by the spelling of the types as written (QCP's view), not by the target's desugaring
            view = bool(cfg.get("lp64_view")) and ((n.get("type") or {}).get("qualType") or "").strip() in R66_LP64_SIGNED and \
                ((kids(n)[0].get("type") or {}).get("qualType") or "").strip() in R66_LP64_UNSIGNED
            if std or view:
                b, e = n.get("range", {}).get("begin", {}), n.get("range", {}).get("end", {})
                bs, es = _r66_end(low, b), _r66_end(low, e)
                # both ends are plain main-file text, or both are tokens of the same macro invocation's argument that are spelled in the main file
                # (a cast written by hand inside the arguments of a macro); a cast whose text comes from a macro body, or that starts or ends in
                # one (`(long long) MAC(n)` with a body token last), is refused
                if bs is None or es is None or bs[2] != es[2]:
                    raise Reject("R66", "the conversion comes from a macro expansion or crosses a macro boundary", n)
                m = R66_TYPE.match(text, bs[0])
                if m and re.sub(r"\s+", " ", m.group(1)) in R66_SPELLINGS:
                    end = es[0] + es[1]
                    if text[m.end():end].count("(") != text[m.end():end].count(")") or end < m.end():
                        raise Reject("R66", "the operand text of the conversion is not balanced in the main file (macro boundary)", n)
                    low.fn = fn
                    low.edit(m.start(), m.end(), R66_PROVIDER + "(", "R66", n)
                    low.edit(end, end, ")", "R66", n, original="")
        for c in kids(n):
            visit(c, fn)
    for f in top_decls(ast, main_file):
        if f.get("kind") == "FunctionDecl" and has_body(f):
            visit(f, f["name"])
    return low.apply(), low.log


# ----------------------------------------------------------------------------
# R61 (v1.23.2, opt-in: `--drop-vector-self-assign`): the statement `v = v;` of a plain local vector variable is deleted.
# On the preprocessed path `vacc = xnn_pre_store_impl(vacc);` (with `#define xnn_pre_store_impl(x) x`) is already `vacc = vacc;`, which
# R55 (macro form) cannot see and R32 rejects (w35 T10).

R61_QUAL = re.compile(r"\b(?:const|volatile|restrict|__restrict|__restrict__|_Atomic)\b")


def r61(cfg, text, ast, main_file):
    """R61: an expression statement `v = v;` (optionally `v = (v);`) whose two sides are the same local variable or parameter `v` of a
    by-value vector type with no qualifier at all (`const`, `volatile`, `restrict`, `_Atomic`), `v` not a vector tuple (struct), the statement a
    direct statement of a block or the unbraced body of if/else/while/do/for, written in plain main-file text, is replaced by an empty
    statement `;`. Anything else is left alone (R32 then rejects a vector self-assignment as before)."""
    low = Lowerer(text, main_file)

    def statement(c):
        if c.get("kind") != "BinaryOperator" or c.get("opcode") != "=" or len(kids(c)) != 2:
            return
        lhs, rhs = strip(kids(c)[0]), strip(kids(c)[1])
        if lhs.get("kind") != "DeclRefExpr" or rhs.get("kind") != "DeclRefExpr":
            return
        a, b = lhs.get("referencedDecl", {}), rhs.get("referencedDecl", {})
        if a.get("id") != b.get("id") or a.get("kind") not in ("VarDecl", "ParmVarDecl") or a.get("storageClass") in ("static", "extern"):
            return
        for t in (lhs.get("type", {}), rhs.get("type", {}), a.get("type", {})):
            q = (t.get("qualType") or "") + " " + (t.get("desugaredQualType") or "")
            if R61_QUAL.search(q) or re.search(r"^\s*(?:struct|union)\b", t.get("desugaredQualType") or t.get("qualType") or ""):
                return
        if not is_vec(cfg, a.get("type", {})):
            return
        s = c.get("range", {}).get("begin", {})
        if not low.plain(s):
            return
        pat = re.compile(re.escape(a["name"]) + r"\s*=\s*(?:\(\s*" + re.escape(a["name"]) + r"\s*\)|" + re.escape(a["name"]) + r")\s*;")
        m = pat.match(text, s["offset"])
        if not m:
            return
        low.edit(s["offset"], m.end(), "; /* R61 removed: " + " ".join(m.group(0).split()) + " */", "R61", c)

    def visit(n):
        k, ch = n.get("kind"), kids(n)
        if k == "CompoundStmt":
            for c in ch:
                statement(c)
        elif k == "IfStmt" and ch:
            for c in (ch[-2:] if n.get("hasElse") else ch[-1:]):
                statement(c)
        elif k in ("WhileStmt", "ForStmt") and ch:
            statement(ch[-1])
        elif k == "DoStmt" and ch:
            statement(ch[0])
        for c in ch:
            visit(c)

    for f in top_decls(ast, main_file):
        if f.get("kind") == "FunctionDecl" and has_body(f):
            low.fn = f["name"]
            visit(f)
    return low.apply(), low.log


# ----------------------------------------------------------------------------
# R60 (v1.23.1, opt-in: `--brace-case-body`): the unbraced expression statement that directly follows a `case N:` / `default:` label is
# wrapped in braces: `case 3: *d++ = *input++;` -> `case 3: { *d++ = *input++; }`. R23 handles `*p++` only as a direct statement of a
# compound statement; in the label's substatement position it rejects (w35 T8, `xnn_load_tail_safe_*`).

def r60(text, ast, main_file):
    """R60: for every CaseStmt/DefaultStmt whose substatement (the single statement after the label) is an expression statement, wrap exactly
    that statement in `{ }`. The following statements and the fall-through stay as they are. Refused (R60): a declaration directly after
    the label; a substatement that is not plain main-file text (macro). Other substatements (compound, break, return, if, a further label,
    an attributed statement, ...) are left alone."""
    low = Lowerer(text, main_file)

    def visit(n):
        k = n.get("kind")
        if k in ("CaseStmt", "DefaultStmt") and kids(n):
            sub = kids(n)[-1]
            sk = sub.get("kind", "")
            if sk == "DeclStmt":
                raise Reject("R60", "a declaration directly after a case or default label", n)
            if sk and not sk.endswith("Stmt"):      # an expression statement (expressions are not named ...Stmt)
                s, _ = low.span(sub, "case substatement")
                e = low.stmt_end(sub)
                before = low.text[:s].rstrip()
                if not before.endswith(":"):
                    raise Reject("R60", "the substatement does not directly follow the label's colon", n)
                low.edit(s, s, "{ ", "R60", n, original="")
                low.edit(e, e, " }", "R60", n, original="")
        for c in kids(n):
            visit(c)

    for f in top_decls(ast, main_file):
        if f.get("kind") == "FunctionDecl" and has_body(f):
            low.fn = f["name"]
            visit(f)
    return low.apply(), low.log


R59_ANON = re.compile(r"\((?:unnamed|anonymous)(?: (struct|union|enum))? at [^)]*\)")


def _anon_normaliser():
    """Type spellings of anonymous records carry the parsed file's path and the position (`(unnamed struct at <path>:2:17)`), which differ
    between the original and the re-parsed copy and move when a rename changes a column. Number the anonymous types in order of appearance."""
    seen = {}

    def norm(s):
        if not isinstance(s, str):
            return s

        def one(m):
            return f"(anonymous {m.group(1) or 'record'} #{seen.setdefault(m.group(0), len(seen))})"
        return R59_ANON.sub(one, s)
    return norm


def ast_binding_signature(ast, main_file):
    """Like ast_signature, but local variables and parameters are identified by their order of declaration instead of their
    name (equal signatures before and after an alpha-renaming mean that every use is bound to the same declaration)."""
    order = {}
    anon = _anon_normaliser()

    def number(i):
        return order.setdefault(i, len(order))

    def sig(n):
        d, t = n.get("referencedDecl") or {}, n.get("type") or {}
        v = n.get("value")
        q, dq = anon(t.get("qualType")), anon(t.get("desugaredQualType"))
        name = n.get("name")
        if n.get("kind") in ("VarDecl", "ParmVarDecl") and n.get("id") is not None:
            name = ("local", number(n["id"]))
        dname = d.get("name")
        if d.get("kind") in ("VarDecl", "ParmVarDecl") and d.get("id") in order:
            dname = ("local", order[d["id"]])
        if n.get("kind") == "StringLiteral":
            v = v.replace(main_file, "<main file>") if isinstance(v, str) else v
            q, dq = re.sub(r"\[\d+\]", "[N]", q or ""), re.sub(r"\[\d+\]", "[N]", dq or "")
        return (n.get("kind"), n.get("opcode"), name, v, n.get("castKind"), n.get("valueCategory"),
                n.get("isPostfix"), n.get("storageClass"), n.get("init"), q, dq,
                d.get("kind"), dname, tuple(sig(c) for c in kids(n)))
    return [sig(d) for d in top_decls(ast, main_file)]


def ast_signature(ast, main_file, case_braces=False, drop_attrs=(), intptr_norm=False, conv_long64=None, lp64_view=False):
    """Location-free structure of the top-level declarations of the main file (kinds, operators, names, types, literal
    values, casts, referenced declarations): equal signatures mean the same program meaning for the tool.
    case_braces: a `{ expr; }` that is the single substatement of a case/default label is compared as `expr` (R60)."""
    anon = _anon_normaliser()

    def children(n):
        ch = [c for c in kids(n) if c.get("kind") not in drop_attrs] if drop_attrs else kids(n)
        if case_braces and n.get("kind") in ("CaseStmt", "DefaultStmt") and ch:
            last = ch[-1]
            if last.get("kind") == "CompoundStmt" and len(kids(last)) == 1 and not kids(last)[0].get("kind", "Stmt").endswith("Stmt"):
                return ch[:-1] + [kids(last)[0]]
        return ch

    def sig(n):
        if lp64_view:        # R66 under --lp64-view: the unit is compared under QCP's reading, in which integer types are interchangeable up to
            kk = n.get("kind")       # the rewritten conversion: `(T) E` (u64 -> s64 by spelling) and `qcp_conv_u64_s64(E)` are one node, implicit integral casts vanish
            if kk == "CallExpr" and callee_name(n) == R66_PROVIDER and len(kids(n)) == 2:
                a0 = kids(n)[1]
                while a0.get("kind") in ("ImplicitCastExpr", "ParenExpr") and (a0.get("kind") == "ParenExpr" or a0.get("castKind") == "IntegralCast"):
                    a0 = kids(a0)[0]
                return ("U2S", sig(a0))
            if kk == "CStyleCastExpr" and n.get("castKind") == "IntegralCast" and kids(n) and \
                    ((n.get("type") or {}).get("qualType") or "").strip() in R66_LP64_SIGNED and \
                    ((kids(n)[0].get("type") or {}).get("qualType") or "").strip() in R66_LP64_UNSIGNED:
                a0 = kids(n)[0]
                while a0.get("kind") in ("ImplicitCastExpr", "ParenExpr") and (a0.get("kind") == "ParenExpr" or a0.get("castKind") == "IntegralCast"):
                    a0 = kids(a0)[0]
                return ("U2S", sig(a0))
            if kk == "ImplicitCastExpr" and n.get("castKind") == "IntegralCast" and kids(n):
                return sig(kids(n)[0])
        if conv_long64 is not None:      # R66: `(T) E` (u64 -> s64) and `qcp_conv_u64_s64(E)` compare as one node; same-width integral casts are invisible
            kk = n.get("kind")
            if kk == "CallExpr" and callee_name(n) == R66_PROVIDER and len(kids(n)) == 2:
                a0 = kids(n)[1]
                while a0.get("kind") in ("ImplicitCastExpr", "ParenExpr") and (a0.get("kind") == "ParenExpr" or a0.get("castKind") == "IntegralCast"):
                    a0 = kids(a0)[0]
                return ("U2S", sig(a0))
            if kk == "CStyleCastExpr" and n.get("castKind") == "IntegralCast" and kids(n) and _desugared(n.get("type")) in ("long", "long long") and \
                    _desugared(kids(n)[0].get("type")).startswith("unsigned "):
                a0 = kids(n)[0]
                while a0.get("kind") in ("ImplicitCastExpr", "ParenExpr") and (a0.get("kind") == "ParenExpr" or a0.get("castKind") == "IntegralCast"):
                    a0 = kids(a0)[0]
                return ("U2S", sig(a0))
            if kk == "ImplicitCastExpr" and n.get("castKind") == "IntegralCast" and kids(n):
                a, b2 = _desugared(n.get("type")), _desugared(kids(n)[0].get("type"))
                same = lambda x: re.sub(r"^unsigned ", "", x) in ("long", "long long") and (conv_long64 or x.endswith("long long"))
                if same(a) and same(b2) and a.startswith("unsigned ") == b2.startswith("unsigned "):
                    return sig(kids(n)[0])
        if intptr_norm:      # R65: `(unsigned T)(intptr_t) p` and `(uintptr_t) p` compare as the same pointer-to-unsigned conversion
            kk = n.get("kind")
            if kk == "ImplicitCastExpr" and n.get("castKind") == "IntegralCast" and kids(n):
                c0 = strip(kids(n)[0])
                if c0.get("kind") == "CStyleCastExpr" and c0.get("castKind") == "PointerToIntegral" and (c0.get("type") or {}).get("qualType") in ("intptr_t", "uintptr_t"):
                    return ("PtrToUInt", tuple(sig(c) for c in kids(c0)))
            if kk == "CStyleCastExpr" and n.get("castKind") == "PointerToIntegral" and (n.get("type") or {}).get("qualType") == "uintptr_t":
                return ("PtrToUInt", tuple(sig(c) for c in kids(n)))
        if "FallThroughAttr" in drop_attrs and n.get("kind") == "AttributedStmt":
            ck = [c.get("kind") for c in kids(n)]
            if ck == ["FallThroughAttr", "NullStmt"]:
                return sig(kids(n)[1])       # `attribute;` compares as the null statement
        d, t = n.get("referencedDecl") or {}, n.get("type") or {}
        v = n.get("value")
        q, dq = anon(t.get("qualType")), anon(t.get("desugaredQualType"))
        if (intptr_norm or conv_long64 is not None or lp64_view) and (dq or q):
            q = dq = dq or q         # R65 / R66
        if lp64_view and dq and R66_INT.fullmatch(re.sub(r"\s+", " ", dq)):
            q = dq = "INT"           # --lp64-view: the width of an integer type is exactly what the two views disagree on: the typedef sugar of an arithmetic result (`size_t` vs `unsigned long`) follows the operands; compare canonical types
        if conv_long64:      # R66: on a target with 64-bit `long`, `long` and `long long` are interchangeable in the comparison
            q, dq = (re.sub(r"@LL@", "long long", re.sub(r"\blong\b(?! double)", "@LL@", re.sub(r"\blong long\b", "@LL@", x))) if x else x for x in (q, dq))
        if n.get("kind") == "StringLiteral":
            # __FILE__ and assert messages carry the path of the parsed copy (and so its length)
            v = v.replace(main_file, "<main file>") if isinstance(v, str) else v
            q, dq = re.sub(r"\[\d+\]", "[N]", q or ""), re.sub(r"\[\d+\]", "[N]", dq or "")
        return (n.get("kind"), n.get("opcode"), n.get("name"), v, n.get("castKind"), n.get("valueCategory"),
                n.get("isPostfix"), n.get("storageClass"), n.get("init"), q, dq,
                d.get("kind"), d.get("name"), anon((d.get("type") or {}).get("qualType")), tuple(sig(c) for c in children(n)))
    return [sig(d) for d in top_decls(ast, main_file)]


R34_TYPES = ("uint32_t *", "unsigned int *")
R36_SKIP_BIN = RELOPS | {"&&", "||"}
R36_PLAIN_KINDS = ("DeclRefExpr", "MemberExpr", "ArraySubscriptExpr", "CallExpr", "ParenExpr")


def _prefix_var(n):
    n = strip(n)
    if n.get("kind") == "UnaryOperator" and n.get("opcode") in ("++", "--") and not n.get("isPostfix"):
        v = strip(kids(n)[0])
        if v.get("kind") == "DeclRefExpr" and v.get("referencedDecl", {}).get("kind") in ("VarDecl", "ParmVarDecl"):
            return n, v
    return None


# ----------------------------------------------------------------------------
# R17b (v1.23.7, opt-in: `--trust-intrinsic-vocabulary`; `--preprocessed` only): R17 (and R45) turn a function-local `static const` array into an
# automatic one and must be sure that no callee keeps the array's address. Without a system-header location (a preprocessed unit) the callee
# `_mm*` cannot be confirmed. R17b confirms it from the intrinsic headers themselves: the profile's system headers are parsed once (a stub
# translation unit) and the callee is accepted when (a) the unit only declares it (no body anywhere in the unit), (b) its name is declared as a
# function in the system intrinsic headers and matches the ISA's pure_regex (reads only), (c) the system header's signature takes a
# pointer-to-const at every argument position that receives the array, returns no pointer and is not variadic, (d) the unit's declaration has
# the same number of parameters and a pointer-to-const at the same positions (the array is const; a non-const parameter in the unit is refused).

R17_VOCAB = [None]          # the cfg of the run while R17b is active (preprocessed + flag), else None
VOCAB_ACCEPTED = []         # audit: callees accepted by R17b, written to the result JSON
_HEADER_CACHE = {}


def _header_intrinsics(cfg):
    """name -> FunctionDecl of the `_mm*` functions that the x86 profile's system headers declare (parsed once per run)."""
    key = (cfg.get("_isa"), tuple(cfg.get("profile_order", ())))
    if key not in _HEADER_CACHE:
        with tempfile.TemporaryDirectory(prefix="rvv_ptr_lower_hdr_") as d:
            stub = Path(d) / "stub.c"
            stub.write_text("\n")
            profile, ast, _ = parse(cfg, stub, preprocessed=False)
            annotate_files(ast, {"file": None})
            sysd = [os.path.realpath(x) + os.sep for x in system_dirs(cfg)]
            out = {}
            for f in kids(ast):
                if f.get("kind") == "FunctionDecl" and f.get("name", "").startswith("_mm"):
                    fl = node_file(f)
                    if fl and (os.path.realpath(fl) + os.sep).startswith(tuple(sysd)):
                        out.setdefault(f["name"], f)
            _HEADER_CACHE[key] = out
    return _HEADER_CACHE[key]


def _ptr_to_const(q):
    return q.count("*") == 1 and bool(re.search(r"\bconst\b", q.split("*")[0]))


def _vocab_ok(cfg, fn_decls, defs, call, array_id):
    """R17b conditions (a)-(d) for one call that receives the array `array_id`."""
    c = strip(kids(call)[0])
    ref = c.get("referencedDecl", {}) if c.get("kind") == "DeclRefExpr" else {}
    d = fn_decls.get(ref.get("id"))
    nm = (d or {}).get("name", "")
    if d is None or nm in defs or not re.match(cfg["pure_regex"], nm):
        return False
    h = _header_intrinsics(cfg).get(nm)
    if h is None:
        return False
    hp = [x for x in kids(h) if x.get("kind") == "ParmVarDecl"]
    up = [x for x in kids(d) if x.get("kind") == "ParmVarDecl"]
    hq = h.get("type", {}).get("qualType", "")
    if len(hp) != len(up) or "..." in hq or "*" in hq.split("(")[0]:
        return False
    args = kids(call)[1:]
    hit = [j for j, a in enumerate(args) if array_id in decl_refs(a)]
    if not hit or any(j >= len(hp) or not _ptr_to_const(hp[j].get("type", {}).get("qualType", "")) or
                      not _ptr_to_const(up[j].get("type", {}).get("qualType", "")) for j in hit):
        return False
    VOCAB_ACCEPTED.append({"callee": nm, "argument_positions": hit, "header_signature": hq})
    return True


def make_system_intrinsic(ast, sysdirs):
    fn_decls = {d.get("id"): d for d in kids(ast) if d.get("kind") == "FunctionDecl"}
    real_sysdirs = [os.path.realpath(d) + os.sep for d in sysdirs]

    def system_intrinsic(call):
        """True if the callee is a compiler builtin or is declared in a system header
        (clang resource or libc include directory). A function that the kernel file itself
        defines or declares does not qualify, whatever its name."""
        c = strip(kids(call)[0])
        ref = c.get("referencedDecl", {}) if c.get("kind") == "DeclRefExpr" else {}
        d = fn_decls.get(ref.get("id"))
        if d is None:
            return False
        if d.get("isImplicit") or d.get("name", "").startswith("__builtin_"):
            return True
        f = node_file(d)
        return bool(f) and (os.path.realpath(f) + os.sep).startswith(tuple(real_sysdirs))

    defs = {d.get("name") for d in kids(ast) if d.get("kind") == "FunctionDecl" and has_body(d)}

    def vocab(call, array_id):
        """R17b (opt-in, preprocessed): the callee is a body-less declaration of a system-header intrinsic that only reads through a pointer-to-const."""
        cfg = R17_VOCAB[0]
        return cfg is not None and _vocab_ok(cfg, fn_decls, defs, call, array_id)
    system_intrinsic.vocab = vocab
    return system_intrinsic


def refs_of(node, vid, stack, out):
    if node.get("kind") == "DeclRefExpr" and node.get("referencedDecl", {}).get("id") == vid:
        out.append(list(stack))
    stack.append(node)
    for c in kids(node):
        refs_of(c, vid, stack, out)
    stack.pop()


def static_escape_check(d, fn_body, system_intrinsic):
    """Shared by R17 and R45: a function-local static const array must not have its address
    returned, passed to a call that is not a system intrinsic or a vector intrinsic, or stored
    to a non-local lvalue."""
    paths = []
    refs_of(fn_body, d.get("id"), [], paths)
    for path in paths:
        for anc in path:
            k = anc.get("kind")
            if k == "ReturnStmt":
                raise Reject("STATIC", f"address of static {d['name']} may be returned", d)
            if k == "CallExpr" and not is_intrinsic_call(anc):
                nm = callee_name(anc) or ""
                if nm.startswith("_mm"):
                    if not system_intrinsic(anc) and not system_intrinsic.vocab(anc, d.get("id")):
                        raise Reject("STATIC", f"static {d['name']} passed to {nm}, which is not a compiler builtin or a function declared in a system intrinsic header (it is defined or declared in the kernel file)", d)
                elif not nm.startswith(("v", "__builtin")):
                    raise Reject("STATIC", f"static {d['name']} passed to a non-intrinsic call", d)
            if k in ("BinaryOperator", "CompoundAssignOperator") and anc.get("opcode") in ("=", "+=", "-="):
                lhs = strip(kids(anc)[0])
                if not (lhs.get("kind") == "DeclRefExpr" and lhs.get("referencedDecl", {}).get("kind") == "VarDecl"):
                    raise Reject("STATIC", f"address of static {d['name']} stored to a non-local lvalue", d)
    return paths


def normalize(text, ast, main_file, sysdirs=()):
    low = Lowerer(text, main_file)
    system_intrinsic = make_system_intrinsic(ast, sysdirs)

    def do_stmt(n):
        body, cond = kids(n)[0], kids(n)[1]
        c = strip(cond)
        pv = _prefix_var(c)
        rhs = None
        if pv is None and c.get("kind") == "BinaryOperator" and c.get("opcode") in RELOPS:
            pv = _prefix_var(kids(c)[0])
            rhs = kids(c)[1]
        if pv is None:
            if _cond_side_effect(cond):
                raise Reject("NORMCOND", "do-while condition with a side effect outside the R15 pattern", n)
            return
        un, var = pv
        vid = var.get("referencedDecl", {}).get("id")
        if rhs is not None and (has_side_effect(rhs) or _cond_side_effect(rhs) or vid in decl_refs(rhs)):
            raise Reject("NORMCOND", "do-while condition: right operand has side effects or mentions the variable", n)
        if body.get("kind") != "CompoundStmt":
            raise Reject("NORMCOND", "do-while body is not a block", n)
        if _continue_binds(body):
            raise Reject("NORMCOND", "do-while body contains continue; moving the condition side effect would skip it", n)
        name = var["referencedDecl"]["name"]
        op = un["opcode"]
        cop = "-=" if op == "--" else "+="
        us, ue = low.span(un, "condition operand")
        low.edit(us, ue, name if rhs is not None else name + " != 0", "R15", un)
        _, be = low.span(body, "do-while body")
        close = be - 1
        assert low.text[close] == "}"
        ls = low.text.rfind("\n", 0, close) + 1
        if low.text[ls:close].strip() == "":
            ind = low.text[ls:close]
            low.edit(ls, ls, f"{ind}  {name} {cop} 1;  /* R15: moved from the do-while condition */\n", "R15", body, original="")
        else:
            low.edit(close, close, f" {name} {cop} 1; /* R15 */ ", "R15", body, original="")
        return True

    def r34(n, fn_body):
        """R34: `*(uint32_t*) &x`, x a block-scope `const float x = <literal>;` (sign allowed) whose address is
        taken only by such punning reads and whose literal is exactly a binary32 value, -> `(uint32_t)0x<bits>u`.
        Both sides are the same compile-time 32-bit value; sites that do not fit are left alone."""
        def pun(m):
            if m.get("kind") != "UnaryOperator" or m.get("opcode") != "*":
                return None
            c = strip(kids(m)[0])
            if c.get("kind") != "CStyleCastExpr" or c.get("type", {}).get("qualType") not in R34_TYPES:
                return None
            a = strip(kids(c)[0])
            if a.get("kind") != "UnaryOperator" or a.get("opcode") != "&":
                return None
            r = strip(kids(a)[0])
            if r.get("kind") != "DeclRefExpr" or r.get("referencedDecl", {}).get("kind") != "VarDecl":
                return None
            return r["referencedDecl"]["id"], c["type"]["qualType"][:-2]

        site = pun(n)
        if site is None:
            return
        vid, tname = site
        found, amps, puns = [], [0], [0]

        def scan(m):
            if m.get("kind") == "VarDecl" and m.get("id") == vid:
                found.append(m)
            if m.get("kind") == "UnaryOperator" and m.get("opcode") == "&":
                r = strip(kids(m)[0])
                if r.get("kind") == "DeclRefExpr" and r.get("referencedDecl", {}).get("id") == vid:
                    amps[0] += 1
            q = pun(m)
            if q is not None and q[0] == vid:
                puns[0] += 1
            for c in kids(m):
                scan(c)
        scan(fn_body)
        if len(found) != 1 or amps[0] != puns[0]:
            return
        vd = found[0]
        if vd.get("storageClass") or vd.get("tls") or vd.get("type", {}).get("qualType") != "const float" or not vd.get("init"):
            return
        e, neg = strip(kids(vd)[-1]), False
        while e.get("kind") == "UnaryOperator" and e.get("opcode") in ("-", "+"):
            neg ^= e["opcode"] == "-"
            e = strip(kids(e)[0])
        if e.get("kind") != "FloatingLiteral":
            return
        try:
            value = float_literal_value(low.src(e))
        except Reject:
            return
        bits = None if value is None else float32_bits_exact(neg, value)
        if bits is None:
            return
        def edge(loc, is_end):
            if low.plain(loc):
                o, t = loc["offset"], loc["tokLen"]
            elif low.argtoken(loc):
                o, t = loc["spellingLoc"]["offset"], loc["spellingLoc"]["tokLen"]
            else:
                return None
            return o + t if is_end else o
        s0, e0 = edge(n["range"]["begin"], False), edge(n["range"]["end"], True)
        if s0 is None or e0 is None:
            return
        low.edit(s0, e0, f"({tname})0x{bits:08x}u", "R34", n)

    def r39(n):
        """R39: `do { S } while (0);` -> `{ S }` (C11 6.8.5.2: the body runs exactly once). The loop's own
        break/continue would change meaning, so they are rejected; the `;` is part of the do statement and goes too."""
        r39_check(n)
        body = kids(n)[0]
        if body.get("kind") != "CompoundStmt":
            raise Reject("R39", "do-while(0) body is not a block", n)
        s0, _ = low.span(n, "do-while(0) statement")
        bs, be = low.span(body, "do-while body")
        ne = low.stmt_end(n)
        if not re.fullmatch(r"do\s*", low.text[s0:bs]) or \
                not re.fullmatch(r"\s*while\s*\(\s*\(*\s*0\s*\)*\s*\)\s*;", low.text[be:ne]):
            raise Reject("R39", "do-while(0) with comments or unusual spelling around the body", n)
        low.edit(s0, bs, "", "R39", n)
        low.edit(be, ne, "", "R39", n)

    def r36(cond, loop):
        """R36: a bare scalar loop condition `e` -> `e != 0` (`(e) != 0` unless e is a primary or postfix
        expression). Comparisons, `&&`, `||`, `!` and integer literals are left alone."""
        x = strip(cond)
        k = x.get("kind")
        if k is None or k == "IntegerLiteral":
            return
        if k == "BinaryOperator" and x.get("opcode") in R36_SKIP_BIN:
            return
        if k == "UnaryOperator" and x.get("opcode") == "!":
            return
        cs, ce = low.span(cond, "loop condition")
        t = low.text[cs:ce]
        y = cond
        while y.get("kind") == "ImplicitCastExpr":
            y = kids(y)[0]
        if y.get("kind") not in R36_PLAIN_KINDS:
            t = "(" + t + ")"
        low.edit(cs, ce, t + " != 0", "R36", cond)

    def r35(n):
        """R35: `for (I; C; a, b) { S }` -> `for (I; C; ) { { S } a; b; }`; rejected if S has a `continue`
        that binds to the loop, or if S is not a block."""
        ch = kids(n)
        inc, body = ch[3], ch[4]
        if inc.get("kind") != "BinaryOperator" or inc.get("opcode") != ",":
            return
        if body.get("kind") != "CompoundStmt":
            raise Reject("R35", "for loop with a comma increment whose body is not a block", n)
        if _loop_continue(body):
            raise Reject("R35", "for loop with a comma increment whose body contains continue", n)
        leaves = []

        def flat(e):
            if e.get("kind") == "BinaryOperator" and e.get("opcode") == ",":
                flat(kids(e)[0])
                flat(kids(e)[1])
            else:
                leaves.append(e)
        flat(inc)
        texts = []
        for lf in leaves:
            ls, le = low.span(lf, "increment expression")
            texts.append(low.text[ls:le])
        is_, ie = low.span(inc, "increment expression")
        bs, be = low.span(body, "loop body")
        ind = low.indent_at(low.span(n, "for statement")[0])
        low.edit(is_, ie, "", "R35", inc)
        low.edit(bs, bs, "{\n" + ind + "  ", "R35", body, original="")
        low.edit(be, be, "".join(f"\n{ind}  {t};" for t in texts) + f"\n{ind}}}", "R35", body, original="")

    def r16(stmt):
        """R16: `++v;`, `--v;`, `v++;`, `v--;` as a whole statement inside a do-while
        body -> `v += 1;` / `v -= 1;` (value unused, so all four forms are equal)."""
        x = stmt
        if x.get("kind") == "UnaryOperator" and x.get("opcode") in ("++", "--"):
            v = strip(kids(x)[0])
            if v.get("kind") == "DeclRefExpr" and v.get("referencedDecl", {}).get("kind") in ("VarDecl", "ParmVarDecl"):
                s0, _ = low.span(x, "increment statement")
                e0 = low.stmt_end(x)
                name = v["referencedDecl"]["name"]
                cop = "-=" if x["opcode"] == "--" else "+="
                low.edit(s0, e0, f"{name} {cop} 1;", "R16", x)

    def walk_do_body(n, inside):
        k = n.get("kind")
        if k in ("ForStmt", "WhileStmt"):
            inside = False
        if k == "DoStmt":
            inside = True
            body = kids(n)[0]
            walk_do_body(body, True)
            return
        if k == "CompoundStmt" and inside:
            for c in kids(n):
                if c.get("kind") == "UnaryOperator":
                    r16(c)
                else:
                    walk_do_body(c, inside)
            return
        for c in kids(n):
            walk_do_body(c, inside)

    def r17(decl_stmt, fn_body):
        """R17: function-local `static const` array with an initialiser -> automatic
        `const` array (alignment attribute dropped). Read-only, same values on every
        call; rejected if its address can escape the call."""
        for d in kids(decl_stmt):
            if d.get("kind") != "VarDecl" or d.get("storageClass") != "static":
                continue
            q = d.get("type", {}).get("qualType", "")
            if not (q.startswith("const ") and "[" in q and kids(d)):
                raise Reject("STATIC", f"function-local static {d.get('name')} is not a const array with initialiser", d)
            static_escape_check(d, fn_body, system_intrinsic)
            b0 = decl_stmt.get("range", {}).get("begin", {})
            start = b0.get("offset") if "offset" in b0 else b0.get("expansionLoc", {}).get("offset")
            line_end = low.text.index("\n", start)
            seg = low.text[start:line_end]
            m = re.match(r"(?:XNN_ALIGN\s*\(\s*\d+\s*\)\s*)?static\s+", seg)
            if not m:
                raise Reject("STATIC", "could not locate the static keyword", d)
            low.edit(start, start + m.end(), "", "R17", d, original=seg[:m.end()])

    def r18(init):
        """R18: drop the trailing comma of an initialiser list (syntax only)."""
        try:
            s0, e0 = low.span(init, "initialiser list")
        except Reject:
            return
        t = low.text
        if t[e0 - 1] != "}":
            return
        i = e0 - 2
        while i > s0 and t[i].isspace():
            i -= 1
        if t[i] == ",":
            low.edit(i, i + 1, "", "R18", init, original=",")

    def r27(n):
        """R27: delete an asm statement with an empty template and input operands only (no outputs,
        clobbers or goto labels), whose operand expressions have no side effect and no volatile
        access. Handles a plain statement and a whole invocation of a function-like macro whose body
        is exactly one such statement. Returns False if the rule does not apply."""
        b, e = n["range"]["begin"], n["range"]["end"]
        if low.plain(b) and low.plain(e):
            s, e0 = b["offset"], e["offset"] + e["tokLen"]
            end = low.stmt_end(n) if low.text[e0 - 1] != ";" else e0
            stmt = low.text[s:end].strip()
            if not stmt.endswith(";") or not empty_asm_shape(stmt[:-1].rstrip()):
                return False
            if not all(r27_pure_operand(c) for c in kids(n)):
                raise Reject("ASM", "R27: empty asm with an operand that may have a side effect or a volatile access", n)
            low.edit(s, end, "/* R27: empty asm removed */;", "R27", n)
            return True
        ob, oe = low.macro_body(b), low.macro_body(e)
        if ob is None or ob != oe or "spellingLoc" not in b or "spellingLoc" not in e:
            return False
        sb, se = b["spellingLoc"], e["spellingLoc"]
        if "offset" not in sb or "offset" not in se or sb.get("_file") != se.get("_file"):
            return False
        ftext = low.text if sb["_file"] == main_file else Path(sb["_file"]).read_bytes().decode("latin-1")
        o1, o2 = sb["offset"], se["offset"] + se["tokLen"]
        ls = ftext.rfind("\n", 0, o1) + 1
        while ls >= 2 and ftext[ls - 2:ls] == "\\\n":
            ls = ftext.rfind("\n", 0, ls - 1) + 1
        le = ftext.find("\n", o2)
        le = len(ftext) if le < 0 else le
        while le < len(ftext) and ftext[le - 1] == "\\":
            nxt = ftext.find("\n", le + 1)
            le = len(ftext) if nxt < 0 else nxt
        prefix = ftext[ls:o1].replace("\\\n", " ")
        suffix = ftext[o2:le].replace("\\\n", " ")
        core = ftext[o1:o2].replace("\\\n", " ")
        mdef = re.fullmatch(r"\s*#\s*define\s+(\w+)\(([^()]*)\)\s*", prefix)
        msemi = re.fullmatch(r"\s*(;?)\s*", suffix)
        if not mdef or not msemi or not empty_asm_shape(core):
            return False
        mi = re.match(r"([A-Za-z_]\w*)\s*\(", low.text[ob:])
        if not mi or mi.group(1) != mdef.group(1):
            return False
        if not all(r27_pure_operand(c) for c in kids(n)):
            raise Reject("ASM", "R27: empty asm with an operand that may have a side effect or a volatile access", n)
        _, close = low.paren_args(ob + mi.end() - 1)
        low.edit(ob, close + 1, f"/* R27: empty asm removed (macro {mi.group(1)}) */" + (";" if msemi.group(1) else ""),
                 "R27", n)
        return True

    def visit(n, fn_body=None):
        k = n.get("kind")
        if k == "DeclStmt" and fn_body is not None and any(d.get("storageClass") == "static" for d in kids(n)):
            r17(n, fn_body)
        if k == "InitListExpr":
            r18(n)
            return
        if k == "GCCAsmStmt":
            if r27(n):
                return
            s, _ = low.span(n, "asm statement")
            e = low.stmt_end(n) if low.text[low.span(n)[1] - 1] != ";" else low.span(n)[1]
            if not ASM_ALIGN.match(low.text[s:e].strip()):
                raise Reject("ASM", "inline asm other than an alignment-only directive", n)
            low.edit(s, e, "/* R14: alignment-only asm removed */;", "R14", n)
            return
        if k == "UnaryOperator" and n.get("opcode") == "*" and fn_body is not None:
            r34(n, fn_body)
        if k == "DoStmt":
            if _zero_literal(kids(n)[1]):
                rg = n.get("range", {})
                if low.plain(rg.get("begin", {})) and low.plain(rg.get("end", {})):
                    r39(n)
            elif not do_stmt(n):
                r36(kids(n)[1], n)
        elif k in ("WhileStmt", "ForStmt"):
            ch = kids(n)
            conds = ch[:1] if k == "WhileStmt" else [c for c in ch[:-1] if c is not ch[0]][:1]
            for c in conds:
                if c and _cond_side_effect(c) and k == "WhileStmt":
                    raise Reject("NORMCOND", "while condition with a side effect", n)
            if k == "WhileStmt":
                r36(ch[0], n)
            else:
                r36(ch[2], n)
                r35(n)
        for c in kids(n):
            visit(c, fn_body)

    fns = [f for f in kids(ast) if f.get("kind") == "FunctionDecl" and
           any(c.get("kind") == "CompoundStmt" for c in kids(f)) and
           f.get("loc", {}).get("_file", f.get("loc", {}).get("expansionLoc", {}).get("_file")) == main_file]
    for f in fns:
        low.fn = f["name"]
        for c in kids(f):
            if c.get("kind") == "CompoundStmt":
                visit(c, c)
                walk_do_body(c, False)
    out, log = low.apply(), low.log
    return r19(out, log)


CODE_SPLIT = re.compile(r'(/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\')', re.S)


def r19(text, log):
    """R19: GNU `__restrict` / `__restrict__` -> C99 `restrict` (same meaning) outside
    comments and literals. QCP 2.1.4 only accepts the C99 keyword."""
    parts = CODE_SPLIT.split(text)
    n = 0
    for i in range(0, len(parts), 2):
        parts[i], k = re.subn(r"\b__restrict(?:__)?\b", "restrict", parts[i])
        n += k
    if n:
        log = log + [{"function": None, "rule": "R19", "line": None,
                      "original": "__restrict / __restrict__", "rewritten": f"restrict ({n} occurrences)"}]
    return "".join(parts), log


# ----------------------------------------------------------------------------
# v1.5/v1.6 rules: R20 (preprocessed units), R23 (`*p++` split, all ISAs), R21 (ISAs with enable_r21: x86), R22 (comment only)

LEX = re.compile(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_]\w*|[0-9][A-Za-z0-9_.]*'
                 r'|>>=|<<=|\.\.\.|->|\+\+|--|<<|>>|<=|>=|==|!=|&&|\|\||\+=|-=|\*=|/=|%=|&=|\|=|\^=|[^\s]', re.S)


def c_tokens(text):
    """C token sequence with comments removed (used by the R22 comment-only self-check)."""
    return [m.group() for m in LEX.finditer(text) if not m.group().startswith(("/*", "//"))]


def node_file(n):
    loc = n.get("loc", {})
    return loc.get("_file", loc.get("expansionLoc", {}).get("_file"))


def _strip_attrs(q):
    """Remove balanced `__attribute__((...))` groups from a type spelling."""
    out, i = [], 0
    while i < len(q):
        j = q.find("__attribute__", i)
        if j < 0:
            out.append(q[i:])
            break
        out.append(q[i:j])
        k = q.find("(", j)
        depth = 0
        while k < len(q):
            depth += (q[k] == "(") - (q[k] == ")")
            k += 1
            if depth == 0:
                break
        i = k
    return "".join(out)


VEC_ATTR = re.compile(r"__vector_size__|neon_vector_type|neon_polyvector_type|ext_vector_type")


def is_vec(cfg, t):
    """True for a by-value vector type (pointers and arrays of vectors do not count).
    Vector = the ISA's `vector_type_regex` matches the spelling or the desugared spelling,
    or the desugared spelling carries a vector attribute."""
    if not t:
        return False
    rx = re.compile(cfg["vector_type_regex"])
    for q in (t.get("qualType", ""), t.get("desugaredQualType", "")):
        bare = re.sub(r"^(?:(?:const|volatile)\s+)+", "", _strip_attrs(q).strip()).strip()
        bare = re.sub(r"^(?:struct|union)\s+", "", bare)
        if not bare or any(c in bare for c in "*[("):
            continue
        if rx.match(bare) or (VEC_ATTR.search(q) and re.fullmatch(r"(?:\w+\s*)+", bare)):
            return True
    return False


def system_dirs(cfg):
    return [str(REPO / cfg["clang_resource_include"])] + [str(REPO / d) for d in cfg["libc_includes"]]


def top_decls(ast, main_file):
    return [d for d in kids(ast) if node_file(d) == main_file]


def has_body(d):
    return any(c.get("kind") == "CompoundStmt" for c in kids(d))


PINNING_ATTR = re.compile(r"^(?:Constructor|Destructor|Used|Retain|Weak|WeakRef|Alias|IFunc|AsmLabel)Attr$")


def fn_refs(n, out):
    """Names of all functions that the subtree refers to: DeclRefExpr (calls, address-of,
    function-pointer stores, initialisers) plus the two attribute forms that name a function
    without a DeclRefExpr: `alias("f")` and `cleanup(f)`."""
    k = n.get("kind")
    if k == "DeclRefExpr" and n.get("referencedDecl", {}).get("kind") == "FunctionDecl":
        out.add(n["referencedDecl"]["name"])
    elif k == "AliasAttr" and n.get("aliasee"):
        out.add(n["aliasee"])
    elif k == "CleanupAttr" and n.get("cleanup_function", {}).get("name"):
        out.add(n["cleanup_function"]["name"])
    for c in kids(n):
        fn_refs(c, out)
    return out


def _decl_label(d):
    return f"{d.get('kind', 'decl')} {d.get('name', '?')}" if d.get("name") else d.get("kind", "decl")


def r20(text, ast, main_file):
    """R20: delete unreferenced top-level `static inline` functions of the (preprocessed)
    unit. A candidate is deleted only if (a) no remaining top-level declaration other than
    itself refers to it -- by call, address-of, function-pointer store, initialiser,
    `alias`/`cleanup` attribute -- and (b) none of its declarations carries an attribute
    that lets a function run or survive without a reference (constructor, destructor, used,
    retain, weak, weakref, alias, ifunc, asm label). Repeat until nothing more is deleted.
    Everything else is kept, with the reason recorded. Prototypes of a deleted function go
    with it. Returns (text, log, retained)."""
    low = Lowerer(text, main_file)
    tops = [d for d in top_decls(ast, main_file) if d.get("kind") == "FunctionDecl" and not d.get("isImplicit")]
    by_name = {}
    for d in tops:
        by_name.setdefault(d["name"], []).append(d)
    cand = set()
    for name, ds in by_name.items():
        defs = [d for d in ds if has_body(d)]
        if defs and all(d.get("storageClass") == "static" for d in ds) and \
                any(d.get("inline") or any(c.get("kind") == "AlwaysInlineAttr" for c in kids(d)) for d in defs):
            cand.add(name)
    pinned = {}
    for n in cand:
        attrs = sorted({c["kind"][:-4].lower() for d in by_name[n] for c in kids(d) if PINNING_ATTR.match(c.get("kind", ""))})
        if attrs:
            pinned[n] = attrs
    # every other declaration of the unit counts as a referrer, wherever clang places it
    others = [d for d in kids(ast) if not d.get("isImplicit") and
              not (d.get("kind") == "FunctionDecl" and d.get("name") in cand and node_file(d) == main_file)]
    refs_of_fn = {n: fn_refs({"inner": [d for d in by_name[n] if has_body(d)]}, set()) for n in cand}
    base_refs = {}
    for d in others:
        for r in fn_refs(d, set()):
            base_refs.setdefault(r, set()).add(_decl_label(d))
    live, deleted = set(cand), []
    while True:
        referenced = set(base_refs)
        for n in live:
            referenced |= refs_of_fn[n] - {n}
        dead = sorted(n for n in live if n not in referenced and n not in pinned)
        if not dead:
            break
        live -= set(dead)
        deleted.extend(dead)
    reach = {n for n in live if n in base_refs or n in pinned}
    todo = list(reach)
    while todo:
        for m in refs_of_fn[todo.pop()] & live:
            if m not in reach:
                reach.add(m)
                todo.append(m)
    retained = []
    for n in sorted(live):
        why = []
        if n in pinned:
            why.append("attribute: " + ", ".join(pinned[n]))
        if n in base_refs:
            why.append("referenced by " + ", ".join(sorted(base_refs[n])))
        users = sorted(m for m in live if m != n and n in refs_of_fn[m])
        if users:
            why.append("referenced by static inline " + ", ".join(users))
        if n not in reach:
            why.append("not reachable from any reference outside the static inline set: reference cycle kept conservatively")
        retained.append({"function": n, "rule": "R20", "reason": "; ".join(why)})
    for name in deleted:
        for d in by_name[name]:
            s, e = low.span(d, "static inline function")
            if not has_body(d):
                m = re.match(r"\s*;", low.text[e:])
                if m:
                    e += m.end()
            low.fn = name
            low.edit(s, e, "", "R20", d)
    return low.apply(), low.log, retained


def r38(cfg, text, ast, main_file):
    """R38 (X-C, run after the by-value call forms are gone): delete the declared-only (body-less) functions of the
    intrinsic vocabulary (`pure_regex` or `heap_write_regex`) that still have a by-value vector parameter or result
    and that no other declaration of the unit refers to any more, together with the `/*@ ... */` contract comment
    between the declarator and the `;`. Their callers were redirected to the out-parameter operations, so the
    by-value prototype (and its by-value contract) is dead text. A prototype that is still referenced is kept, and
    `xc_postcheck` then rejects the unit."""
    low = Lowerer(text, main_file)
    voc = [re.compile(cfg["pure_regex"]), re.compile(cfg["heap_write_regex"])]
    tops = [d for d in top_decls(ast, main_file) if d.get("kind") == "FunctionDecl" and not d.get("isImplicit")]
    by_name = {}
    for d in tops:
        by_name.setdefault(d["name"], []).append(d)

    def byvalue(d):
        m = re.match(r"(.*?)\s*\(", d.get("type", {}).get("qualType", ""))
        return bool((m and is_vec(cfg, {"qualType": m.group(1).strip()})) or
                    any(c.get("kind") == "ParmVarDecl" and is_vec(cfg, c.get("type")) for c in kids(d)))
    cand = {n for n, ds in by_name.items()
            if not any(has_body(d) for d in ds) and any(rx.match(n) for rx in voc) and any(byvalue(d) for d in ds)
            and not any(PINNING_ATTR.match(c.get("kind", "")) for d in ds for c in kids(d))}
    referenced = set()
    for d in kids(ast):
        if d.get("isImplicit") or (d.get("kind") == "FunctionDecl" and d.get("name") in cand and not has_body(d)):
            continue
        referenced |= fn_refs(d, set())
    for name in sorted(cand - referenced):
        for d in by_name[name]:
            s, e = low.span(d, "function declaration")
            m = re.match(r"(?:\s|/\*(?:(?!\*/).)*\*/)*;", low.text[e:], re.S)
            if not m:
                raise Reject("INTERNAL", f"R38: no ';' after the declaration of {name}", d)
            low.fn = name
            low.edit(s, e + m.end(), "", "R38", d)
    return low.apply(), low.log


def r33_plan(cfg, ast, main_file, entry):
    """R33 (x86, --preprocessed): the in-unit intrinsic wrapper definitions that X-C deletes after it has
    redirected their callers. A function qualifies if it has a body in the unit, its name is in the configured
    intrinsic vocabulary (`pure_regex` or `heap_write_regex`), it carries `always_inline`, it has internal
    linkage (static or inline), no pinning attribute, and it is not the entry. A qualifying function that is
    referenced other than as the callee of a call (address taken, stored in a pointer, named by an
    alias/cleanup attribute, used in an initialiser) by any other declaration makes the unit rejected.
    Returns {name: [declarations in the main file]}."""
    if not cfg.get("enable_r33"):
        return {}
    voc = [re.compile(cfg["pure_regex"]), re.compile(cfg["heap_write_regex"])]
    by_name = {}
    for d in top_decls(ast, main_file):
        if d.get("kind") == "FunctionDecl" and not d.get("isImplicit"):
            by_name.setdefault(d["name"], []).append(d)
    plan = {}
    for name, ds in by_name.items():
        defs = [d for d in ds if has_body(d)]
        if not defs or name == entry or not any(rx.match(name) for rx in voc):
            continue
        if not all(any(c.get("kind") == "AlwaysInlineAttr" for c in kids(d)) for d in defs):
            continue
        if not all(d.get("storageClass") == "static" or d.get("inline") for d in defs):
            continue
        if any(PINNING_ATTR.match(c.get("kind", "")) for d in ds for c in kids(d)):
            continue
        m = re.match(r"(.*?)\s*\(", defs[0].get("type", {}).get("qualType", ""))
        if not ((m and is_vec(cfg, {"qualType": m.group(1).strip()})) or
                any(c.get("kind") == "ParmVarDecl" and is_vec(cfg, c.get("type")) for c in kids(defs[0]))):
            continue
        plan[name] = ds
    referrers = {}
    for d in top_decls(ast, main_file):
        refs = _non_call_refs(d, set()) if d.get("kind") == "FunctionDecl" else fn_refs(d, set())
        for r in refs:
            if r in plan and not (d.get("kind") == "FunctionDecl" and d.get("name") == r):
                referrers.setdefault(r, set()).add(_decl_label(d))
    for name in sorted(referrers):
        raise Reject("R33", f"the in-unit intrinsic wrapper {name} is referenced other than as the callee of a call, by "
                            + ", ".join(sorted(referrers[name])) + ": it cannot be dropped", plan[name][0])
    return plan


def _walk_calls(n, found):
    if n.get("kind") == "CallExpr":
        found.append(n)
    for c in kids(n):
        if c.get("kind") != "CompoundStmt":
            _walk_calls(c, found)
    return found


def _var_ref(n):
    n = strip(n)
    if n.get("kind") == "DeclRefExpr" and n.get("referencedDecl", {}).get("kind") in ("VarDecl", "ParmVarDecl"):
        return n
    return None


def _has_call_or_assign(n):
    return n.get("kind") == "CallExpr" or _cond_side_effect(n) or any(_has_call_or_assign(c) for c in kids(n))


R23_SAFE_BINOPS = frozenset(["+", "-", "*", "/", "%", "<<", ">>", "<", ">", "<=", ">=", "==", "!=", "&", "|", "^"])
R23_SAFE_UNOPS = frozenset(["-", "+", "~", "!", "*"])
R23_SAFE_KINDS = frozenset(["ImplicitCastExpr", "ParenExpr", "CStyleCastExpr", "ArraySubscriptExpr", "MemberExpr"])


R57_KINDS = frozenset(["DeclRefExpr", "IntegerLiteral", "CharacterLiteral", "ImplicitCastExpr", "ParenExpr", "CStyleCastExpr",
                       "MemberExpr", "ArraySubscriptExpr"])


def _subtree_ids(n, out=None):
    out = set() if out is None else out
    out.add(id(n))
    for c in kids(n):
        _subtree_ids(c, out)
    return out


def r57_store_target(lhs):
    """R57: `lhs` (the left operand of a top-level `=`) is a dereference `*E` through parentheses/casts, and `E` is an
    effect-free expression: variables, literals, casts, member and subscript reads, arithmetic and `&`/`*`/unary
    operators; no call, no assignment, no increment, no `?:`/`&&`/`||`/comma, nothing of volatile type."""
    n = strip(lhs)
    if n.get("kind") != "UnaryOperator" or n.get("opcode") != "*" or "volatile" in str(n.get("type", {})):
        return False

    def ok(x):
        k = x.get("kind")
        if "volatile" in str(x.get("type", {})):
            return False
        if k == "DeclRefExpr":
            if x.get("referencedDecl", {}).get("kind") not in ("VarDecl", "ParmVarDecl", "EnumConstantDecl"):
                return False
        elif k == "UnaryOperator":
            if x.get("opcode") not in R23_SAFE_UNOPS and x.get("opcode") != "&":
                return False
        elif k == "BinaryOperator":
            if x.get("opcode") not in R23_SAFE_BINOPS:
                return False
        elif k not in R57_KINDS:
            return False
        return all(ok(c) for c in kids(x))
    return all(ok(c) for c in kids(n))


def _incdec_deref(n):
    """`*p++`, `*p--`, `*++p`, `*--p` (through parentheses and casts): returns (deref, incdec, DeclRefExpr)."""
    if n.get("kind") == "UnaryOperator" and n.get("opcode") == "*":
        u = strip(kids(n)[0])
        if u.get("kind") == "UnaryOperator" and u.get("opcode") in ("++", "--"):
            v = strip(kids(u)[0])
            if v.get("kind") == "DeclRefExpr":
                return n, u, v
            return n, u, None
    return None


R45_FLOAT_ELT = re.compile(r"^const (?:float|double)\s*\[\d+\]$")
R45_LITERAL_KINDS = {"FloatingLiteral", "IntegerLiteral", "ImplicitCastExpr", "ParenExpr", "InitListExpr", "ConstantExpr"}


def r45_literal(n):
    k = n.get("kind")
    if k == "UnaryOperator":
        return n.get("opcode") in ("-", "+") and all(r45_literal(c) for c in kids(n))
    return k in R45_LITERAL_KINDS and all(r45_literal(c) for c in kids(n))


def r45(text, ast, main_file, sysdirs=()):
    """R45: a function-local `static const float/double NAME[N] = {literals};` (never written, its
    address not passed to anything but system intrinsics, initialiser made of literals only) becomes
    the file-scope `static const float qcp_<function>_NAME[N] = {...};` placed just before the
    function; the declaration text is moved byte for byte except that the declarator is renamed, a
    leading `XNN_ALIGN(n)` is dropped (alignment is not C semantics; QCP 2.1.4 cannot parse the macro
    or an `__attribute__`, same as R17) and the trailing comma of the initialiser list is dropped
    (as R18); every reference is renamed. Same lifetime (the whole program), same contents, same
    read-only use; only the visibility differs.
    QCP cannot parse function-local float arrays, whereas file-scope ones are accepted. A static
    array that is not float/double is left to R17. A float/double one that fails a condition is
    rejected (rule R45)."""
    low = Lowerer(text, main_file)
    system_intrinsic = make_system_intrinsic(ast, sysdirs)
    for f in top_decls(ast, main_file):
        if f.get("kind") != "FunctionDecl" or not has_body(f):
            continue
        low.fn = f["name"]
        body = [c for c in kids(f) if c.get("kind") == "CompoundStmt"][0]

        def visit(n):
            if n.get("kind") == "DeclStmt" and any(d.get("storageClass") == "static" for d in kids(n)):
                for d in kids(n):
                    if d.get("kind") == "VarDecl" and d.get("storageClass") == "static" and \
                            R45_FLOAT_ELT.match(d.get("type", {}).get("qualType", "")):
                        move(n, d, f, body)
            for c in kids(n):
                visit(c)

        def move(ds, d, f, body):
            name = d["name"]
            if len([x for x in kids(ds) if x.get("kind") == "VarDecl"]) != 1 or len(kids(ds)) != 1:
                raise Reject("R45", f"static {name}: the declaration has several declarators", d)
            inits = [c for c in kids(d) if not c.get("kind", "").endswith("Attr")]
            if not inits or not all(r45_literal(c) for c in inits):
                raise Reject("R45", f"static {name}: the initialiser is missing or is not made of literals only", d)
            static_escape_check(d, body, system_intrinsic)
            rg = ds.get("range", {})
            b0, e0 = rg.get("begin", {}), rg.get("end", {})
            start = b0.get("offset") if "offset" in b0 else b0.get("expansionLoc", {}).get("offset")
            if not low.plain(e0) or start is None or not low.plain(f.get("range", {}).get("begin", {})):
                raise Reject("R45", f"static {name}: declaration or function not written in the main file's own text", d)
            end = e0["offset"] + e0["tokLen"]
            if low.text[end - 1] != ";":
                raise Reject("R45", f"static {name}: declaration does not end with ';'", d)
            loc = d.get("loc", {})
            if not low.plain(loc) or low.text[loc["offset"]:loc["offset"] + len(name)] != name:
                raise Reject("R45", f"static {name}: declarator name not located", d)
            new = f"qcp_{f['name']}_{name}"
            if new in low.idents:
                raise Reject("R45", f"static {name}: the identifier {new} is already used", d)
            low.idents.add(new)
            pre = low.text[start:loc["offset"]]
            m = re.match(r"(?:XNN_ALIGN\s*\(\s*\d+\s*\)\s*)?", pre)
            pre = pre[m.end():]
            if not re.fullmatch(r"(?:(?:static|const|float|double)\s+)+", pre):
                raise Reject("R45", f"static {name}: unexpected text before the declarator (an attribute other than XNN_ALIGN(n)?)", d)
            post = low.text[loc["offset"] + len(name):end]
            j = post.rindex("}")
            k = j - 1
            while post[k].isspace():
                k -= 1
            if post[k] == ",":
                post = post[:k] + post[k + 1:]
            if re.search(r"__attribute__|_Alignas|\balignas\b|__declspec", pre + post):
                raise Reject("R45", f"static {name}: the declaration carries an attribute or alignment specifier that is not a leading XNN_ALIGN(n)", d)
            decl = pre + new + post
            fstart = f["range"]["begin"]["offset"]
            low.edit(fstart, fstart, decl + "\n\n", "R45", d, original="")
            ls = low.text.rfind("\n", 0, start) + 1
            ds_start = ls if low.text[ls:start].strip() == "" else start
            low.edit(ds_start, end, "", "R45", d, original=low.text[start:end])
            for r in refs_nodes(body, d["id"]):
                rb = r.get("range", {}).get("begin", {})
                if not low.plain(rb) or low.text[rb["offset"]:rb["offset"] + len(name)] != name:
                    raise Reject("R45", f"static {name}: a reference is not written in the main file's own text", r)
                low.edit(rb["offset"], rb["offset"] + len(name), new, "R45", r)
        visit(body)
    return low.apply(), low.log


def refs_nodes(node, vid):
    out = []
    if node.get("kind") == "DeclRefExpr" and node.get("referencedDecl", {}).get("id") == vid:
        out.append(node)
    for c in kids(node):
        out.extend(refs_nodes(c, vid))
    return out


R44_TUPLE = re.compile(r"^((?:u?int(?:8|16|32|64)|float(?:16|32|64)|bfloat16|poly(?:8|16|64))x\d+)x([234])_t$")
R44_CALLEE = re.compile(r"^vq?t(?:bl|bx)[1-4]?q?_\w+$")


def r52(cfg, text, ast, main_file):
    """NEON tuple projections; keep the tuple and use the shared get/set providers.
    Only direct block statements are lifted. Source locations, declaration identities and
    all references are checked before any edit is committed. No contracts are generated.
    """
    if cfg.get("_isa") != "neon" or not cfg.get("enable_xc"):
        return text, [], []
    low = Lowerer(text, main_file)
    providers = set()
    proto_at = None
    get = "qcpo_tuple_get_uint32x2x2_t"
    put = "qcpo_tuple_set_uint32x2x2_t"

    def walk(n, anc=()):
        yield n, anc
        for c in kids(n):
            yield from walk(c, anc + (n,))

    def span(n):
        ends = []
        for key in ("begin", "end"):
            loc = n.get("range", {}).get(key, {})
            if low.plain(loc):
                p = loc
            elif low.argtoken(loc):
                p = loc["spellingLoc"]
                exp = loc.get("expansionLoc", {})
                if not re.match(r"(?:vld1_lane_u32|vst1_u32|vst1_lane_u32)\s*\(", text[exp.get("offset", -1):]):
                    raise Reject("R52", "projection in an unsupported macro", n)
            else:
                raise Reject("R52", "projection is not in source text or a supported intrinsic argument", n)
            ends.append(p["offset"] + (p["tokLen"] if key == "end" else 0))
        return tuple(ends)

    def statement(n, anc):
        for i in range(len(anc) - 1, -1, -1):
            a = anc[i]
            if a.get("kind") == "CompoundStmt" and low.plain(a.get("range", {}).get("begin")):
                child = (anc + (n,))[i + 1]
                if child.get("kind") in ("DeclStmt", "BinaryOperator", "CallExpr", "StmtExpr") or (child.get("kind") == "UnaryOperator" and child.get("opcode") == "__extension__"):
                    return child
                raise Reject("R52", "projection requires a direct block statement, got " + child.get("kind", "?"), n)
        raise Reject("R52", "tuple access is not in a plain block", n)

    for f in top_decls(ast, main_file):
        if f.get("kind") != "FunctionDecl" or not has_body(f):
            continue
        low.fn = f["name"]
        nodes = list(walk(f))
        cands = {n["id"]: n for n, a in nodes if n.get("kind") == "VarDecl" and low.plain(n.get("loc")) and
                 _strip_cv(n.get("type", {}).get("qualType", "")) == "uint32x2x2_t"}
        # A file with no projections is unaffected (including a second pass over our output).
        projections = []
        used = set()
        for n, anc in nodes:
            if n.get("kind") != "ArraySubscriptExpr":
                continue
            base, idx = map(strip, kids(n))
            obj = strip(kids(base)[0]) if base.get("kind") == "MemberExpr" and kids(base) else {}
            vid = obj.get("referencedDecl", {}).get("id")
            if base.get("name") != "val" or base.get("isArrow") or vid not in cands:
                continue
            if idx.get("kind") != "IntegerLiteral" or int(idx["value"]) not in (0, 1):
                raise Reject("R52", "tuple component must be the constant 0 or 1", n)
            if _strip_cv(base.get("type", {}).get("qualType", "")) != "uint32x2_t[2]":
                raise Reject("R52", "tuple val array does not have the ACLE component type", n)
            s, e = span(n)
            name = cands[vid]["name"]
            if not re.fullmatch(re.escape(name) + r"\s*\.\s*val\s*\[\s*(?:0[xX][01]|[01])[uUlL]*\s*\]", text[s:e]):
                raise Reject("R52", "tuple projection spelling is not a literal val[k] access", n)
            st = statement(n, anc)
            # Ignore macro-internal sequencing; the only permitted macro is a verified
            # source argument of vld1_lane_u32, whose vector operand is evaluated once.
            for a in anc[anc.index(st) + 1:]:
                b = a.get("range", {}).get("begin", {})
                if not low.plain(b):
                    continue
                if a.get("kind") in ("ConditionalOperator", "UnaryExprOrTypeTraitExpr", "GenericSelectionExpr") or \
                        (a.get("kind") == "BinaryOperator" and a.get("opcode") in ("&&", "||", ",")) or \
                        (a.get("kind") == "UnaryOperator" and a.get("opcode") == "&"):
                    raise Reject("R52", "projection is under conditional evaluation, sizeof or address-taking", n)
            projections.append((n, obj, vid, int(idx["value"]), s, e, st))
            used.add(vid)
        if not projections:
            continue
        for decl in top_decls(ast, main_file):
            if decl.get("kind") == "FunctionDecl" and has_body(decl) and decl.get("name") in ("vzip_u32", "vld2_lane_u32", "vld1_lane_u32"):
                raise Reject("R52", "supported intrinsic has a user body in the input", decl)
        if re.search(r"^\s*#\s*define\s+(?:vzip_u32|vld2_lane_u32|vld1_lane_u32|vst1_u32)\b", text, re.M):
            raise Reject("R52", "supported intrinsic is redefined by the input", f)
        if proto_at is None:
            proto_at = low.span(f)[0]
        for nm in (get, put):
            if nm in low.idents:
                raise Reject("R52", "reserved tuple provider name is already used: " + nm, f)
        handled = {id(p[1]) for p in projections}
        for vid in used:
            d = cands[vid]
            a = next(a for n, a in nodes if n is d)
            if not a or a[-1].get("kind") != "DeclStmt" or len(kids(a[-1])) != 1 or \
                    len(a) < 2 or a[-2].get("kind") != "CompoundStmt" or \
                    d.get("storageClass") in ("static", "extern") or d.get("tls") or \
                    "volatile" in d.get("type", {}).get("qualType", ""):
                raise Reject("R52", "tuple must be a single automatic nonvolatile block local", d)
            init = [c for c in kids(d) if not c.get("kind", "").endswith("Attr")]
            if init and not re.match(r"\s*(?:const\s+)?uint32x2x2_t\s+" + re.escape(d["name"]) + r"\s*=\s*vzip_u32\s*\(", low.src(a[-1])):
                raise Reject("R52", "tuple initializer must be the supported vzip_u32 intrinsic", d)
            for n, anc in nodes:
                if n.get("kind") != "DeclRefExpr" or n.get("referencedDecl", {}).get("id") != vid or id(n) in handled:
                    continue
                st = statement(n, anc)
                # The sole whole-value update admitted by the expanded c17 requirement.
                if st.get("kind") == "BinaryOperator" and st.get("opcode") == "=" and \
                        strip(kids(st)[0]).get("referencedDecl", {}).get("id") == vid:
                    ss = st["range"]["begin"]["offset"]
                    se = VecCalls.find_semi(low, ss, st)
                    if re.fullmatch(re.escape(d["name"]) + r"\s*=\s*vld2_lane_u32\s*\([^;]*\)", text[ss:se], re.S):
                        lp = text.index("(", ss, se)
                        args, close = low.paren_args(lp)
                        if len(args) == 3 and text[args[1][0]:args[1][1]].strip() == d["name"]:
                            continue
                raise Reject("R52", "tuple escapes, is used whole, or is assigned outside vld2_lane_u32", n)
        groups = {}
        for p in projections:
            groups.setdefault(id(p[-1]), []).append(p)
        for ps in groups.values():
            st = ps[0][-1]
            loc = st["range"]["begin"]
            ss = loc["offset"] if low.plain(loc) else low.macro_body(loc)
            if ss is None:
                raise Reject("R52", "cannot locate tuple statement", st)
            se = VecCalls.find_semi(low, ss, st) + 1
            raw = text[ss:se]
            lhs = strip(kids(st)[0]) if st.get("kind") == "BinaryOperator" and st.get("opcode") == "=" else None
            writes = [p for p in ps if p[0] is lhs]
            if len(writes) > 1:
                raise Reject("R52", "several tuple writes in one statement", st)
            # No nested writes, compound assignments or pointer access to subobjects.
            for p in ps:
                for n, anc in nodes:
                    if n is p[0] and anc:
                        parent = anc[-1]
                        if parent.get("kind") in ("BinaryOperator", "CompoundAssignOperator") and kids(parent)[0] is n and \
                                not (parent is st and writes):
                            raise Reject("R52", "tuple write is not a plain complete assignment", n)
                        if parent.get("kind") == "UnaryOperator":
                            raise Reject("R52", "tuple component address or unary update is unsupported", n)
            before, replaces = [], {}
            # Deduplicate repeated AST appearances of one macro argument by source span.
            for p in sorted(ps, key=lambda x: x[4]):
                n, obj, vid, k, s, e, _ = p
                if p in writes or (s, e) in replaces:
                    continue
                tmp = low.fresh()
                before += [f"uint32x2_t {tmp};", f"{get}(&{tmp}, &{cands[vid]['name']}, {k});"]
                providers.add("get")
                replaces[s, e] = tmp
            if writes:
                p = writes[0]
                # Evaluate the RHS completely before modifying the tuple; same-component
                # read/modify/write consequently has distinct get, compute and set steps.
                rhs = kids(st)[1]
                eq = text.find("=", p[5], se)
                rb, re_ = eq + 1, se - 1
                newrhs = text[rb:re_]
                for (s, e), tmp in sorted(replaces.items(), reverse=True):
                    newrhs = newrhs[:s-rb] + tmp + newrhs[e-rb:]
                tmp = low.fresh()
                before += [f"uint32x2_t {tmp} = {newrhs.strip()};",
                           f"{put}(&{cands[p[2]]['name']}, &{tmp}, {p[3]})" +
                           (" /*@ where(partial) */;" if not cands[p[2]].get("init") else ";")]
                providers.add("set")
                new = "{ " + " ".join(before) + " }"
            else:
                for (s, e), tmp in sorted(replaces.items(), reverse=True):
                    raw = raw[:s-ss] + tmp + raw[e-ss:]
                new = " ".join(before) + " " + raw
            low.edit(ss, se, new, "R52", st)
    if not low.log:
        return text, [], []
    declarations = []
    if "get" in providers:
        declarations.append(f"void {get}(uint32x2_t *dst, const uint32x2x2_t *src, int component);")
    if "set" in providers:
        declarations.append(f"void {put}(uint32x2x2_t *dst, const uint32x2_t *src, int component);")
    low.edit(proto_at, proto_at, "\n".join(declarations) + "\n", "R52", ast, original="")
    return low.apply(), low.log, sorted(providers)


def r44(text, ast, main_file):
    """R44: an uninitialised NEON tuple local `T x N_t v;` (N 2..4) that is only written through
    `v.val[k] = ...` / read through `v.val[k]` (constant k < N) and passed whole to the table-lookup
    intrinsics vqtbl*/vqtbx*/vtbl*/vtbx* becomes N component locals `T_t v_0; ... v_{N-1};`;
    `v.val[k]` becomes `v_k`, and the tuple argument `v` of the lookup call becomes the N component
    arguments `v_0, ..., v_{N-1}`. The declaration of the intrinsic (a prototype in the main file's own
    text, no body) is changed in step: its tuple parameter becomes N component parameters. A struct
    `{ T val[N]; }` holding the vectors is exactly N independent vector variables whose use is
    restricted to these forms (C11 6.5.2.3, 6.5.2.1; no padding or whole-struct copy is observable),
    and an uninitialised component stays uninitialised. Every use of the local outside these forms,
    and any reference to the lookup intrinsic that does not pass such a local, is rejected (rule R44).
    The rule applies to a tuple local only if it is passed whole to a lookup intrinsic that is declared
    (a prototype without body) in the main file, i.e. in a preprocessed shim unit; any other uninitialised tuple
    local, and every file without such a prototype (a source that includes arm_neon.h), is left untouched.
    Initialised tuple locals (`= vld2q_u8(...)`) and tuple parameters are not touched by this rule."""
    low = Lowerer(text, main_file)
    protos, calls_ok, sites = {}, {}, {}
    orig_idents = set(low.idents)
    fns = [f for f in top_decls(ast, main_file) if f.get("kind") == "FunctionDecl"]
    for f in fns:
        if not has_body(f) and R44_CALLEE.match(f.get("name", "")):
            protos.setdefault(f["name"], []).append(f)

    def tuple_of(q):
        m = R44_TUPLE.match(q or "")
        return (m.group(1) + "_t", int(m.group(2))) if m else None

    def span(n):
        rg = n.get("range", {})
        b, e = rg.get("begin", {}), rg.get("end", {})
        if not (low.plain(b) and low.plain(e)):
            return None
        return b["offset"], e["offset"] + e["tokLen"]

    for f in fns:
        if not has_body(f):
            continue
        low.fn = f["name"]
        body = [c for c in kids(f) if c.get("kind") == "CompoundStmt"][0]
        cands = {}

        def find(n):
            if n.get("kind") == "DeclStmt":
                for d in kids(n):
                    if d.get("kind") == "VarDecl" and tuple_of(d.get("type", {}).get("qualType")) and \
                            not [c for c in kids(d) if not c.get("kind", "").endswith("Attr")]:
                        cands[d["id"]] = (n, d)
            for c in kids(n):
                find(c)
        find(body)
        handled = set()

        def passed_to_lookup(n, vid):
            if n.get("kind") == "CallExpr" and kids(n):
                cn = callee_name(n)
                if cn and R44_CALLEE.match(cn) and cn in protos and \
                        any(strip(a).get("kind") == "DeclRefExpr" and strip(a)["referencedDecl"].get("id") == vid for a in kids(n)[1:]):
                    return True
            return any(passed_to_lookup(c, vid) for c in kids(n))
        for vid, (ds, d) in cands.items():
            if not passed_to_lookup(body, vid):
                continue
            name = d["name"]
            qt = d["type"]["qualType"]
            comp, cnt = tuple_of(qt)
            if d.get("storageClass") in ("static", "extern") or len(kids(ds)) != 1:
                raise Reject("R44", f"tuple local {name}: static/extern or several declarators", d)
            names = [f"{name}_{k}" for k in range(cnt)]
            clash = [x for x in names if x in orig_idents]
            if clash:
                raise Reject("R44", f"tuple local {name}: the identifier {clash[0]} is already used", d)
            sp = span(ds)
            if sp is None or not re.fullmatch(re.escape(qt) + r"\s+" + re.escape(name) + r"\s*;", low.text[sp[0]:sp[1]]):
                raise Reject("R44", f"tuple local {name}: the declaration is not exactly `{qt} {name};` in the main file's own text", d)
            low.edit(sp[0], sp[1], " ".join(f"{comp} {x};" for x in names), "R44", d, original=low.text[sp[0]:sp[1]])

            def visit(n):
                k = n.get("kind")
                if k == "ArraySubscriptExpr" and len(kids(n)) == 2:
                    base, idx = strip(kids(n)[0]), strip(kids(n)[1])
                    inner = strip(kids(base)[0]) if base.get("kind") == "MemberExpr" and kids(base) else None
                    if base.get("kind") == "MemberExpr" and base.get("name") == "val" and not base.get("isArrow") and \
                            inner is not None and inner.get("kind") == "DeclRefExpr" and inner["referencedDecl"].get("id") == vid:
                        if idx.get("kind") != "IntegerLiteral" or not (0 <= int(idx["value"]) < cnt):
                            raise Reject("R44", f"{name}.val[...]: the index is not a constant below {cnt}", n)
                        if base.get("type", {}).get("qualType") != f"{comp}[{cnt}]":
                            raise Reject("R44", f"{name}.val has type {base.get('type', {}).get('qualType')}, expected {comp}[{cnt}]", n)
                        s2 = span(n)
                        if s2 is None or not re.fullmatch(re.escape(name) + r"\s*\.\s*val\s*\[\s*\d+\s*\]", low.text[s2[0]:s2[1]]):
                            raise Reject("R44", f"{name}.val[k] is not written in the main file's own text in the plain form", n)
                        handled.add(id(inner))
                        low.edit(s2[0], s2[1], f"{name}_{int(idx['value'])}", "R44", n)
                        return
                if k == "CallExpr" and kids(n):
                    cn = callee_name(n)
                    for i, a in enumerate(kids(n)[1:]):
                        a = strip(a)
                        if a.get("kind") == "DeclRefExpr" and a["referencedDecl"].get("id") == vid:
                            if not cn or not R44_CALLEE.match(cn) or cn not in protos:
                                raise Reject("R44", f"tuple local {name} is passed to {cn}: not a table-lookup intrinsic declared in the main file", n)
                            sp2 = span(a)
                            if sp2 is None or low.text[sp2[0]:sp2[1]] != name:
                                raise Reject("R44", f"tuple argument {name} is not written in the main file's own text", n)
                            handled.add(id(a))
                            calls_ok[cn] = calls_ok.get(cn, 0) + 1
                            sites.setdefault(cn, set()).add(i)
                            low.edit(sp2[0], sp2[1], ", ".join(names), "R44", a)
                for c in kids(n):
                    visit(c)
            visit(body)
            for r in refs_nodes(body, vid):
                if id(r) not in handled:
                    raise Reject("R44", f"tuple local {name} is used other than as `{name}.val[k]` or as a whole argument of a table-lookup intrinsic", r)
    if not low.log:
        return text, []
    all_refs = {}

    def count_refs(n):
        if n.get("kind") == "DeclRefExpr" and n.get("referencedDecl", {}).get("kind") == "FunctionDecl":
            nm = n["referencedDecl"].get("name")
            if nm in calls_ok:
                all_refs[nm] = all_refs.get(nm, 0) + 1
        for c in kids(n):
            count_refs(c)
    for f in fns:
        if has_body(f):
            count_refs(f)
    for cn, ok in calls_ok.items():
        if any(has_body(f) and f.get("name") == cn for f in fns):
            raise Reject("R44", f"{cn} has a body in the file: its parameters cannot be rewritten by this rule", protos[cn][0])
        if all_refs.get(cn, 0) != ok:
            raise Reject("R44", f"{cn} is referenced {all_refs.get(cn, 0)} times in the file but only {ok} references pass a tuple local; "
                         "every use must be converted together with its prototype", protos[cn][0])
        poss = sites[cn]
        for pf in protos[cn]:
            params = [c for c in kids(pf) if c.get("kind") == "ParmVarDecl"]
            if len(params) <= max(poss):
                raise Reject("R44", f"prototype of {cn}: tuple parameter position not found", pf)
            tuple_params = {i for i, pd in enumerate(params) if tuple_of(pd.get("type", {}).get("qualType"))}
            if tuple_params != poss:
                raise Reject("R44", f"prototype of {cn}: its tuple parameters {sorted(tuple_params)} differ from the converted argument positions {sorted(poss)}", pf)
            for i in sorted(poss):
                pd = params[i]
                tc = tuple_of(pd["type"]["qualType"])
                sp = span(pd)
                if sp is None:
                    raise Reject("R44", f"prototype of {cn}: parameter {i} is not written in the main file's own text", pf)
                ptxt = low.text[sp[0]:sp[1]]
                m = re.fullmatch(re.escape(pd["type"]["qualType"]) + r"(?:\s+(\w+))?", ptxt.strip())
                if not m:
                    raise Reject("R44", f"prototype of {cn}: parameter text `{ptxt}` is not `{pd['type']['qualType']} [name]`", pf)
                pname = m.group(1)
                new = ", ".join(f"{tc[0]} {pname}_{k}" if pname else tc[0] for k in range(tc[1]))
                low.edit(sp[0], sp[1], new, "R44", pd, original=ptxt)
    return low.apply(), low.log


R48_PURE_UNOPS = frozenset(["-", "+", "~", "!", "*"])
R48_PURE_BINOPS = frozenset(["+", "-", "*", "/", "%", "<<", ">>", "<", ">", "<=", ">=", "==", "!=", "&", "|", "^", "&&", "||"])
R48_PURE_KINDS = frozenset(["ImplicitCastExpr", "ParenExpr", "CStyleCastExpr", "ArraySubscriptExpr", "MemberExpr", "ConstantExpr"])
R48_LITERALS = frozenset(["IntegerLiteral", "CharacterLiteral", "FloatingLiteral"])


def r48(text, ast, main_file):
    """R48: `T *r = cond ? *cur++ : fb;` (a single pointer local in a compound statement, `cur` an ordinary
    non-volatile local whose address is never taken, `cond` and `fb` side-effect-free and not mentioning `cur`
    or `r`)  ->  `T *r;` followed by `if (cond) { r = *cur; cur += 1; } else { r = fb; }`.
    C11 6.5.15p4 (the first operand is evaluated, then a sequence point, then exactly one of the other two) and
    6.5.2.4 (the value of `cur++` is the old value, the side effect completes before the end of the full
    expression): `cond` is evaluated once, only the true branch reads `*cur` (old value) and advances `cur`, the
    false branch neither reads nor advances it; nothing else in the statement mentions `cur`, so the order of the
    read and the update inside the branch is unobservable. Every conditional initialiser that holds a `*p++`-like
    dereference in a branch and does not have exactly this shape is rejected (rule R48)."""
    low = Lowerer(text, main_file)

    def locals_of(fn):
        out, addr = {}, set()

        def rec(n):
            if n.get("kind") in ("VarDecl", "ParmVarDecl"):
                out[n["id"]] = n
            if n.get("kind") == "UnaryOperator" and n.get("opcode") == "&":
                v = strip(kids(n)[0])
                if v.get("kind") == "DeclRefExpr":
                    addr.add(v["referencedDecl"]["id"])
            for c in kids(n):
                rec(c)
        rec(fn)
        return out, addr

    def count_refs(n, vid):
        c = 1 if n.get("kind") == "DeclRefExpr" and n.get("referencedDecl", {}).get("id") == vid else 0
        return c + sum(count_refs(k, vid) for k in kids(n))

    def sites(n, out):
        s = _incdec_deref(n)
        if s:
            out.append(s)
        for c in kids(n):
            sites(c, out)
        return out

    def pure(n, what, forbidden, stmt):
        k = n.get("kind")
        if k == "DeclRefExpr":
            rd = n.get("referencedDecl", {})
            if rd.get("kind") not in ("VarDecl", "ParmVarDecl", "EnumConstantDecl"):
                raise Reject("R48", f"{what} mentions {rd.get('name')}, which is not a variable or constant", stmt)
            if "volatile" in rd.get("type", {}).get("qualType", ""):
                raise Reject("R48", f"{what} mentions the volatile {rd.get('name')}", stmt)
            if rd.get("id") in forbidden:
                raise Reject("R48", f"{what} mentions {rd.get('name')}, which the rewrite moves or assigns", stmt)
            return
        if k in R48_LITERALS:
            return
        if not (k in R48_PURE_KINDS or (k == "UnaryOperator" and n.get("opcode") in R48_PURE_UNOPS) or
                (k == "BinaryOperator" and n.get("opcode") in R48_PURE_BINOPS)):
            raise Reject("R48", f"{what} is not a side-effect-free expression of the supported kinds ({k} {n.get('opcode', '')})".replace(" )", ")"), stmt)
        for c in kids(n):
            pure(c, what, forbidden, stmt)

    def handle(stmt, parent_kind, decls, addr):
        vds = [k for k in kids(stmt) if k.get("kind") == "VarDecl"]
        cand = [v for v in vds if re.fullmatch(r"[^()\[\]]*\*(?:\s*(?:const|volatile|restrict|__restrict))*", v.get("type", {}).get("qualType", "").strip())
                and v.get("init") and kids(v) and strip(kids(v)[-1]).get("kind") == "ConditionalOperator"
                and sites(strip(kids(v)[-1]), []) and any(sites(b, []) for b in kids(strip(kids(v)[-1]))[1:])]
        if not cand:
            return
        if parent_kind != "CompoundStmt":
            raise Reject("R48", "a conditional `*p++` initialiser that is not a direct statement of a compound statement", stmt)
        if len(vds) != 1 or len(kids(stmt)) != 1:
            raise Reject("R48", "a conditional `*p++` initialiser in a multi-declarator declaration", stmt)
        vd = cand[0]
        name = vd["name"]
        if vd.get("storageClass") or vd.get("tls"):
            raise Reject("R48", f"{name} has a storage class", stmt)
        qt = vd.get("type", {}).get("qualType", "").strip()
        if re.search(r"\*\s*(?:const|volatile|restrict|__restrict)\b", qt):
            raise Reject("R48", f"{name} has type `{qt}` with a top-level qualifier: the declaration cannot be split into a declaration and "
                                "assignments without dropping it", stmt)
        cond_op = strip(kids(vd)[-1])
        cnd, tru, fal = kids(cond_op)
        t = strip(tru)
        s0 = _incdec_deref(t)
        if s0 is None:
            raise Reject("R48", "the true branch is not exactly `*cursor++`", stmt)
        deref, upd, var = s0
        if upd.get("opcode") != "++" or not upd.get("isPostfix") or var is None:
            raise Reject("R48", "the true branch is not a postfix increment of a plain variable (`*cursor++`)", stmt)
        rd = var["referencedDecl"]
        cd = decls.get(rd["id"])
        if cd is None or cd.get("kind") != "VarDecl" or cd.get("storageClass") or cd.get("tls"):
            raise Reject("R48", f"{rd['name']} is not an ordinary local variable (a parameter, static, extern or non-local)", stmt)
        if "volatile" in cd.get("type", {}).get("qualType", ""):
            raise Reject("R48", f"{rd['name']} is volatile", stmt)
        if rd["id"] in addr:
            raise Reject("R48", f"the address of {rd['name']} is taken in the function", stmt)
        if count_refs(stmt, rd["id"]) != 1:
            raise Reject("R48", f"{rd['name']} occurs again in the statement", stmt)
        forbidden = {vd["id"]}
        pure(cnd, "the condition", forbidden, stmt)
        pure(fal, "the false branch", forbidden, stmt)
        try:
            (c_s, c_e), (t_s, t_e), (f_s, f_e) = low.span(cnd, "condition"), low.span(tru, "true branch"), low.span(fal, "false branch")
            s_s, s_e = low.span(stmt, "statement")
        except Reject as r:
            raise Reject("R48", r.message, stmt)
        if low.text[s_e - 1] != ";":
            try:
                s_e = low.stmt_end(stmt)
            except Reject as r:
                raise Reject("R48", r.message, stmt)
        T = low.text
        if not (s_s < c_s <= c_e < t_s <= t_e < f_s <= f_e <= s_e):
            raise Reject("R48", "unexpected order of the parts of the statement", stmt)
        if not re.fullmatch(r"\s*\?\s*", T[c_e:t_s]) or not re.fullmatch(r"\s*:\s*", T[t_e:f_s]) or not re.fullmatch(r"\s*;", T[f_e:s_e]):
            raise Reject("R48", "the `?`, `:` or `;` of the statement is not written in the plain form (comment, macro or other text in between)", stmt)
        m = re.fullmatch(r"([^=;,(){}\[\]/]*?\b" + re.escape(name) + r")\s*=\s*", T[s_s:c_s])
        if not m:
            raise Reject("R48", "the declaration head is not `<type> name =` in plain text", stmt)
        ind = low.indent_at(s_s)
        cur = rd["name"]
        new = (f"{m.group(1)};\n{ind}if ({T[c_s:c_e]}) {{ {name} = *{cur}; {cur} += 1; }} else {{ {name} = {T[f_s:f_e]}; }}")
        low.edit(s_s, s_e, new, "R48", stmt)

    def visit(n, parent_kind, decls, addr):
        if n.get("kind") == "DeclStmt":
            handle(n, parent_kind, decls, addr)
        for c in kids(n):
            visit(c, n.get("kind"), decls, addr)

    for f in top_decls(ast, main_file):
        if f.get("kind") == "FunctionDecl" and has_body(f):
            low.fn = f["name"]
            decls, addr = locals_of(f)
            for c in kids(f):
                if c.get("kind") == "CompoundStmt":
                    visit(c, "FunctionDecl", decls, addr)
    return low.apply(), low.log


R49_SPELLINGS = ("restrict", "__restrict", "__restrict__")      # C99 and the two GNU spellings of the same qualifier; QCP 2.1.4 rejects all three in a cast


def _cast_walk(ast, main_file):
    """Every explicit cast (CStyleCastExpr) written in the main file, in tree order."""
    out = []

    def rec(n):
        if n.get("kind") == "CStyleCastExpr":
            out.append(n)
        for c in kids(n):
            rec(c)
    for d in top_decls(ast, main_file):
        rec(d)
    return out


def cast_signature(ast, main_file):
    """The types of the explicit casts of the main file with the restrict qualifiers and all white space erased: what R49 must not change."""
    def norm(q):
        return None if q is None else re.sub(r"\s+", "", re.sub(r"\b(?:restrict|__restrict|__restrict__)\b", "", q))
    return [(norm(c.get("type", {}).get("qualType")), norm(c.get("type", {}).get("desugaredQualType"))) for c in _cast_walk(ast, main_file)]


def r49(text, ast, main_file):
    """R49: the `restrict` qualifiers (also the GNU spellings `__restrict`, `__restrict__`) inside the type name of an explicit cast are deleted, at every pointer level:
    `(const float**restrict) e` -> `(const float**) e`, `(T * restrict * restrict) e` -> `(T * *) e`. Declarations (parameters, locals,
    typedefs, prototypes) keep their `restrict`; const, volatile and the pointer levels are not touched. C11 6.5.4p5: the result of a cast is
    not an lvalue, so the type of the cast expression is the unqualified version of the named type (6.3.2.1p2: an rvalue loses its
    qualifiers); 6.7.3p8: restrict only has an effect for objects accessed through lvalues of the qualified pointer type. A cast result is
    never such an lvalue, so deleting the qualifier from the type name does not change the program. QCP 2.1.4 rejects the token in a type name
    ("unexpected token 'restrict'; expected ')'"). A cast is changed where its `(` is written in the main file's text (also in a macro body or
    macro argument of the main file, once per spelling place, which changes every expansion alike); `restrict` that reaches a type name
    through a typedef or a macro that expands to the qualifier is not in the cast's text and stays."""
    low = Lowerer(text, main_file)
    T = low.text
    done = set()

    def close_paren(o):
        depth, j = 0, o
        while j < len(T):
            if T.startswith("/*", j):
                j = T.index("*/", j) + 2
                continue
            if T.startswith("//", j):
                j = T.index("\n", j)
                continue
            c = T[j]
            if c == "(":
                depth += 1
            elif c == ")":
                depth -= 1
                if depth == 0:
                    return j
            j += 1
        return None

    for f in top_decls(ast, main_file):
        if f.get("kind") == "FunctionDecl":
            low.fn = f["name"]
        else:
            low.fn = None

        def visit(n):
            if n.get("kind") == "CStyleCastExpr":
                b = n.get("range", {}).get("begin") or {}
                loc = b.get("spellingLoc", b)      # a cast written in a macro body or argument of the main file: its spelling place
                if loc.get("_file") == main_file and "offset" in loc and T[loc["offset"]] == "(" and loc["offset"] not in done:
                    o = loc["offset"]
                    done.add(o)
                    e = close_paren(o)
                    if e is None:
                        raise Reject("R49", "the parenthesis of a cast is not closed", n)
                    inner = T[o + 1:e]
                    # tokens of the type name (comments skipped)
                    j, spans = 0, []
                    while j < len(inner):
                        if inner.startswith("/*", j):
                            k = inner.index("*/", j) + 2
                            j = k
                            continue
                        if inner.startswith("//", j):
                            k = inner.find("\n", j)
                            j = len(inner) if k < 0 else k
                            continue
                        m = re.match(r"[A-Za-z_]\w*", inner[j:])
                        if m:
                            if m.group(0) in R49_SPELLINGS:
                                spans.append((j, j + m.end()))
                            j += m.end()
                            continue
                        j += 1
                    if spans:
                        new, last = [], 0
                        for s, t in spans:
                            new.append(inner[last:s])
                            last = t
                            if s > 0 and inner[s - 1].isspace():
                                while last < len(inner) and inner[last].isspace():
                                    last += 1
                        new.append(inner[last:])
                        newinner = "".join(new)
                        if spans[-1][1] == len(inner.rstrip()):
                            newinner = newinner.rstrip()
                        low.edit(o, e + 1, "(" + newinner + ")", "R49", n)
            for c in kids(n):
                visit(c)
        visit(f)
    return low.apply(), low.log


R53_TYPES = {"i64": "long long", "u64": "unsigned long long"}
R53_DECLS = {k: f"{t} (qcp_floor_{k})({t} x);\n" for k, t in R53_TYPES.items()}


def r53_host(kind):
    t = R53_TYPES[kind]
    return ("/* Generated host implementation; QCP contracts come from the common library. */\n"
            f"#ifndef QCP_FLOOR_{kind.upper()}_HOST_H\n#define QCP_FLOOR_{kind.upper()}_HOST_H\n"
            "#include <math.h>\n" + R53_DECLS[kind] +
            f"#define qcp_floor_{kind}(x) (({t})floor((double)(x)))\n#endif\n")


def r53_unsigned(cfg, text, call_span, arg_text, arg_type, profile, preprocessed):
    """Use the canonical AST type; ask clang for target-dependent char/enum types.
    The diagnostic choose-expression does not enter the generated program. typeof
    inspects E without evaluating it, and clang selects a typed integer literal.
    """
    if arg_type.startswith("unsigned ") or arg_type in ("_Bool", "bool"):
        return True
    if arg_type != "char" and not arg_type.startswith("enum "):
        return False
    a, b = call_span
    probe = f"__builtin_choose_expr(((__typeof__({arg_text}))-1) < ((__typeof__({arg_text}))0), 0LL, 0ULL)"
    with tempfile.TemporaryDirectory(prefix="r53_signedness_") as tmp:
        path = (Path(tmp)/"type.c").resolve()
        path.write_bytes((text[:a] + probe + text[b:]).encode("latin-1"))
        _, tree, _ = parse(cfg, path, preprocessed=preprocessed)
        annotate_files(tree, {"file": None})
        selected = []
        def visit(n):
            loc = n.get("range", {}).get("begin", {})
            if n.get("kind") == "ChooseExpr" and loc.get("_file") == str(path) and loc.get("offset") == a:
                selected.append(canonical(n.get("type")))
            for c in kids(n):
                visit(c)
        visit(tree)
    if len(selected) != 1 or selected[0] not in ("long long", "unsigned long long"):
        raise Reject("R53", "clang did not determine integer signedness")
    return selected[0] == "unsigned long long"


def r53(cfg, text, ast, main_file, profile, preprocessed=False):
    """Lower only verified libc floor(integer) immediately converted to integer.
    The source integer must satisfy the common provider's exact-value range before
    conversion to the same-signedness 64-bit provider type; the original destination conversion must be defined.
    This stage does not create a contract or discharge either obligation.
    """
    low = Lowerer(text, main_file)
    math_headers = {str((REPO / d / "math.h").resolve()) for d in cfg["libc_includes"]}
    decls, reserved = [], []
    def gather(n):
        if n.get("name") in ("qcp_floor_i64", "qcp_floor_u64"):
            reserved.append(n)
        if n.get("kind") == "FunctionDecl" and n.get("name") == "floor":
            decls.append(n)
        for c in kids(n):
            gather(c)
    gather(ast)
    safe = {d["id"] for d in decls if node_file(d) in math_headers and
            d.get("type", {}).get("qualType") == "double (double)" and not has_body(d)}
    user_floor = any(d["id"] not in safe for d in decls)
    macro_checked = [False]

    def integer(n):
        q = canonical(n.get("type"))
        q = re.sub(r"\b(?:const|volatile|restrict)\b", "", q).strip()
        return bool(R51_INT_TYPE.fullmatch(q) or q.startswith("enum "))

    def visit(n, anc):
        # A macro named floor may expand without leaving any CallExpr at all.
        for loc in n.get("range", {}).values():
            ex = loc.get("expansionLoc", {}) if isinstance(loc, dict) else {}
            if ex.get("_file") == main_file and re.match(r"floor\b", text[ex.get("offset", len(text)):]):
                raise Reject("R53", "floor is a macro expansion, not a direct math.h call", n)
        if n.get("kind") == "CallExpr" and kids(n):
            callee = strip(kids(n)[0])
            rd = callee.get("referencedDecl", {})
            if rd.get("name") == "floor":
                if rd.get("kind") != "FunctionDecl" or rd.get("id") not in safe or user_floor:
                    raise Reject("R53", "floor is not exclusively declared by the configured libc math.h", n)
                if any(not low.plain(n["range"][k]) for k in ("begin", "end")):
                    raise Reject("R53", "macro-spelled floor calls are unsupported", n)
                args = kids(n)[1:]
                # Remove exactly the parameter conversion, never an explicit cast in E.
                arg = args[0] if len(args) == 1 else {}
                while arg.get("kind") == "ParenExpr":
                    arg = kids(arg)[0]
                if arg.get("kind") == "ImplicitCastExpr" and arg.get("castKind") == "IntegralToFloating":
                    arg = kids(arg)[0]
                if len(args) != 1 or not integer(arg):
                    raise Reject("R53", "floor argument is not an integer expression before parameter conversion", n)
                i = len(anc) - 1
                while i >= 0 and anc[i].get("kind") == "ParenExpr":
                    i -= 1
                parent = anc[i] if i >= 0 else {}
                if parent.get("kind") not in ("ImplicitCastExpr", "CStyleCastExpr") or not integer(parent) or parent.get("castKind") not in ("FloatingToIntegral", "FloatingToBoolean"):
                    raise Reject("R53", "floor result is not immediately converted to an integer type", n)
                if reserved or any(name in c_tokens(text) for name in ("qcp_floor_i64", "qcp_floor_u64")):
                    raise Reject("R53", "an R53 provider is already an input identifier", n)
                if not macro_checked[0]:
                    cmd = clang_command(cfg, profile, Path(main_file), preprocessed)
                    cmd = [x for x in cmd if x != "-fsyntax-only"]
                    cmd[-1:-1] = ["-E", "-dM"]
                    pp = subprocess.run(cmd, capture_output=True, text=True, env=clang_env())
                    if pp.returncode or re.search(r"^#define\s+qcp_floor_[iu]64\b", pp.stdout, re.M):
                        raise Reject("R53", "provider macro collision or macro identity unavailable", n)
                    macro_checked[0] = True
                a, b = low.span(n)
                # Derive E from the AST, including its source parentheses and explicit casts.
                x, y = low.span(arg)
                if not a <= x < y <= b:
                    raise Reject("R53", "floor argument source range could not be confirmed", n)
                arg_type = re.sub(r"\b(?:const|volatile|restrict)\b", "", canonical(arg.get("type"))).strip()
                unsigned = r53_unsigned(cfg, text, (a, b), text[x:y], arg_type, profile, preprocessed)
                kind = "u64" if unsigned else "i64"
                low.edit(a, b, f"qcp_floor_{kind}(({R53_TYPES[kind]})(" + text[x:y] + "))", "R53", n)
                low.log[-1].update({"source_integer_type": canonical(arg.get("type")),
                                    "destination_integer_type": canonical(parent.get("type")),
                                    "provider": "qcp_floor_" + kind,
                                    "argument_signedness": "unsigned" if unsigned else "signed",
                                    "range_obligation": "original E before provider cast must be in " + ("[0, 9007199254740991]" if unsigned else "[-9007199254740991, 9007199254740991]") + "; original destination conversion must be defined"})
        for c in kids(n):
            visit(c, anc + [n])
    for f in top_decls(ast, main_file):
        low.fn = f.get("name")
        visit(f, [])
    result = low.apply()
    if low.log:
        used = {e["provider"].removeprefix("qcp_floor_") for e in low.log}
        result = "".join(R53_DECLS[k] for k in sorted(used)) + result
    return result, low.log


R51_NAMES = ("__builtin_expect", "__builtin_expect_with_probability")
R51_CONST_KINDS = frozenset(["IntegerLiteral", "CharacterLiteral", "FloatingLiteral", "ImplicitCastExpr", "ParenExpr", "ConstantExpr", "CStyleCastExpr"])
R51_CONST_UNOPS = frozenset(["-", "+", "!", "~"])
R51_CONST_BINOPS = frozenset(["+", "-", "*", "/", "%", "<<", ">>", "<", ">", "<=", ">=", "==", "!=", "&", "|", "^", "&&", "||"])
R51_INT_TYPE = re.compile(r"(?:unsigned |signed )?(?:_Bool|bool|char|short|int|long|long long)(?: int)?")


def r51(text, ast, main_file):
    """R51: `__builtin_expect(e, c)` -> `(e)` (also `__builtin_expect_with_probability(e, c, p)`). The GCC manual: the value of the call is `e`,
    `c` (and `p`) only a hint for the compiler. The call converts `e` to `long` and returns a `long`; `(e)` has the type of `e`. The two agree
    in every use R51 accepts: the call is (through parentheses and conversions) the condition of if/while/do/for, the condition of `?:`, an operand
    of `!`, `&&`, `||`, or an operand of `==`/`!=` whose other operand is an integer literal, and `e` has an integer, bool or pointer type (the
    conversion to long keeps zero and non-zero apart and keeps values for the comparison with a small literal). The callee must be clang's implicit
    declaration of the builtin (a user declaration or definition of the same name is rejected), `c` (and `p`) must be constant expressions, and
    `e` is copied verbatim, so it is evaluated exactly once as before. Any other use is rejected (R51). Calls spelled by a macro expansion (e.g.
    XNN_LIKELY of a header) are not text of the main file and are left alone."""
    low = Lowerer(text, main_file)
    T = low.text
    implicit = {d["id"] for d in kids(ast) if d.get("kind") == "FunctionDecl" and d.get("isImplicit") and d.get("name") in R51_NAMES}

    def const_expr(n):
        k = n.get("kind")
        if k in ("IntegerLiteral", "CharacterLiteral", "FloatingLiteral"):
            return True
        if k == "DeclRefExpr":
            return n.get("referencedDecl", {}).get("kind") == "EnumConstantDecl"
        if k == "UnaryExprOrTypeTraitExpr":
            return n.get("name") in ("sizeof", "alignof", "_Alignof")
        if k in R51_CONST_KINDS or (k == "UnaryOperator" and n.get("opcode") in R51_CONST_UNOPS) or \
                (k == "BinaryOperator" and n.get("opcode") in R51_CONST_BINOPS):
            return all(const_expr(c) for c in kids(n))
        return False

    def is_int_literal(n):
        return strip(n).get("kind") == "IntegerLiteral"

    def truth_context(call, anc):
        child, i = call, len(anc) - 1
        while i >= 0 and anc[i].get("kind") in ("ParenExpr", "ImplicitCastExpr"):
            child, i = anc[i], i - 1
        if i < 0:
            return False
        p = anc[i]
        k, ch = p.get("kind"), kids(p)
        if k == "UnaryOperator":
            return p.get("opcode") == "!"
        if k == "BinaryOperator":
            if p.get("opcode") in ("&&", "||"):
                return True
            if p.get("opcode") in ("==", "!="):
                other = ch[1] if ch[0] is child else ch[0]
                return is_int_literal(other)
            return False
        if k == "ConditionalOperator":
            return ch[0] is child
        if k == "IfStmt":
            return ch[int(bool(p.get("hasInit"))) + int(bool(p.get("hasVar")))] is child
        if k == "WhileStmt":
            return ch[int(bool(p.get("hasVar")))] is child
        if k == "DoStmt":
            return ch[1] is child
        if k == "ForStmt":
            return len(ch) == 5 and ch[2] is child
        return False

    def visit(n, anc):
        if n.get("kind") == "CallExpr" and kids(n):
            callee = strip(kids(n)[0])
            rd = callee.get("referencedDecl", {}) if callee.get("kind") == "DeclRefExpr" else {}
            if rd.get("kind") == "FunctionDecl" and rd.get("name") in R51_NAMES:
                b, e = n.get("range", {}).get("begin"), n.get("range", {}).get("end")
                if low.plain(b) and low.plain(e):
                    name = rd["name"]
                    if rd["id"] not in implicit:
                        raise Reject("R51", f"{name} is declared or defined in the program, not the compiler builtin", n)
                    nargs = 2 if name == "__builtin_expect" else 3
                    args = kids(n)[1:]
                    if len(args) != nargs:
                        raise Reject("R51", f"{name} is called with {len(args)} arguments", n)
                    if not all(const_expr(a) for a in args[1:]):
                        raise Reject("R51", f"the hint of {name} is not a constant expression", n)
                    t0 = strip(args[0])
                    dq = t0.get("type", {}).get("desugaredQualType") or t0.get("type", {}).get("qualType", "")
                    if not (R51_INT_TYPE.fullmatch(dq.strip()) or dq.strip().endswith("*")):
                        raise Reject("R51", f"the first argument of {name} has type `{dq}`, not an integer, bool or pointer type", n)
                    if not truth_context(n, anc):
                        raise Reject("R51", f"the value of {name} is used outside a condition (the call has type long, `(e)` has the type of e)", n)
                    s, t = low.span(n, "call")
                    m = re.match(r"\s*\(", T[low.span(callee)[1]:t])
                    if not m:
                        raise Reject("R51", f"the `(` of the {name} call is not written in the plain form", n)
                    open_i = low.span(callee)[1] + m.end() - 1
                    spans, close = low.paren_args(open_i)
                    if close != t - 1 or len(spans) != nargs:
                        raise Reject("R51", f"the argument list of the {name} call could not be split", n)
                    a0 = T[spans[0][0]:spans[0][1]]
                    low.edit(s, t, "(" + a0 + ")", "R51", n)
        for c in kids(n):
            visit(c, anc + [n])

    for f in top_decls(ast, main_file):
        low.fn = f["name"] if f.get("kind") == "FunctionDecl" else None
        visit(f, [])
    return low.apply(), low.log


def r23(text, ast, main_file):
    """R23: `T v = *p++;` / `x = *p++;` -> `T v = *p; p += 1;` (and the --p, ++p, p-- forms:
    postfix: the update follows the statement; prefix: it precedes it). C11 6.5.2.4: the
    value of `p++` is p before the update and the side effect completes before the end of
    the full expression, so, when p occurs nowhere else in the statement, evaluating the
    dereference first and updating p afterwards is the same. Every `*p++`-like dereference
    that does not satisfy all conditions is rejected (rule R23)."""
    low = Lowerer(text, main_file)

    def locals_of(fn):
        out, addr = {}, set()

        def rec(n):
            if n.get("kind") in ("VarDecl", "ParmVarDecl"):
                out[n["id"]] = n
            if n.get("kind") == "UnaryOperator" and n.get("opcode") == "&":
                v = strip(kids(n)[0])
                if v.get("kind") == "DeclRefExpr":
                    addr.add(v["referencedDecl"]["id"])
            for c in kids(n):
                rec(c)
        rec(fn)
        return out, addr

    def count_refs(n, vid):
        c = 1 if n.get("kind") == "DeclRefExpr" and n.get("referencedDecl", {}).get("id") == vid else 0
        return c + sum(count_refs(k, vid) for k in kids(n))

    def sites(n, out):
        s = _incdec_deref(n)
        if s:
            out.append(s)
        for c in kids(n):
            sites(c, out)
        return out

    def path_to(root, target):
        if root is target:
            return [root]
        for c in kids(root):
            p = path_to(c, target)
            if p:
                return [root] + p
        return None

    def check_site(stmt, site, decls, addr):
        deref, upd, var = site
        if var is None:
            raise Reject("R23", "operand of ++/-- under the dereference is not a plain variable", stmt)
        d = var["referencedDecl"]
        vd = decls.get(d["id"])
        if vd is None or vd.get("storageClass") in ("static", "extern"):
            raise Reject("R23", f"{d['name']} is not an ordinary local variable or parameter", stmt)
        if "volatile" in (vd.get("type", {}).get("qualType", "")):
            raise Reject("R23", f"{d['name']} is volatile", stmt)
        if d["id"] in addr:
            raise Reject("R23", f"the address of {d['name']} is taken in the function", stmt)
        if count_refs(stmt, d["id"]) != 1:
            raise Reject("R23", f"{d['name']} occurs again in the statement", stmt)

    def check_path(stmt, root, deref):
        path = path_to(root, deref)
        if path is None:
            return False
        for i, a in enumerate(path[:-1]):
            k = a.get("kind")
            ok = k in R23_SAFE_KINDS or \
                (k == "UnaryOperator" and a.get("opcode") in R23_SAFE_UNOPS) or \
                (k == "BinaryOperator" and a.get("opcode") in R23_SAFE_BINOPS) or \
                (k == "CallExpr" and kids(a) and path[i + 1] is not kids(a)[0])
            if not ok:
                raise Reject("R23", f"the dereference is nested in a {k} {a.get('opcode', '')}".rstrip()
                                    + " (conditionally or not-simply evaluated)", stmt)
        return True

    def handle(stmt, decls, addr):
        ss = sites(stmt, [])
        if not ss:
            return
        for s in ss:
            check_site(stmt, s, decls, addr)
        if stmt.get("kind") == "DeclStmt":
            vds = [k for k in kids(stmt) if k.get("kind") == "VarDecl"]
            if len(vds) != len(kids(stmt)) or any(not kids(v) or v.get("storageClass") == "static" for v in vds):
                raise Reject("R23", "declaration statement has a static declarator or a declarator without initialiser", stmt)
            for s in ss:
                if not any(check_path(stmt, kids(v)[-1], s[0]) for v in vds):
                    raise Reject("R23", "the dereference is not inside an initialiser", stmt)
            if len(vds) > 1:
                for v in vds:
                    if len(sites(kids(v)[-1], [])) != 1:
                        raise Reject("R23", "a declarator of a multi-declarator declaration does not hold exactly "
                                            "one `*p++`-like dereference", stmt)
        elif strip(stmt).get("kind") == "BinaryOperator" and strip(stmt).get("opcode") == "=":
            lhs, rhs = kids(strip(stmt))
            for s in ss:
                if strip(lhs) is s[0]:
                    continue
                if not check_path(stmt, rhs, s[0]):
                    raise Reject("R23", "the dereference is neither the whole left-hand side nor inside the "
                                        "right-hand side", stmt)
        else:
            raise Reject("R23", "statement is neither a declaration with initialiser nor `x = expr;`", stmt)
        try:
            spans = [(low.span(u, "increment"), low.span(v, "pointer variable"), u, v) for _, u, v in ss]
            s_s, s_e = low.span(stmt, "statement")
        except Reject as r:
            raise Reject("R23", r.message, stmt)
        if low.text[s_e - 1] != ";":
            s_e = low.stmt_end(stmt)
        spans.sort(key=lambda x: x[0][0])
        pre, post = [], []
        for (u_s, u_e), (v_s, v_e), u, v in spans:
            name = v["referencedDecl"]["name"]
            step = f"{name} += 1;" if u["opcode"] == "++" else f"{name} -= 1;"
            low.edit(u_s, u_e, low.text[v_s:v_e], "R23", u)
            (post if u.get("isPostfix") else pre).append(step)
        if post:
            low.edit(s_e, s_e, " " + " ".join(post), "R23", stmt, original="")
        if pre:
            low.edit(s_s, s_s, " ".join(pre) + " ", "R23", stmt, original="")

    def visit(n, decls, addr):
        if n.get("kind") == "CompoundStmt":
            for c in kids(n):
                if c.get("kind") == "CompoundStmt":
                    continue
                own = [k for k in kids(c) if k.get("kind") == "CompoundStmt"]
                if own or c.get("kind") in ("IfStmt", "WhileStmt", "DoStmt", "ForStmt", "SwitchStmt",
                                            "CaseStmt", "DefaultStmt", "LabelStmt", "AttributedStmt"):
                    check_compound_parts(c, decls, addr)
                else:
                    handle(c, decls, addr)
        for c in kids(n):
            visit(c, decls, addr)

    def check_compound_parts(c, decls, addr):
        """A control statement: every `*p++`-like dereference outside nested compound
        statements (condition, init, unbraced body) is rejected; braced bodies are
        visited as compound statements of their own."""
        def rec(n):
            if n.get("kind") == "CompoundStmt":
                return
            s = _incdec_deref(n)
            if s:
                raise Reject("R23", f"`*p++`-like dereference in a {c.get('kind')} (condition, initialiser or "
                                    "unbraced body), not a direct statement of a compound statement", c)
            for k in kids(n):
                rec(k)
        rec(c)

    for f in top_decls(ast, main_file):
        if f.get("kind") == "FunctionDecl" and has_body(f):
            low.fn = f["name"]
            decls, addr = locals_of(f)
            for c in kids(f):
                if c.get("kind") == "CompoundStmt":
                    visit(c, decls, addr)
    return low.apply(), low.log


def r21(cfg, text, ast, main_file):
    """R21: when one call receives the same by-value vector variable as several arguments,
    copy it into a fresh temporary (declared just before the enclosing statement) for the
    2nd and later occurrences. QCP cannot split the single resource of a variable between
    two parameters. The call must be the whole expression statement, the whole initialiser
    of a single declaration, or the whole right-hand side of a plain `x = call;`, and its
    arguments must contain no calls or assignments, so the copy sees the value the call sees."""
    low = Lowerer(text, main_file)

    def dups(call):
        seen = {}
        for a in kids(call)[1:]:
            r = _var_ref(a)
            if r is None or not is_vec(cfg, r.get("type")):
                continue
            seen.setdefault(r["referencedDecl"]["id"], []).append(r)
        return [v for v in seen.values() if len(v) > 1]

    def check_stmt(c):
        if c.get("kind") == "CompoundStmt":
            return
        calls = [k for k in _walk_calls(c, []) if dups(k)]
        if not calls:
            return
        if len(calls) > 1:
            raise Reject("R21", "several calls with repeated vector arguments in one statement", c)
        call = calls[0]
        e = strip(c)
        if c.get("kind") == "DeclStmt":
            vds = [d for d in kids(c) if d.get("kind") == "VarDecl"]
            ok = len(vds) == 1 and bool(kids(vds[0])) and strip(kids(vds[0])[-1]) is call
        elif e.get("kind") == "BinaryOperator" and e.get("opcode") == "=":
            ok = strip(kids(e)[1]) is call
        else:
            ok = e is call
        if not ok:
            raise Reject("R21", "call with repeated vector arguments is not the whole expression, initialiser or "
                                "right-hand side of its statement", c)
        if any(_has_call_or_assign(a) for a in kids(call)[1:]):
            raise Reject("R21", "arguments of a call with repeated vector arguments contain calls or assignments", call)
        stmt_start, _ = low.span(c, "statement")
        ind = low.indent_at(stmt_start)
        pre = []
        for group in dups(call):
            for r in group[1:]:
                while True:
                    low.temp_counter += 1
                    tmp = f"qcpv_dup{low.temp_counter}"
                    if tmp not in low.idents:
                        low.idents.add(tmp)
                        break
                ty = low.type_text(r["type"])
                pre.append(f"{ty} {tmp} = {r['referencedDecl']['name']};\n{ind}")
                s, e2 = low.span(r, "repeated vector argument")
                low.edit(s, e2, tmp, "R21", r)
        low.edit(stmt_start, stmt_start, "".join(pre), "R21", c, original="")

    def visit(n):
        if n.get("kind") == "CompoundStmt":
            for c in kids(n):
                check_stmt(c)
        for c in kids(n):
            visit(c)

    for f in top_decls(ast, main_file):
        if f.get("kind") == "FunctionDecl" and has_body(f) and f.get("name") not in R33_DROP[0]:
            low.fn = f["name"]
            for c in kids(f):
                if c.get("kind") == "CompoundStmt":
                    visit(c)
    return low.apply(), low.log


def r42(cfg, text, ast, main_file):
    """R42 (X-C): a block-level declaration `T a, b = e, c;` whose declarators are all by-value vector
    variables of one type -> `T a; T b = e; T c;`. Declarators are sequenced, so a later initialiser sees the
    earlier ones either way; the shared type specifier is repeated verbatim. Mixed declarations and anything
    that is not `T name[ = init]` are left to R31's rejection."""
    low = Lowerer(text, main_file)

    def split(n):
        vds = [d for d in kids(n) if d.get("kind") == "VarDecl"]
        if len(vds) < 2 or len(vds) != len(kids(n)) or not all(is_vec(cfg, d.get("type")) for d in vds):
            return
        if len({d["type"]["qualType"] for d in vds}) != 1 or any(d.get("storageClass") or d.get("tls") for d in vds):
            raise Reject("R42", "vector declarators of different types or with a storage class in one declaration", n)
        s0, e0 = low.span(n, "declaration")
        if low.text[e0 - 1] != ";":
            e0 = low.stmt_end(n)
        names = [d["loc"]["offset"] for d in vds]
        if any(d["loc"].get("_file", main_file) != main_file or "offset" not in d["loc"] for d in vds):
            raise Reject("R42", "declarator located in a macro expansion", n)
        prefix = low.text[s0:names[0]]
        if not re.fullmatch(r"(?:const\s+)?[A-Za-z_]\w*\s+", prefix):
            raise Reject("R42", "unusual type specifier in a multi-declarator vector declaration", n)
        parts = []
        for i, d in enumerate(vds):
            ds, de = low.span(d, "declarator")
            end = de
            nxt = names[i + 1] if i + 1 < len(vds) else e0
            gap = low.text[de:nxt]
            if not re.fullmatch(r"\s*,\s*" if i + 1 < len(vds) else r"\s*;", gap):
                raise Reject("R42", "unusual separator between declarators", n)
            parts.append(low.text[names[i]:end])
        low.edit(s0, e0, " ".join(f"{prefix}{x};" for x in parts), "R42", n)

    def visit(n):
        if n.get("kind") == "CompoundStmt":
            for c in kids(n):
                if c.get("kind") == "DeclStmt":
                    split(c)
        for c in kids(n):
            visit(c)

    for f in top_decls(ast, main_file):
        if f.get("kind") == "FunctionDecl" and has_body(f) and f.get("name") not in R33_DROP[0]:
            low.fn = f["name"]
            for c in kids(f):
                if c.get("kind") == "CompoundStmt":
                    visit(c)
    return low.apply(), low.log


def r22(cfg, text, ast, main_file):
    """R22: at a call of a user-defined function (not from a system header) that takes a
    vector by value and writes the heap (itself or through the functions it calls, judged
    by the ISA's `heap_write_regex` on callee names), insert the comment
    `/*@ where <param>=&<variable>, ... */` right after the call, one binding per by-value
    vector parameter. Comment-only: the C token sequence must be unchanged (checked)."""
    low = Lowerer(text, main_file)
    sysd = system_dirs(cfg)
    heap_rx = re.compile(cfg["heap_write_regex"])
    defs = {d["name"]: d for d in kids(ast) if d.get("kind") == "FunctionDecl" and has_body(d)}
    memo = {}

    def writes(name, stack=()):
        if heap_rx.match(name):
            return True
        if name in memo:
            return memo[name]
        if name in stack or name not in defs:
            return False
        res = any(writes(c, stack + (name,)) for c in sorted(fn_refs(defs[name], set()) - {name}))
        memo[name] = res
        return res

    def wrapper(name):
        d = defs.get(name)
        if d is None:
            return None
        f = node_file(d)
        if f is None or any(f.startswith(s) for s in sysd):
            return None
        params = [p for p in kids(d) if p.get("kind") == "ParmVarDecl"]
        if not any(is_vec(cfg, p.get("type")) for p in params) or not writes(name):
            return None
        return params

    def visit(n):
        if n.get("kind") == "CallExpr":
            name = callee_name(n)
            params = wrapper(name) if name else None
            if params:
                binds = []
                for p, a in zip(params, kids(n)[1:]):
                    if not is_vec(cfg, p.get("type")):
                        continue
                    r = _var_ref(a)
                    if r is None or not p.get("name"):
                        raise Reject("R22", f"vector argument of heap-writing wrapper {name} is not a plain variable "
                                            "or its parameter is unnamed", n)
                    binds.append(f"{p['name']}=&{r['referencedDecl']['name']}")
                _, e = low.span(n, "wrapper call")
                if not re.match(r"\s*/\*@\s*where\b", low.text[e:]):
                    low.edit(e, e, "\n/*@ where " + ", ".join(binds) + " */\n", "R22", n, original="")
        for c in kids(n):
            visit(c)

    for f in top_decls(ast, main_file):
        if f.get("kind") == "FunctionDecl" and has_body(f):
            low.fn = f["name"]
            for c in kids(f):
                if c.get("kind") == "CompoundStmt":
                    visit(c)
    out = low.apply()
    if c_tokens(out) != c_tokens(text):
        raise Reject("INTERNAL", "R22 changed the C token sequence")
    return out, low.log


# ----------------------------------------------------------------------------
# v1.9 rules: R28 (hexadecimal floating literals, all ISAs), R29 (lift nested vector calls) and
# R30 (`where` annotation for calls with by-value vector variables); R29/R30 only for ISAs with
# enable_r29 / enable_r30 (x86).

HEXFLOAT = re.compile(r"0[xX]([0-9a-fA-F]*)(?:\.([0-9a-fA-F]*))?[pP]([+-]?[0-9]+)([fFlL]?)\Z")


def _format_decimal(digits, e10):
    """digits * 10**e10 as a C decimal floating constant body (no suffix)."""
    if e10 == 0:
        if len(digits) <= 40:
            return digits + ".0"
        m = digits.rstrip("0")
        return m[0] + "." + (m[1:] or "0") + "e" + str(len(digits) - 1)
    k = -e10
    if k <= 40:
        if len(digits) > k:
            return digits[:-k] + "." + digits[-k:]
        return "0." + "0" * (k - len(digits)) + digits
    return digits[0] + "." + (digits[1:] or "0") + "e" + str(len(digits) - 1 - k)


def float_literal_value(tok):
    """Exact value (Fraction) of a decimal or hexadecimal floating literal token without an `l`/`L` suffix, else None."""
    t = tok.strip()
    if t[:2] in ("0x", "0X"):
        m = HEXFLOAT.match(t)
        if not m or not (m.group(1) or m.group(2)) or m.group(4) in ("l", "L"):
            return None
        ip, fp, ex = m.group(1), m.group(2) or "", int(m.group(3))
        mant, e2 = int(ip + fp, 16), ex - 4 * len(fp)
        return Fraction(mant << e2) if e2 >= 0 else Fraction(mant, 1 << -e2)
    m = re.fullmatch(r"((?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?)[fF]?", t)
    return Fraction(Decimal(m.group(1))) if m else None


def float32_bits_exact(neg, value):
    """binary32 bit pattern of +-value if that value is exactly a float, else None."""
    try:
        d = float(value)
        if Fraction(d) != value:
            return None
        d = -d if neg else d
        b = struct.pack("<f", d)
        if Fraction(struct.unpack("<f", b)[0]) != (-value if neg else value):
            return None
        return struct.unpack("<I", b)[0]
    except (OverflowError, ValueError):
        return None


def hexfloat_decimal(tok, ftype):
    """R28: exact decimal spelling (same suffix) of a hexadecimal floating literal. Rejects
    unless the literal's value is exactly representable in its type (float: suffix f; double:
    no suffix) and the decimal string, read back as that type, has the same bits."""
    m = HEXFLOAT.match(tok)
    if not m or not (m.group(1) or m.group(2)):
        raise Reject("R28", f"cannot parse hexadecimal floating literal {tok!r}")
    ip, fp, ex, suf = m.group(1), m.group(2) or "", int(m.group(3)), m.group(4)
    if ftype not in ("float", "double") or suf in ("l", "L") or (suf in ("f", "F")) != (ftype == "float"):
        raise Reject("R28", f"hexadecimal floating literal {tok!r} has type {ftype}: only float (suffix f) "
                            "and double (no suffix) are supported")
    mant, e2 = int(ip + fp, 16), ex - 4 * len(fp)
    if mant == 0:
        value, digits, e10 = Fraction(0), "0", 0
    else:
        while mant % 2 == 0:
            mant //= 2
            e2 += 1
        if e2 + mant.bit_length() > 1025 or e2 < -1080:
            raise Reject("R28", f"hexadecimal floating literal {tok!r} is outside the {ftype} range")
        value = Fraction(mant << e2) if e2 >= 0 else Fraction(mant, 1 << -e2)
        digits, e10 = (str(mant << e2), 0) if e2 >= 0 else (str(mant * 5 ** -e2), e2)
    try:
        d = float(value)
        if Fraction(d) != value:
            raise ValueError("double")
        if ftype == "float":
            f = struct.unpack("<f", struct.pack("<f", d))[0]
            if Fraction(f) != value:
                raise ValueError("float")
    except (OverflowError, ValueError):
        raise Reject("R28", f"hexadecimal floating literal {tok!r} is not exactly representable as {ftype}")
    s = _format_decimal(digits, e10)
    fmt = "<f" if ftype == "float" else "<d"
    try:
        back = float(s)
        same = Fraction(Decimal(s)) == value and struct.pack(fmt, back) == struct.pack(fmt, float(value))
    except (OverflowError, ValueError):
        same = False
    if not same:
        raise Reject("INTERNAL", f"R28: decimal {s} does not read back as {tok!r}")
    return s + suf


def fl_values(ast):
    """(type, value) of every FloatingLiteral of the AST, in AST order."""
    out = []

    def rec(n):
        if isinstance(n, dict):
            if n.get("kind") == "FloatingLiteral":
                out.append((n.get("type", {}).get("qualType"), n.get("value")))
            for c in kids(n):
                rec(c)
    rec(ast)
    return out


R43_LITERAL = re.compile(r"(\d+)\.((?:[eE][+-]?\d+)?[fFlL]?)")


def r28(text, ast, main_file, r43=True):
    """R28: replace each hexadecimal floating literal of the main file (QCP cannot parse them)
    by its exact decimal expansion, keeping the suffix. A literal spelled inside a macro that
    the main file defines is rewritten in the macro body (once). Literals spelled in other
    files are left alone.
    R43 (same stage, same positions): a decimal floating literal written without digits after the
    point (`0.f`, `-0.f` = unary minus on `0.f`, `1.e3f`, `2.`) gets a `0` after the point (`0.0f`,
    `1.0e3f`, `2.0`). The token has the same value and type (C11 6.4.4.2: the fractional part is
    optional); QCP 2.1.4 prints the real literal of `-0.f` as `(0.)`, which Coq cannot lex (the goal
    file does not compile), whereas `-0.0f` is printed `(0.0)` and gives `fp32_neg (fp32_of_real 0.0)`. Hexadecimal floating literals are not touched by R43."""
    low = Lowerer(text, main_file)
    done = set()

    def visit(n):
        if n.get("kind") == "FloatingLiteral":
            b = n.get("range", {}).get("begin", {})
            if low.plain(b):
                pos = (b["offset"], b["tokLen"])
            elif b.get("spellingLoc", {}).get("_file") == main_file:
                pos = (b["spellingLoc"]["offset"], b["spellingLoc"]["tokLen"])
            else:
                pos = None
            if pos and pos not in done:
                tok = text[pos[0]:pos[0] + pos[1]]
                if tok[:2] in ("0x", "0X"):
                    done.add(pos)
                    dec = hexfloat_decimal(tok, n.get("type", {}).get("qualType"))
                    low.edit(pos[0], pos[0] + pos[1], dec, "R28", n)
                elif r43 and R43_LITERAL.fullmatch(tok):
                    done.add(pos)
                    m43 = R43_LITERAL.fullmatch(tok)
                    low.edit(pos[0], pos[0] + pos[1], m43.group(1) + ".0" + m43.group(2), "R43", n)
        for c in kids(n):
            visit(c)

    for d in top_decls(ast, main_file):
        low.fn = d.get("name") if d.get("kind") == "FunctionDecl" else None
        visit(d)
    return low.apply(), low.log


# ----------------------------------------------------------------------------
# R41 (x86, --preprocessed): a clang-header intrinsic macro whose expansion is a builtin call is folded back to the
# macro's own name. The table is read from the compiler's `-dM` dump of the profile headers: a function-like macro
# `NAME(p1..pn)` whose body is exactly `((RT)__builtin_ia32_B((AT1)(PT1)(p1), (int)(p2), ...))` (every parameter used
# once, in order, as `(AT)(PT)(p)` or `(int)(p)`) maps the builtin B to NAME; a builtin reached by two macros is dropped.
R41_BODY = re.compile(r"\(\((?P<rt>[A-Za-z_]\w*)\)(?P<b>__builtin_ia32_\w+)\((?P<args>.*)\)\)\Z")
R41_ARG_VEC = re.compile(r"\((?P<at>[A-Za-z_]\w*)\)\((?P<pt>[A-Za-z_]\w*)\)\((?P<p>\w+)\)\Z")
R41_ARG_INT = re.compile(r"\(int\)\((?P<p>\w+)\)\Z")


def split_top_commas(s):
    out, depth, cur = [], 0, 0
    for i, ch in enumerate(s):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif ch == "," and depth == 0:
            out.append(s[cur:i].strip())
            cur = i + 1
    out.append(s[cur:].strip())
    return out


def r41_table(cfg, work_dir):
    """builtin name -> (macro name, result type, [(spelled casts outermost first, parameter type, parameter name)], prototype)."""
    with tempfile.TemporaryDirectory(prefix="r41_probe_") as pd:
        probe = Path(pd) / "r41-probe.c"
        probe.write_text("")
        cmd = clang_command(cfg, cfg["profile_order"][0], probe, False)
        cmd = [c for c in cmd if c != "-fsyntax-only"]
        cmd[-1:-1] = ["-E", "-dM"]
        p = subprocess.run(cmd, capture_output=True, text=True, env=clang_env())
    if p.returncode != 0:
        raise Reject("PARSE", "clang -E -dM failed for R41: " + p.stderr[:300])
    tab, seen = {}, {}
    for name, (params, body) in parse_macro_defs(p.stdout).items():
        m = R41_BODY.match(body)
        if not m or not re.fullmatch(r"_mm\d*_\w+", name):
            continue
        args = split_top_commas(m.group("args"))
        spec, ok = [], len(args) == len(params)
        for a, par in zip(args, params):
            mv, mi = R41_ARG_VEC.match(a), R41_ARG_INT.match(a)
            if mv and mv.group("p") == par:
                spec.append(([mv.group("at"), mv.group("pt")], mv.group("pt"), par))
            elif mi and mi.group("p") == par:
                spec.append((["int"], "int", par))
            else:
                ok = False
        if not ok:
            continue
        b = m.group("b")
        seen.setdefault(b, []).append(name)
        proto = f"{m.group('rt')} {name}(" + ", ".join(f"{s[1]} {s[2]}" for s in spec) + ");"
        tab[b] = (name, m.group("rt"), spec, proto)
    return {b: v for b, v in tab.items() if len(seen[b]) == 1}


def r41(cfg, text, ast, main_file, work_dir):
    """One pass: folds the innermost matching sites. Returns (text, log); the caller repeats until the log is empty.
    A builtin call that does not match its macro's pattern exactly is left alone."""
    if "__builtin_ia32_" not in text:
        return text, []
    table = r41_table(cfg, work_dir)
    declared = {d.get("name") for d in kids(ast) if d.get("kind") == "FunctionDecl"}
    low = Lowerer(text, main_file)
    sites = []

    def peel(n, casts):
        for t in casts:
            while n.get("kind") == "ImplicitCastExpr":
                n = kids(n)[0]
            if n.get("kind") != "CStyleCastExpr" or n.get("type", {}).get("qualType") != t:
                return None
            n = kids(n)[0]
        while n.get("kind") == "ImplicitCastExpr":
            n = kids(n)[0]
        return kids(n)[0] if n.get("kind") == "ParenExpr" else None

    def visit(n, top):
        if n.get("kind") == "ParenExpr" and len(kids(n)) == 1:
            c = kids(n)[0]
            if c.get("kind") == "CStyleCastExpr" and kids(c) and kids(c)[0].get("kind") == "CallExpr":
                call = kids(c)[0]
                ent = table.get(callee_name(call) or "")
                xs = kids(call)[1:]
                if ent and c.get("type", {}).get("qualType") == ent[1] and len(xs) == len(ent[2]):
                    subs = [peel(a, sp[0]) for a, sp in zip(xs, ent[2])]
                    if all(s is not None for s in subs):
                        sites.append((n, ent, subs, top))
        for ch in kids(n):
            visit(ch, top)

    for d in top_decls(ast, main_file):
        visit(d, d)
    spans = [(low.span(n), n, ent, subs, top) for n, ent, subs, top in sites]
    protos = {}
    for (s, e), n, ent, subs, top in spans:
        if any(o is not n and s <= os_ and oe <= e for (os_, oe), o, *_ in spans):
            continue
        low.fn = top.get("name") if top.get("kind") == "FunctionDecl" else None
        low.edit(s, e, f"{ent[0]}({', '.join(low.src(x) for x in subs)})", "R41", n)
        if ent[0] not in declared:
            protos.setdefault(ent[0], (low.span(top)[0], ent[3], top))
    for name, (ts, proto, top) in protos.items():
        low.edit(ts, ts, proto + "\n", "R41", top, original="")
    return low.apply(), low.log


CONTROL_KINDS = frozenset(["IfStmt", "WhileStmt", "DoStmt", "ForStmt", "SwitchStmt", "CaseStmt", "DefaultStmt",
                           "LabelStmt", "AttributedStmt"])
COND_KINDS = frozenset(["ConditionalOperator", "BinaryConditionalOperator", "UnaryExprOrTypeTraitExpr",
                        "GenericSelectionExpr"])
TEMP_TYPE = re.compile(r"[A-Za-z_]\w*(?: [A-Za-z_]\w*)*\Z")


class LCall:
    """A call as the source text shows it: a function call, or the invocation of a function-like
    macro (clang expands macro intrinsics such as _mm256_cmp_ps into builtin calls)."""

    def __init__(self, node, name, macro, start, end, args, vec_res, params):
        self.node, self.name, self.macro, self.start, self.end = node, name, macro, start, end
        self.args, self.vec_res, self.params = args, vec_res, params   # args: [(kind, variable name)]
        self.vec = vec_res or any(a[0] != "non" for a in args)
        self.parent, self.kids, self.bad, self.tmp, self.lparent = None, [], False, None, None
        self.seen, self.pending, self.nested_root = {}, {}, False
        self.plain = False   # macro invocation whose expansion is a side-effect-free expression without calls


class StmtInfo:
    def __init__(self):
        self.all, self.top, self.assigns, self.reasons = [], [], [], []
        self.locals = set()   # variables declared inside the statement expression of a macro (R29, NEON immediates)


class VecCalls:
    """Shared machinery of R29 / R30: the logical calls of one statement, with nesting,
    by-value vector arguments, the evaluation-path flag and the purity of the callees."""

    def __init__(self, cfg, text, ast, main_file, macros):
        self.cfg, self.text, self.main_file, self.macros = cfg, text, main_file, macros
        self.low = Lowerer(text, main_file)
        self.sysd = system_dirs(cfg)
        self.pure_rx = re.compile(cfg["pure_regex"])
        self.pure_extra = frozenset(cfg.get("pure_extra", ()))
        self.heap_rx = re.compile(cfg["heap_write_regex"])
        self.fdecls = {d["id"]: d for d in kids(ast) if d.get("kind") == "FunctionDecl"}
        self.defs = {}
        for d in kids(ast):
            if d.get("kind") == "FunctionDecl" and has_body(d) and d["name"] not in R33_DROP[0]:
                self.defs.setdefault(d["name"], d)
        self.memo = {}

    # ---- purity ----------------------------------------------------------------------
    def call_kind(self, name, stack=()):
        """'pure' (no writes, no state change; reads allowed), 'store' (heap writer) or 'unknown'/'impure'."""
        if name is None:
            return "unknown"
        if name in self.memo:
            return self.memo[name]
        d = self.defs.get(name)
        user = d is not None and not any((node_file(d) or "").startswith(s) for s in self.sysd)
        if self.heap_rx.match(name):
            r = "store"
        elif user:
            r = "unknown" if name in stack else self.body_kind(d, stack + (name,))
        elif self.pure_rx.match(name) or (d is None and name in self.pure_extra):
            r = "pure"
        else:
            r = "unknown"
        self.memo[name] = r
        return r

    def body_kind(self, d, stack):
        body = [c for c in kids(d) if c.get("kind") == "CompoundStmt"][0]
        local = {p["id"] for p in kids(d) if p.get("kind") == "ParmVarDecl"}
        ok = [True]

        def decls(n):
            if n.get("kind") == "VarDecl":
                if n.get("storageClass") in ("static", "extern") or n.get("tls"):
                    ok[0] = False
                local.add(n["id"])
            for c in kids(n):
                decls(c)

        def local_lv(e):
            e = strip(e)
            k = e.get("kind")
            if k == "DeclRefExpr":
                return e.get("referencedDecl", {}).get("id") in local
            if k == "MemberExpr":
                return not e.get("isArrow") and local_lv(kids(e)[0])
            if k == "ArraySubscriptExpr":
                base = kids(e)[0]
                return "[" in strip(base).get("type", {}).get("qualType", "") and local_lv(base)
            return False

        def walk(n):
            if not ok[0]:
                return
            k, op = n.get("kind"), n.get("opcode")
            if k in ("GCCAsmStmt", "MSAsmStmt", "AtomicExpr", "StmtExpr"):
                ok[0] = False
                return
            if k == "CallExpr" and callee_name(n) != "__assert_fail" and self.call_kind(callee_name(n), stack) != "pure":
                ok[0] = False
                return
            if k == "CompoundAssignOperator" or (k == "UnaryOperator" and op in ("++", "--")) or \
                    (k == "BinaryOperator" and op == "="):
                if not local_lv(kids(n)[0]):
                    ok[0] = False
                    return
            if k in ("DeclRefExpr", "MemberExpr", "ArraySubscriptExpr") and \
                    "volatile" in n.get("type", {}).get("qualType", ""):
                ok[0] = False
                return
            for c in kids(n):
                walk(c)

        decls(body)
        walk(body)
        return "pure" if ok[0] else "unknown"

    # ---- positions ---------------------------------------------------------------------
    def edge_begin(self, loc):
        if self.low.plain(loc):
            return loc["offset"]
        if self.low.argtoken(loc):
            return loc["spellingLoc"]["offset"]
        return None

    def stmt_start(self, c):
        b = c.get("range", {}).get("begin")
        s = self.edge_begin(b)
        if s is None:
            s = self.low.macro_body(b)
        if s is None:
            raise Reject("SHAPE", "statement does not start in the main file's own text", c)
        return s

    def find_semi(self, start, node):
        t, i, depth = self.text, start, 0
        while i < len(t):
            c = t[i]
            if c in "\"'":
                q = c
                i += 1
                while t[i] != q:
                    i += 2 if t[i] == "\\" else 1
            elif t.startswith("/*", i):
                i = t.index("*/", i) + 1
            elif t.startswith("//", i):
                i = t.index("\n", i)
            elif c in "([{":
                depth += 1
            elif c in ")]}":
                depth -= 1
            elif c == ";" and depth == 0:
                return i
            i += 1
        raise Reject("SHAPE", "could not find ';' terminating the statement", node)

    # ---- logical calls -------------------------------------------------------------------
    def call_vec(self, n):
        return is_vec(self.cfg, n.get("type")) or any(is_vec(self.cfg, a.get("type")) for a in kids(n)[1:])

    def make_nested(self, n, st, parent):
        """R46: the root node of a function-like macro written inside the arguments of another
        macro. Its text span is located in the enclosing macro invocation by name and order, and
        verified against the main-file tokens of its arguments; None if it cannot be resolved."""
        low, text = self.low, self.text
        name = low.define_name_at(n["range"]["begin"])
        anc = parent
        while anc is not None and not anc.macro:
            anc = anc.parent
        if name is None or name not in self.macros or anc is None:
            return None
        k = anc.seen.get(name, 0)
        occ = []
        for m in re.finditer(r"(?<![\w$])" + re.escape(name) + r"\s*\(", text[anc.start:anc.end]):
            q = anc.start + m.start()
            if q > anc.start:
                occ.append((q, anc.start + m.end() - 1))
        if k >= len(occ):
            if name == anc.name:
                return None
            st.reasons.append(f"function-like macro {name} nested in the arguments of macro {anc.name}: its expansion could not be located")
            return None
        anc.seen[name] = k + 1
        q, par = occ[k]
        _, close = low.paren_args(par)
        offs = []

        def gather(x):
            xb = x.get("range", {}).get("begin")
            if low.argtoken(xb):
                offs.append(xb["spellingLoc"]["offset"])
            for c in kids(x):
                gather(c)
        gather(n)
        if any(not (q <= o < close + 1) for o in offs):
            st.reasons.append(f"function-like macro {name} nested in the arguments of macro {anc.name}: its expansion could not be located")
            return None
        lc = self.make_macro(n, q, st)
        if lc is not None:
            lc.nested_root = True
            a = anc
            while a is not None:
                if a.macro and name in a.pending:
                    a.pending[name] -= 1
                a = a.parent
        return lc

    def make_call(self, n, st, parent=None):
        b = n.get("range", {}).get("begin")
        mb = self.low.macro_body(b)
        if mb is not None:
            return self.make_macro(n, mb, st)
        if self.low.nested_body(b):
            return self.make_nested(n, st, parent)
        if n.get("kind") != "CallExpr":
            return None
        vec = self.call_vec(n)
        name, s, text = callee_name(n), self.edge_begin(b), self.text
        m = re.match(re.escape(name) + r"\s*\(", text[s:]) if name and s is not None else None
        if not m:
            if vec:
                st.reasons.append("call with vector operands that is not written as `name(args)`")
            return None
        spans, close = self.low.paren_args(s + m.end() - 1)
        argn = kids(n)[1:]
        if len(spans) != len(argn):
            if vec:
                st.reasons.append(f"cannot match the arguments of {name}")
            return None
        args, ids = [], []
        for a in argn:
            if is_vec(self.cfg, a.get("type")):
                r = _var_ref(a)
                args.append(("var", r["referencedDecl"]["name"]) if r else ("vec", None))
                ids.append(r["referencedDecl"]["id"] if r else None)
            else:
                args.append(("non", None))
                ids.append(None)
        lc = LCall(n, name, False, s, close + 1, args, is_vec(self.cfg, n.get("type")), None)
        lc.spans, lc.argids = spans, ids
        return lc

    def make_macro(self, n, off, st):
        text, low = self.text, self.low
        m = re.match(r"[A-Za-z_]\w*", text[off:])
        name = m.group(0) if m else None
        j = off + (m.end() if m else 0)
        while j < len(text) and text[j].isspace():
            j += 1
        if not (name in self.macros and j < len(text) and text[j] == "("):
            def hidden(x):
                return (x.get("kind") == "CallExpr" and self.call_vec(x)) or any(hidden(c) for c in kids(x))
            if hidden(n):
                st.reasons.append(f"vector call hidden in the macro {name}")
            return None
        spans, close = low.paren_args(j)
        toks = c_tokens(text[off:close + 1])
        pending = {}
        for i in range(1, len(toks) - 1):
            t = toks[i]
            if toks[i + 1] == "(" and re.match(r"[A-Za-z_]", t) and t in self.macros and \
                    re.search(r"[A-Za-z_]\w*\s*\(", self.macros[t][1]):
                pending[t] = pending.get(t, 0) + 1
        pts = []

        def gather(x):
            xb = x.get("range", {}).get("begin")
            if low.argtoken(xb):
                pts.append((xb["spellingLoc"]["offset"], x))
            for c in kids(x):
                gather(c)
        gather(n)
        args, ids = [], []
        for s_, e_ in spans:
            inside = [x for off_, x in pts if s_ <= off_ < e_ and is_vec(self.cfg, x.get("type"))]
            txt = text[s_:e_].strip()
            if not inside:
                args.append(("non", None))
                ids.append(None)
            elif re.fullmatch(r"[A-Za-z_]\w*", txt) and any(
                    x.get("kind") == "DeclRefExpr" and x["referencedDecl"].get("name") == txt
                    and x["referencedDecl"].get("kind") in ("VarDecl", "ParmVarDecl") for x in inside):
                args.append(("var", txt))
                ids.append(next(x["referencedDecl"]["id"] for x in inside if x.get("kind") == "DeclRefExpr"
                                and x["referencedDecl"].get("name") == txt))
            else:
                args.append(("vec", None))
                ids.append(None)
        params = self.macros[name][0]
        if len(params) != len(spans):
            params = None
        lc = LCall(n, name, True, off, close + 1, args, is_vec(self.cfg, n.get("type")), params)
        lc.spans, lc.argids = spans, ids
        lc.seen, lc.pending, lc.nested_root = {}, pending, False

        def effect_free(x):
            if x.get("kind") in ("CallExpr", "StmtExpr", "CompoundAssignOperator", "CXXOperatorCallExpr") or \
                    (x.get("kind") == "BinaryOperator" and x.get("opcode") == "=") or \
                    (x.get("kind") == "UnaryOperator" and x.get("opcode") in ("++", "--")):
                return False
            return all(effect_free(c) for c in kids(x))
        lc.plain = not lc.vec and effect_free(n)
        return lc

    def walk(self, n, parent, bad, in_macro, st):
        k, op = n.get("kind"), n.get("opcode")
        if k == "CompoundStmt" and not in_macro:
            return
        lc = None if in_macro else self.make_call(n, st, parent)
        if k == "StmtExpr":
            ext = in_macro and parent is not None and parent.macro
            if not ext and (lc is None or not lc.macro):
                st.reasons.append("statement expression")
                return

            def declared(x):
                if x.get("kind") == "VarDecl":
                    st.locals.add(x["id"])
                for c in kids(x):
                    declared(c)
            declared(n)
        if lc is not None:
            lc.parent, lc.bad = parent, bad
            (parent.kids if parent else st.top).append(lc)
            st.all.append(lc)
        cur = lc if lc is not None else parent
        if k == "CompoundAssignOperator" or (k == "UnaryOperator" and op in ("++", "--")) or \
                (k == "BinaryOperator" and op == "="):
            tgt = _var_ref(kids(n)[0]) if kids(n) else None
            if not (tgt and tgt["referencedDecl"]["id"] in st.locals):
                st.assigns.append(n)
        nb = bad or k in COND_KINDS or (k == "BinaryOperator" and op in ("&&", "||", ","))
        inside = in_macro or (lc is not None and lc.macro)
        nested = in_macro == "nested" or (lc is not None and lc.nested_root)
        for c in kids(n):
            cb = c.get("range", {}).get("begin")
            if nested:
                c_in = "nested" if self.low.nested_body(cb) else False
            else:
                c_in = inside and self.low.macro_body(cb) is not None
            self.walk(c, cur, nb, c_in, st)
        if lc is not None and lc.macro and getattr(lc, "pending", None) and not in_macro:
            for t, v in lc.pending.items():
                if v > 0:
                    st.reasons.append(f"function-like macro {t} used inside the arguments of macro {lc.name}"
                                      " (its expansion could not be located)")
                    break

    def analyze(self, c):
        st = StmtInfo()
        if c.get("kind") == "DeclStmt":
            roots = [x for d in kids(c) if d.get("kind") == "VarDecl" for x in kids(d)]
        else:
            roots = [c]
        for r in roots:
            self.walk(r, None, False, False, st)
        return st

    def reject_reasons(self, rule, st, c):
        """Unsupported constructs only matter in a statement that has a vector-involved call."""
        if st.reasons and (any(lc.vec for lc in st.all) or any(not r.startswith("statement expression") for r in st.reasons)):
            raise Reject(rule, st.reasons[0], c)


def _single_declarator(c):
    vds = [d for d in kids(c) if d.get("kind") == "VarDecl"]
    return len(vds) == 1 and len(kids(c)) == 1 and bool(kids(vds[0])) and vds[0].get("storageClass") not in ("static", "extern")


def _compound_children(ast, main_file, fn):
    for f in top_decls(ast, main_file):
        if f.get("kind") == "FunctionDecl" and has_body(f) and f.get("name") not in R33_DROP[0]:
            for c in kids(f):
                if c.get("kind") == "CompoundStmt":
                    fn(f, c)


def r29(cfg, text, ast, main_file, macros):
    """R29: in a statement that is a direct child of a compound statement, a call that is a
    by-value-vector call (vector result or vector argument) nested in the arguments of another
    call is lifted, depth-first left to right, into `const T qcpv_hN = call;` declared just
    before the statement. Conditions (else the statement is rejected): the lifted call is a
    known-pure callee (no memory write, no state change; reads are fine); no `?:`, `&&`, `||`,
    comma or sizeof on the path to it; the statement is a declaration of one variable, an
    expression statement or a return; the statement has no assignment or increment other than a
    top-level `x = ...`, and at most one call that is not known-pure, which must be outermost
    (a memory-writing call stays at the outermost level, its arguments are evaluated before it)."""
    vc = VecCalls(cfg, text, ast, main_file, macros)
    low = vc.low

    def process(c):
        st = vc.analyze(c)
        nested = [lc for lc in st.all if lc.vec and lc.parent is not None]
        if not nested:
            return
        vc.reject_reasons("R29", st, c)
        k = c.get("kind")
        if k in CONTROL_KINDS:
            raise Reject("R29", f"nested vector call in the condition, header or unbraced body of a {k}", c)
        if k == "DeclStmt" and not _single_declarator(c):
            raise Reject("R29", "declaration statement is not a single non-static declarator with an initialiser", c)
        for lc in nested:
            if lc.bad:
                raise Reject("R29", f"nested call {lc.name} is under ?:, &&, ||, comma or sizeof", c)
            if vc.call_kind(lc.name) != "pure":
                raise Reject("R29", f"nested call {lc.name} is not a known-pure callee", c)
        assigns = list(st.assigns)
        e = strip(c)
        if k != "DeclStmt" and e.get("kind") == "BinaryOperator" and e.get("opcode") == "=":
            if _var_ref(kids(e)[0]):
                assigns = [a for a in assigns if a is not e]
            elif cfg.get("enable_r57", True) and r57_store_target(kids(e)[0]):
                # R57: the store `*E = rhs;` whose target is an effect-free dereference; the only assignment is this one.
                inside = _subtree_ids(kids(e)[0])
                if any(id(lc.node) in inside for lc in st.all):
                    raise Reject("R57", "the address of the store `*E = ...` contains a call", c)
                assigns = [a for a in assigns if a is not e]
        if assigns:
            raise Reject("R29", "the statement has an assignment or increment besides a top-level `x = ...`", c)
        impure = [lc for lc in st.all if not lc.plain and vc.call_kind(lc.name) != "pure"]
        if len(impure) > 1 or (impure and impure[0].parent is not None):
            raise Reject("R29", "the statement has a call that is not known-pure besides an outermost one", c)
        order = []

        def post(lc):
            for x in sorted(lc.kids, key=lambda y: y.start):
                post(x)
            if lc.parent is not None and lc.vec:
                order.append(lc)
        for t in sorted(st.top, key=lambda y: y.start):
            post(t)
        for lc in order:
            a = lc.parent
            while a is not None and a not in order:
                a = a.parent
            lc.lparent = a
            while True:
                low.temp_counter += 1
                lc.tmp = f"qcpv_h{low.temp_counter}"
                if lc.tmp not in low.idents:
                    low.idents.add(lc.tmp)
                    break
        start = vc.stmt_start(c)
        ind = low.indent_at(start)
        decls = []
        for lc in order:
            ty = re.sub(r"^(?:const\s+|volatile\s+)+", "", lc.node.get("type", {}).get("qualType", "")).strip()
            if not TEMP_TYPE.match(ty) or "volatile" in ty:
                raise Reject("R29", f"type spelling {ty!r} of nested call {lc.name} is not supported", c)
            out, cur = [], lc.start
            for x in sorted((y for y in order if y.lparent is lc), key=lambda y: y.start):
                out.append(text[cur:x.start])
                out.append(x.tmp)
                cur = x.end
            out.append(text[cur:lc.end])
            decls.append(f"const {ty} {lc.tmp} = {''.join(out)};\n{ind}")
        low.edit(start, start, "".join(decls), "R29", c, original="")
        for lc in order:
            if lc.lparent is None:
                low.edit(lc.start, lc.end, lc.tmp, "R29", lc.node)

    def fn(f, comp):
        low.fn = f["name"]

        def visit(n):
            if n.get("kind") == "CompoundStmt":
                if low.macro_body(n.get("range", {}).get("begin")) is not None:
                    return
                for c in kids(n):
                    process(c)
            for c in kids(n):
                visit(c)
        visit(comp)
    _compound_children(ast, main_file, fn)
    return low.apply(), low.log


def r30(cfg, text, ast, main_file, macros):
    """R30 (generalises R22): a call that has by-value vector variables as arguments gets
    `/*@ where <param>=&<variable>, ... */` just before the `;` of its statement (parameter names
    from the callee's declaration, or the macro's parameter list). One such call per statement,
    a direct child of a compound statement; every vector argument must be a plain variable.
    Comment-only: the C token sequence must stay the same (checked)."""
    vc = VecCalls(cfg, text, ast, main_file, macros)
    low = vc.low

    def names(lc):
        if lc.macro:
            if lc.params is None:
                raise Reject("R30", f"macro {lc.name}: parameter list unavailable or variadic", lc.node)
            return lc.params
        ref = strip(kids(lc.node)[0])
        d = vc.fdecls.get(ref.get("referencedDecl", {}).get("id"))
        if d is None:
            raise Reject("R30", f"declaration of {lc.name} not found", lc.node)
        lists = [[p.get("name") for p in kids(x) if p.get("kind") == "ParmVarDecl"]
                 for x in [d] + [y for y in vc.fdecls.values() if y.get("name") == lc.name]]
        for ps in lists:
            if len(ps) == len(lc.args) and all(ps[i] for i, a in enumerate(lc.args) if a[0] != "non"):
                return ps
        raise Reject("R30", f"parameter names of {lc.name} unavailable", lc.node)

    def process(c):
        st = vc.analyze(c)
        needs = [lc for lc in st.all if any(a[0] != "non" for a in lc.args)]
        if not needs:
            return
        vc.reject_reasons("R30", st, c)
        k = c.get("kind")
        if k in CONTROL_KINDS:
            raise Reject("R30", f"call with a by-value vector argument in the condition, header or unbraced body of a {k}", c)
        if len(needs) > 1:
            raise Reject("R30", "several calls with by-value vector arguments in one statement", c)
        if k == "DeclStmt" and len([d for d in kids(c) if d.get("kind") == "VarDecl"]) != 1:
            raise Reject("R30", "declaration statement with several declarators", c)
        lc = needs[0]
        binds = []
        for (kind, var), p in zip(lc.args, names(lc)):
            if kind == "non":
                continue
            if kind == "vec":
                raise Reject("R30", f"a vector argument of {lc.name} is not a plain variable", c)
            binds.append(f"{p}=&{var}")
        start = vc.stmt_start(c)
        semi = vc.find_semi(start, c)
        m = re.search(r"/\*@\s*where\b(?:[^*]|\*(?!/))*\*/\s*\Z", text[start:semi])
        want = "@where" + ",".join(binds)
        if m:
            if re.sub(r"\s+", "", m.group(0)[2:m.group(0).rindex("*/")]) != want:
                raise Reject("R30", "the statement already carries a different where annotation", c)
            return
        low.edit(semi, semi, "\n" + low.indent_at(start) + "/*@ where " + ", ".join(binds) + " */", "R30", c, original="")

    def fn(f, comp):
        low.fn = f["name"]

        def visit(n):
            if n.get("kind") == "CompoundStmt":
                for c in kids(n):
                    process(c)
            for c in kids(n):
                visit(c)
        visit(comp)
    _compound_children(ast, main_file, fn)
    out = low.apply()
    if c_tokens(out) != c_tokens(text):
        raise Reject("INTERNAL", "R30 changed the C token sequence")
    return out, low.log


def _non_call_refs(n, out):
    """Functions referred to other than as the direct callee of a call (address taken,
    stored, passed, or named by an alias/cleanup attribute)."""
    k = n.get("kind")
    if k == "CallExpr":
        ch = kids(n)
        if strip(ch[0]).get("kind") != "DeclRefExpr":
            _non_call_refs(ch[0], out)
        for c in ch[1:]:
            _non_call_refs(c, out)
        return out
    if k == "DeclRefExpr" and n.get("referencedDecl", {}).get("kind") == "FunctionDecl":
        out.add(n["referencedDecl"]["name"])
    elif k == "AliasAttr" and n.get("aliasee"):
        out.add(n["aliasee"])
    elif k == "CleanupAttr" and n.get("cleanup_function", {}).get("name"):
        out.add(n["cleanup_function"]["name"])
    for c in kids(n):
        _non_call_refs(c, out)
    return out


def r25(text, ast, main_file, entry):
    """R25: keep only the call graph of `entry`. A function defined in the unit is deleted
    (with its prototypes) unless it is the entry, is reachable from the entry through calls,
    or is a root that may run or be reached without a call from the entry: it carries a
    pinning attribute (constructor, destructor, used, retain, weak, weakref, alias, ifunc,
    asm label), its address is taken or named by an alias/cleanup attribute anywhere in the
    unit, or a non-function top-level declaration refers to it. Retained functions are
    recorded with their reason. Returns (text, log, retained)."""
    low = Lowerer(text, main_file)
    tops = [d for d in top_decls(ast, main_file) if d.get("kind") == "FunctionDecl" and not d.get("isImplicit")]
    by_name = {}
    for d in tops:
        by_name.setdefault(d["name"], []).append(d)
    defs = {n: [d for d in ds if has_body(d)] for n, ds in by_name.items()}
    defs = {n: ds for n, ds in defs.items() if ds}
    if entry not in defs:
        raise Reject("R25", f"entry function {entry} is not defined in the input file")
    why = {entry: ["entry"]}
    for n, ds in by_name.items():
        if n not in defs or n == entry:
            continue
        attrs = sorted({c["kind"][:-4].lower() for d in ds for c in kids(d) if PINNING_ATTR.match(c.get("kind", ""))})
        if attrs:
            why.setdefault(n, []).append("attribute: " + ", ".join(attrs))
    taken = set()
    for d in kids(ast):
        if d.get("isImplicit") or node_file(d) != main_file:
            continue
        if d.get("kind") == "FunctionDecl":
            _non_call_refs(d, taken)
        else:
            for r in fn_refs(d, set()):
                taken.add(r)
    for n in sorted(taken):
        if n in defs and n != entry:
            why.setdefault(n, []).append("address taken or referenced outside a call")
    kept, todo = set(why), list(why)
    while todo:
        n = todo.pop()
        for m in sorted(fn_refs({"inner": defs[n]}, set()) - {n}):
            if m in defs and m not in kept:
                kept.add(m)
                why.setdefault(m, []).append("called from " + n)
                todo.append(m)
            elif m in defs:
                why.setdefault(m, []).append("called from " + n)
    retained = [{"function": n, "rule": "R25", "reason": "; ".join(why[n])} for n in sorted(kept)]
    dead = sorted(n for n in defs if n not in kept)
    for name in dead:
        for d in by_name[name]:
            s, e = low.span(d, "unreachable function")
            if not has_body(d):
                m = re.match(r"\s*;", low.text[e:])
                if m:
                    e += m.end()
            low.fn = name
            low.edit(s, e, "", "R25", d)
    return low.apply(), low.log, retained


XC_ISAS = ("x86", "neon")
XC_OUT_PREFIX = "qcpo_"
XC_COPY_PREFIX = "qcp_copy_"
XC_READ_PREFIX = "qcpp_"
XC_RET = "qcp_r"

# R47: the lane type of a vector class -> (tag, array family, lanes). NEON: from the type name; x86: only the
# float/double registers (an integer register __m128i/__m256i/__m512i has no lane type in its C type: rejected).
# Float lanes are bit lanes (QCP-001), so f32 -> UIntArray, f64 -> UInt64Array.
R47_FAMILY = {"u8": "UChar", "s8": "Char", "u16": "UShort", "s16": "Short", "u32": "UInt", "s32": "Int",
              "u64": "UInt64", "s64": "Int64", "f32": "UInt", "f64": "UInt64"}
R47_X86 = {"__m128": ("f32", 4), "__m256": ("f32", 8), "__m512": ("f32", 16),
           "__m128d": ("f64", 2), "__m256d": ("f64", 4), "__m512d": ("f64", 8)}
R47_NEON = re.compile(r"(u?int|float)(8|16|32|64)x(\d+)_t")
# statement shapes through which a first read may be found: nothing but these between the read and the statement
R47_PATH = frozenset(["ImplicitCastExpr", "ParenExpr", "CallExpr", "DeclStmt", "VarDecl", "ReturnStmt", "ExprWithCleanups"])
R47_STMT = frozenset(["DeclStmt", "ReturnStmt", "CallExpr", "BinaryOperator", "ExprWithCleanups"])


def r47_lane(cls):
    """(tag, family, lanes) of a vector class name, or None."""
    if cls in R47_X86:
        el, n = R47_X86[cls]
    else:
        m = R47_NEON.fullmatch(cls)
        if not m:
            return None
        el = {"int": "s", "uint": "u", "float": "f"}[m.group(1)] + m.group(2)
        n = int(m.group(3))
    if el not in R47_FAMILY:
        return None
    return f"{el}x{n}", R47_FAMILY[el], n


def r47_contract(fam, n):
    return (f"{fam}Array::undef_full(qcp_r->s, {n})",
            f"exists (V : list Z), Zlength(V) == {n} && {fam}Array::full(qcp_r@pre->s, {n}, V)")
XC_FORBIDDEN_VEC_KINDS = frozenset([
    "ConditionalOperator", "BinaryConditionalOperator", "CompoundLiteralExpr", "InitListExpr", "CStyleCastExpr",
    "UnaryOperator", "BinaryOperator", "CompoundAssignOperator", "ArraySubscriptExpr", "MemberExpr",
    "ExtVectorElementExpr", "VAArgExpr", "StmtExpr", "ImplicitValueInitExpr", "GenericSelectionExpr"])


def _strip_cv(q):
    q = re.sub(r"^(?:(?:const|volatile)\s+)+", "", q.strip()).strip()
    return re.sub(r"^(?:struct|union)\s+", "", q)


class XC:
    """X-C (v1.10, x86): out-parameter form for by-value vector values.

    R31  a by-value-returning vector call `T v = f(a, b, imm);` -> `T v; qcpo_f(&v, &a, &b, imm);`;
         `v = f(...)` -> `qcpo_f(&v, ...)` (v not mentioned in the call) or `{ T t; qcpo_f(&t, ...);
         qcp_copy_T(&v, &t); }`; a call with a non-vector result (store, extract, movemask) stays an
         expression with `&v` for each vector variable; a callee that has no body in the unit is renamed
         qcpo_<name>, a callee defined in the unit (R24) keeps its name.
    R32  vector copy `T d = s;` / `d = s;` -> `T d; qcp_copy_T(&d, &s);` / `qcp_copy_T(&d, &s);`.
    R24  every function defined in the unit that takes a by-value vector parameter or returns a vector:
         parameter -> `const T *qcpp_x` (reads `(*qcpp_x)`, call-site arguments `&var`), result -> a first
         parameter `T *qcp_r`, `return e;` -> `{ <e into *qcp_r>; return; }`."""

    def __init__(self, cfg, text, ast, main_file, macros, entry=None):
        self.cfg, self.text, self.ast, self.main_file = cfg, text, ast, main_file
        self.drop = r33_plan(cfg, ast, main_file, entry) if R33_DROP[0] else {}
        if set(self.drop) != set(R33_DROP[0]):
            raise Reject("INTERNAL", "R33: the set of dropped wrappers changed between the plan and X-C")
        self.vc = VecCalls(cfg, text, ast, main_file, macros)
        self.low = self.vc.low
        self.rx = re.compile(cfg["vector_type_regex"])
        self.typedefs = {d["name"]: d.get("type", {}).get("qualType", "")
                         for d in kids(ast) if d.get("kind") == "TypedefDecl"}
        self.conv, self.vparams, self.ops, self.copies = {}, {}, {}, set()
        self.handled, self.consumed, self.full, self.converted = set(), set(), [], []
        self.ptrform = set()       # ids of the `&var` argument nodes of pointer-form vector callees (R38)
        self.cur = None            # (function name, converted?, vector return?)
        self.cur_params = {}
        self.vindet = {}           # R47: op name -> record
        self.r47_plan = {}         # R47: declaration id -> (op name, variable name)
        self.idents = self.low.idents

    # ---- types -----------------------------------------------------------------------------
    def vclass(self, q):
        q = _strip_cv(q)
        for _ in range(8):
            if self.rx.match(q):
                return q
            t = self.typedefs.get(q)
            if t is None:
                return None
            q = _strip_cv(t)
        return None

    def cls(self, t, node=None):
        c = self.vclass((t or {}).get("qualType", ""))
        if c is None:
            raise Reject("TYPE", f"vector type {(t or {}).get('qualType')!r} is not a (typedef of a) name of the "
                                 "ISA's vector vocabulary", node)
        return c

    def spell(self, t, node=None):
        q = (t or {}).get("qualType", "")
        if "volatile" in q:
            raise Reject("R31", f"volatile vector type {q!r}", node)
        q = re.sub(r"^(?:const\s+)+", "", q.strip()).strip()
        if not TEMP_TYPE.match(q):
            raise Reject("R31", f"type spelling {q!r} is not supported", node)
        return q

    def ret_spelling(self, d):
        m = re.match(r"(.*?)\s*\(", d.get("type", {}).get("qualType", ""))
        return m.group(1).strip() if m else ""

    # ---- helpers ---------------------------------------------------------------------------
    def tmp_name(self):
        return self.low.fresh()

    def ref_span(self, n, node=None):
        b = n.get("range", {}).get("begin")
        if self.low.plain(b):
            return (b["offset"], b["offset"] + b["tokLen"])
        if self.low.argtoken(b):
            s = b["spellingLoc"]
            return (s["offset"], s["offset"] + s["tokLen"])
        raise Reject("R24", "reference to a vector parameter inside a macro body or another file", node or n)

    def plain_var(self, a):
        """The variable a vector argument names, through lvalue-to-rvalue conversions only."""
        while a.get("kind") in ("ImplicitCastExpr", "ParenExpr"):
            if a["kind"] == "ImplicitCastExpr" and a.get("castKind") not in ("LValueToRValue", "NoOp"):
                return None
            a = kids(a)[0]
        if a.get("kind") == "DeclRefExpr" and a.get("referencedDecl", {}).get("kind") in ("VarDecl", "ParmVarDecl"):
            return a
        return None

    def ptr(self, vid, name):
        return self.vparams.get(vid) or "&" + name

    def refs_in(self, n, vid):
        if n.get("kind") == "DeclRefExpr" and n.get("referencedDecl", {}).get("id") == vid:
            return True
        return any(self.refs_in(c, vid) for c in kids(n))

    def record_mentioned(self, rec):
        """A record with a vector field matters only if some declaration of the unit (other than the record itself,
        the typedefs naming it and the wrappers R33 drops) mentions the record's type; an anonymous record always
        counts."""
        tag = rec.get("name")
        if not tag:
            return True
        names, grew = {tag}, True
        tds = [d for d in top_decls(self.ast, self.main_file) if d.get("kind") == "TypedefDecl"]
        mine = set()
        while grew:
            grew = False
            for d in tds:
                if d["id"] not in mine and any(re.search(r"\b" + re.escape(n) + r"\b", d.get("type", {}).get("qualType", ""))
                                               for n in names):
                    mine.add(d["id"])
                    names.add(d["name"])
                    grew = True
        rx = re.compile(r"\b(?:" + "|".join(re.escape(n) for n in sorted(names)) + r")\b")
        for d in top_decls(self.ast, self.main_file):
            if d["id"] == rec["id"] or d["id"] in mine or (d.get("kind") == "FunctionDecl" and d.get("name") in self.drop):
                continue
            if d.get("kind") == "RecordDecl" and any(
                    f.get("kind") == "FieldDecl" and rx.search(f.get("type", {}).get("qualType", "")) for f in kids(d)):
                return True
            if rx.search(json.dumps(d)):
                return True
        return False

    # ---- collection of the R24 functions -----------------------------------------------------------
    def collect(self):
        ast, mf = self.ast, self.main_file
        for d in top_decls(ast, mf):
            if d.get("kind") == "RecordDecl":
                for f in kids(d):
                    if f.get("kind") == "FieldDecl" and is_vec(self.cfg, f.get("type")) and self.record_mentioned(d):
                        raise Reject("R31", "a vector-typed field " + str(f.get("name")) + " of the record " +
                                     str(d.get("name") or "(anonymous)") + " in the unit", f)
            if d.get("kind") == "VarDecl" and is_vec(self.cfg, d.get("type")):
                raise Reject("R31", "a vector-typed variable at file scope", d)
        by_name = {}
        for d in top_decls(ast, mf):
            if d.get("kind") == "FunctionDecl" and not d.get("isImplicit") and d["name"] not in self.drop:
                by_name.setdefault(d["name"], []).append(d)
        taken = set()
        for d in top_decls(ast, mf):
            if d.get("kind") == "FunctionDecl":
                if d["name"] not in self.drop:
                    _non_call_refs(d, taken)
            else:
                taken |= fn_refs(d, set())
        for name, ds in by_name.items():
            body = [d for d in ds if has_body(d)]
            if not body:
                continue
            d = body[0]
            rt = self.ret_spelling(d)
            retvec = bool(rt) and self.vclass(rt) is not None
            vps = [p for p in kids(d) if p.get("kind") == "ParmVarDecl" and is_vec(self.cfg, p.get("type"))]
            if not retvec and not vps:
                continue
            if d.get("storageClass") != "static":
                raise Reject("R24", f"function {name} has a by-value vector parameter or result and external linkage "
                                    "(not static): its callers outside the unit would change", d)
            if any(h.get("kind") == "FunctionDecl" and h.get("name") == name and node_file(h) != mf for h in kids(ast)):
                raise Reject("R24", f"function {name} is also declared outside the main file", d)
            if name in taken:
                raise Reject("R24", f"function {name} is used other than as the callee of a call (address taken)", d)
            if retvec and rt.split()[0] in ("const", "volatile"):
                raise Reject("R24", f"function {name}: qualified vector return type {rt!r}", d)
            self.conv[name] = (ds, d, retvec, rt)

    # ---- R24: signatures ---------------------------------------------------------------------------
    def convert_signature(self, name):
        ds, d0, retvec, rt = self.conv[name]
        low, text = self.low, self.text
        for dn in ds:
            if not (low.plain(dn.get("range", {}).get("begin")) and low.plain(dn.get("loc"))):
                raise Reject("R24", f"declaration of {name} is not plain source text of the main file", dn)
            b, nm = dn["range"]["begin"]["offset"], dn["loc"]["offset"]
            if text[nm:nm + len(name)] != name:
                raise Reject("R24", f"cannot locate the name of function {name}", dn)
            low.fn = name
            parms = [p for p in kids(dn) if p.get("kind") == "ParmVarDecl"]
            m = re.match(r"\s*\(", text[nm + len(name):])
            if not m:
                raise Reject("R24", f"cannot locate the parameter list of {name}", dn)
            lp = nm + len(name) + m.end() - 1
            spans, close = low.paren_args(lp)
            if retvec:
                pm = re.search(r"(?<![\w])" + re.escape(rt) + r"\s*\Z", text[b:nm])
                if not pm:
                    raise Reject("R24", f"cannot locate the return type {rt!r} of {name}", dn)
                low.edit(b + pm.start(), b + pm.start() + len(rt), "void", "R24", dn)
                tr = self.spell({"qualType": rt}, dn)
            if not parms:
                if not retvec:
                    continue
                low.edit(lp + 1, close, f"{tr} *{XC_RET}", "R24", dn)
                continue
            if len(spans) != len(parms):
                raise Reject("R24", f"cannot match the parameters of {name}", dn)
            for (s, e), p in zip(spans, parms):
                if not is_vec(self.cfg, p.get("type")):
                    continue
                ty = self.spell(p["type"], p)
                pn = p.get("name")
                body = text[s:e]
                rx = r"(?:const\s+)?" + re.escape(ty) + (r"\s+" + re.escape(pn) if pn else "")
                if not re.fullmatch(rx, body):
                    raise Reject("R24", f"parameter text {body!r} of {name} is not `[const] {ty} name`", p)
                new = f"const {ty} *{XC_READ_PREFIX + pn}" if pn else f"const {ty} *"
                low.edit(s, e, new, "R24", p)
            if retvec:
                low.edit(spans[0][0], spans[0][0], f"{tr} *{XC_RET}, ", "R24", dn, original="")
        params = []
        for p in kids(d0):
            if p.get("kind") == "ParmVarDecl":
                vec = is_vec(self.cfg, p.get("type"))
                params.append({"name": p.get("name"), "role": "const-ptr" if vec else "unchanged",
                               "type": self.cls(p["type"], p) if vec else p.get("type", {}).get("qualType")})
                if vec and p.get("name"):
                    self.vparams[p["id"]] = XC_READ_PREFIX + p["name"]
                    if (XC_READ_PREFIX + p["name"]) in self.idents:
                        raise Reject("R24", f"identifier {XC_READ_PREFIX + p['name']} is already used in the unit", p)
        if retvec and XC_RET in self.idents:
            raise Reject("R24", f"identifier {XC_RET} is already used in the unit", d0)
        self.converted.append({"function": name, "vector_result": self.cls({"qualType": rt}, d0) if retvec else None,
                               "params": params})

    # ---- pointer-form callees (v1.12, NEON shim) ---------------------------------------------------------
    def mark_ptrform(self, call):
        """A call of a function that the unit only declares (no body anywhere), whose name is in the ISA's
        `heap_write_regex`, and whose vector parameter is a `const V *` is already in out-parameter form: an
        argument `&var` (var a plain vector variable or parameter) passes the address of a read-only vector.
        Those `&var` nodes are recorded; they are neither an escaping address (the pointee is const, the callee
        has no body) nor a by-value use."""
        ref = strip(kids(call)[0])
        if ref.get("kind") != "DeclRefExpr":
            return
        nm = ref.get("referencedDecl", {}).get("name", "")
        d = self.vc.fdecls.get(ref.get("referencedDecl", {}).get("id"))
        if d is None or nm in self.conv or nm in self.vc.defs or not self.vc.heap_rx.match(nm):
            return
        parms = [p for p in kids(d) if p.get("kind") == "ParmVarDecl"]
        args = kids(call)[1:]
        if len(parms) != len(args):
            return
        for p, a in zip(parms, args):
            m = re.fullmatch(r"const\s+(\w+)\s*\*", p.get("type", {}).get("qualType", "").strip())
            if not m or self.vclass(m.group(1)) is None:
                continue
            x = strip(a)
            if x.get("kind") == "UnaryOperator" and x.get("opcode") == "&":
                u = strip(kids(x)[0])
                if u.get("kind") == "DeclRefExpr" and u.get("referencedDecl", {}).get("kind") in ("VarDecl", "ParmVarDecl") \
                        and is_vec(self.cfg, u.get("type")):
                    self.ptrform.add(id(x))

    # ---- vector expressions and addresses ------------------------------------------------------------
    def check_vec_exprs(self, n, root_ok):
        b = n.get("range", {}).get("begin")
        if n.get("kind") == "CompoundStmt" or (b is not None and self.low.macro_body(b) is not None):
            return
        k = n.get("kind")
        if is_vec(self.cfg, n.get("type")) and k in XC_FORBIDDEN_VEC_KINDS and n is not root_ok:
            gen = False
            if k == "UnaryOperator" and n.get("opcode") == "*":
                u = strip(kids(n)[0])
                gen = u.get("kind") == "DeclRefExpr" and u.get("referencedDecl", {}).get("name", "").startswith(XC_READ_PREFIX)
            if not gen:
                raise Reject("R31", f"vector-typed expression of kind {k} is not supported (only calls, variables "
                                    "and plain initialisation, assignment or return of those)", n)
        if k == "CallExpr" and self.cfg.get("xc_ptrform"):
            self.mark_ptrform(n)
        if k == "UnaryOperator" and n.get("opcode") == "&" and id(n) not in self.ptrform:
            u = strip(kids(n)[0])
            while u.get("kind") in ("MemberExpr", "ArraySubscriptExpr", "ParenExpr"):
                u = strip(kids(u)[0])
            if u.get("kind") == "DeclRefExpr" and is_vec(self.cfg, u.get("type")):
                raise Reject("R31", "the address of a vector variable is taken outside the lowered call forms", n)
        if k == "CallExpr":
            nm = callee_name(n)
            if nm and (nm.startswith(XC_OUT_PREFIX) or nm.startswith(XC_COPY_PREFIX) or
                       (LENIENT[0] and nm in self.vc.defs)):
                for a in kids(n)[1:]:
                    x = strip(a)
                    if x.get("kind") == "UnaryOperator" and x.get("opcode") == "&":
                        continue
                    self.check_vec_exprs(a, root_ok)
                return
        for c in kids(n):
            self.check_vec_exprs(c, root_ok)

    # ---- shapes ----------------------------------------------------------------------------------
    def shape_of(self, c):
        k = c.get("kind")
        if k == "DeclStmt":
            vds = [d for d in kids(c) if d.get("kind") == "VarDecl"]
            vv = [d for d in vds if is_vec(self.cfg, d.get("type"))]
            if not vv:
                return None
            if len(vds) != 1 or len(kids(c)) != 1:
                raise Reject("R31", "a declaration of a vector variable together with other declarators", c)
            vd = vv[0]
            if vd.get("storageClass") in ("static", "extern") or vd.get("tls"):
                raise Reject("R31", "static, extern or thread-local vector variable", c)
            if not vd.get("init"):
                return ("plain", vd, None)
            return ("decl", vd, strip(kids(vd)[-1]))
        if k == "ReturnStmt":
            ch = kids(c)
            if ch and is_vec(self.cfg, ch[0].get("type")):
                return ("ret", None, strip(ch[0]))
            return None
        e = strip(c)
        if e.get("kind") == "BinaryOperator" and e.get("opcode") == "=" and is_vec(self.cfg, kids(e)[0].get("type")):
            return ("assign", kids(e)[0], strip(kids(e)[1]))
        return None

    def op_record(self, lc, result):
        node, vc = lc.node, self.vc
        params = []
        d = None
        if not lc.macro and node.get("kind") == "CallExpr":
            ref = strip(kids(node)[0])
            d = vc.fdecls.get(ref.get("referencedDecl", {}).get("id"))
        plist = [p for p in kids(d) if p.get("kind") == "ParmVarDecl"] if d is not None else None
        argn = kids(node)[1:] if (not lc.macro and node.get("kind") == "CallExpr") else None
        for i, (kind, var) in enumerate(lc.args):
            if kind == "var":
                vt = self.var_type(lc.argids[i], lc.node)
                params.append({"role": "vec-in", "type": self.cls(vt, lc.node)})
            else:
                if plist is not None and len(plist) == len(lc.args):
                    ty = plist[i].get("type", {}).get("qualType", "int")
                elif argn is not None and len(argn) == len(lc.args):
                    ty = argn[i].get("type", {}).get("qualType", "int")
                else:
                    ty = "int"
                params.append({"role": "scalar", "type": ty})
        rt = node.get("type", {})
        rec = {"name": XC_OUT_PREFIX + lc.name, "original": lc.name, "macro": lc.macro,
               "result": result, "result_type": self.cls(rt, node) if result == "vec" else (rt.get("qualType") if result == "scalar" else "void"),
               "params": params}
        if lc.macro:
            rec["origin"] = "function-like macro"
        else:
            body = vc.defs.get(lc.name)
            if lc.name in self.drop:
                rec["origin"] = "in-unit definition (dropped by R33)"
            elif body is None:
                rec["origin"] = "declared only"
            else:
                f = node_file(body) or ""
                rec["origin"] = "system header" if any(f.startswith(s) for s in vc.sysd) else "user header: " + \
                    (str(Path(f).relative_to(REPO)) if f.startswith(str(REPO)) else f)
        return rec

    def var_type(self, vid, node):
        t = self.var_types.get(vid)
        if t is None:
            raise Reject("R31", "vector argument is not a local variable or parameter of the unit", node)
        return t

    def register(self, lc, result):
        name = XC_OUT_PREFIX + lc.name
        rec = self.op_record(lc, result)
        old = self.ops.get(name)
        if old is None:
            rec["sites"] = 1
            self.ops[name] = rec
        else:
            if {k: v for k, v in old.items() if k != "sites"} != rec:
                raise Reject("R31", f"call sites of {lc.name} disagree on the operation's shape", lc.node)
            old["sites"] += 1
        return name

    def target(self, lc, result):
        if lc.name in self.conv:
            return lc.name
        return self.register(lc, result)

    def args_text(self, lc, st_node):
        text = self.text
        ids = [i for i in lc.argids if i is not None]
        if len(set(ids)) != len(ids):
            raise Reject("R31", f"the same vector variable is passed twice to {lc.name} (R21 splits those)", st_node)
        if lc.node.get("kind") == "CallExpr" and not lc.macro:
            for a, (kind, _) in zip(kids(lc.node)[1:], lc.args):
                if kind == "var":
                    pv = self.plain_var(a)
                    if pv is None or pv["referencedDecl"]["id"] not in {i for i in lc.argids if i}:
                        raise Reject("R31", f"a vector argument of {lc.name} is converted implicitly", st_node)
        out = []
        pnames = [n[len(XC_READ_PREFIX):] for n in self.cur_params.values()]
        for i, (kind, var) in enumerate(lc.args):
            s, e = lc.spans[i]
            if kind == "vec":
                raise Reject("R31", f"argument {i + 1} of {lc.name} is a vector but not a plain variable", st_node)
            if kind == "var":
                out.append(self.ptr(lc.argids[i], var))
                self.consumed.add((s, e))
            else:
                t = text[s:e]
                if any(tok in pnames for tok in re.findall(r"[A-Za-z_]\w*", t)):
                    raise Reject("R24", f"argument {i + 1} of {lc.name} mentions a vector parameter of the enclosing "
                                        "function outside a vector-argument position", st_node)
                out.append(t)
        return out

    def call_text(self, lc, out_ptr, st_node, result):
        name = self.target(lc, result)
        parts = ([out_ptr] if out_ptr else []) + self.args_text(lc, st_node)
        return f"{name}({', '.join(parts)})"

    # ---- statements --------------------------------------------------------------------------------
    def process(self, c):
        vc, low, text = self.vc, self.low, self.text
        k = c.get("kind")
        shape = self.shape_of(c)
        root_ok = strip(c) if shape and shape[0] == "assign" else None
        self.check_vec_exprs(c, root_ok)
        st = vc.analyze(c)
        vlcs = [lc for lc in st.all if lc.vec]
        if shape is None and not vlcs:
            return
        vc.reject_reasons("R31", st, c)
        if vlcs and k in CONTROL_KINDS:
            raise Reject("R31", f"vector call in the condition, header or unbraced body of a {k}", c)
        for lc in vlcs:
            if lc.bad:
                raise Reject("R31", f"vector call {lc.name} is under ?:, &&, ||, comma or sizeof", c)
            if lc.parent is not None:
                raise Reject("R31", f"vector call {lc.name} is nested in another call (R29 lifts those)", c)
        if shape is None:
            for lc in vlcs:
                if lc.vec_res:
                    raise Reject("R31", f"the vector result of {lc.name} is not the initialiser, right-hand side or "
                                        "return value of its statement", c)
                self.inplace(lc, c)
            return
        kind, tgt, expr = shape
        if kind == "plain":
            if vlcs:
                raise Reject("R31", "internal: a vector declaration without initialiser holds calls", c)
            self.handled.add(tgt["id"])
            pl = self.r47_plan.get(tgt["id"])
            if pl is not None:
                opname, vname, rec = pl
                low.fn = self.cur[0]
                semi = vc.find_semi(vc.stmt_start(c), c)
                ind = low.indent_at(vc.stmt_start(c))
                low.edit(semi + 1, semi + 1, f"\n{ind}{opname}(&{vname});", "R47", c, original="")
                if opname in self.vindet:
                    self.vindet[opname]["sites"] += 1
                else:
                    self.vindet[opname] = dict(rec, sites=1)
            return
        start = vc.stmt_start(c)
        semi = vc.find_semi(start, c)
        istart = vc.stmt_start(expr)
        prefix = text[start:istart]
        ind = low.indent_at(start)
        low.fn = self.cur[0]
        lc = None
        src = self.plain_var(expr) if expr.get("kind") == "DeclRefExpr" else None
        if src is not None and not vlcs:
            pass
        else:
            src = None
            tops = [x for x in vlcs if x.start == istart and x.vec_res]
            if len(tops) != 1 or len(vlcs) != 1 or text[tops[0].end:semi].strip():
                raise Reject("R31", "the vector initialiser, right-hand side or return value is neither a plain "
                                    "variable nor exactly one call", c)
            lc = tops[0]
        if kind == "decl":
            vd = tgt
            self.handled.add(vd["id"])
            ty, name = self.spell(vd["type"], c), vd["name"]
            if not re.fullmatch(r"(?:const\s+)?" + re.escape(ty) + r"\s+" + re.escape(name) + r"\s*=\s*", prefix):
                raise Reject("R31", f"declaration text {prefix!r} is not `[const] {ty} {name} =`", c)
            if self.refs_in(expr, vd["id"]):
                raise Reject("R31", f"the initialiser of {name} mentions {name}", c)
            self.cls(vd["type"], c)
            if lc is not None:
                new = f"{ty} {name};\n{ind}{self.call_text(lc, '&' + name, c, 'vec')};"
                low.edit(start, semi + 1, new, "R31", c)
            else:
                cc = self.copy_class(vd, src, c)
                new = f"{ty} {name};\n{ind}{cc}(&{name}, {self.ptr(src['referencedDecl']['id'], src['referencedDecl']['name'])});"
                self.consumed.add(self.ref_span(src))
                low.edit(start, semi + 1, new, "R32", c)
            self.full.append((start, semi + 1))
            return
        if kind == "assign":
            lhs = self.plain_var(tgt)
            if lhs is None:
                raise Reject("R31", "the left-hand side of a vector assignment is not a plain variable", c)
            vid, name = lhs["referencedDecl"]["id"], lhs["referencedDecl"]["name"]
            pf = prefix
            while True:
                mp = re.fullmatch(r"\(\s*(.*?)\s*\)(\s*=\s*)", pf, re.S)
                if not mp:
                    break
                pf = mp.group(1) + mp.group(2)
            if not re.fullmatch(re.escape(name) + r"\s*=\s*", pf):
                raise Reject("R31", f"assignment text {prefix!r} is not `{name} =`", c)
            self.cls(lhs["type"], c)
            if lc is not None:
                if self.refs_in(lc.node, vid):
                    ty = self.spell(lhs["type"], c)
                    t = self.tmp_name()
                    cc = self.copy_op(self.cls(lhs["type"], c))
                    new = (f"{{\n{ind}  {ty} {t};\n{ind}  {self.call_text(lc, '&' + t, c, 'vec')};\n"
                           f"{ind}  {cc}(&{name}, &{t});\n{ind}}}")
                else:
                    new = f"{self.call_text(lc, '&' + name, c, 'vec')};"
                low.edit(start, semi + 1, new, "R31", c)
            else:
                sid = src["referencedDecl"]["id"]
                if sid == vid:
                    raise Reject("R32", f"self-assignment of the vector variable {name}", c)
                cc = self.copy_class(lhs["referencedDecl"], src, c)
                new = f"{cc}(&{name}, {self.ptr(sid, src['referencedDecl']['name'])});"
                self.consumed.add(self.ref_span(src))
                low.edit(start, semi + 1, new, "R32", c)
            self.full.append((start, semi + 1))
            return
        if kind == "ret":
            if not self.cur[2]:
                raise Reject("R31", "a vector return in a function that is not converted", c)
            if not re.fullmatch(r"return\s+", prefix):
                raise Reject("R31", f"return text {prefix!r} is not `return`", c)
            if lc is not None:
                new = f"{{\n{ind}  {self.call_text(lc, XC_RET, c, 'vec')};\n{ind}  return;\n{ind}}}"
                low.edit(start, semi + 1, new, "R31", c)
            else:
                rd = src["referencedDecl"]
                cc = self.copy_op(self.cls(src["type"], c))
                new = f"{{\n{ind}  {cc}({XC_RET}, {self.ptr(rd['id'], rd['name'])});\n{ind}  return;\n{ind}}}"
                self.consumed.add(self.ref_span(src))
                low.edit(start, semi + 1, new, "R32", c)
            self.full.append((start, semi + 1))
            return
        raise Reject("INTERNAL", "unknown shape")

    def copy_op(self, cname):
        self.copies.add(cname)
        return XC_COPY_PREFIX + cname

    def copy_class(self, dst, src, c):
        cd = self.cls(dst["type"], c)
        cs = self.cls(src["type"], c)
        if cd != cs:
            raise Reject("R32", f"copy between different vector types {cs} and {cd}", c)
        return self.copy_op(cd)

    def inplace(self, lc, c):
        low = self.low
        low.fn = self.cur[0]
        result = "scalar" if not (lc.node.get("type", {}).get("qualType") in (None, "void")) else "void"
        name = self.target(lc, result)
        texts = self.args_text(lc, c)
        low.edit(lc.start, lc.start + len(lc.name), name, "R31", lc.node)
        for i, (kind, var) in enumerate(lc.args):
            if kind == "var":
                s, e = lc.spans[i]
                low.edit(s, e, texts[i], "R31", lc.node)

    # ---- R47 -----------------------------------------------------------------------------------------
    def r47_kind(self, ref, anc):
        """"read" (lvalue-to-rvalue conversion), "write" (left operand of a plain `=`) or "other" (address, member, sizeof, ...)."""
        child, i = ref, len(anc) - 1
        while i >= 0 and anc[i].get("kind") == "ParenExpr":
            child, i = anc[i], i - 1
        if i < 0:
            return "other"
        p = anc[i]
        if p.get("kind") == "ImplicitCastExpr" and p.get("castKind") == "LValueToRValue":
            return "read"
        if p.get("kind") == "BinaryOperator" and p.get("opcode") == "=" and kids(p)[0] is child:
            return "write"
        return "other"

    def r47_scan(self, comp):
        """Plan R47 for the vector locals declared without initialiser in the blocks of one function body."""
        if not self.cfg.get("enable_r47", True):
            return
        refs = {}

        def walk(n, anc):
            if n.get("kind") == "DeclRefExpr":
                refs.setdefault(n.get("referencedDecl", {}).get("id"), []).append((n, anc))
                return
            ch = kids(n)
            if n.get("kind") == "BinaryOperator" and n.get("opcode") == "=" and len(ch) == 2:
                ch = [ch[1], ch[0]]            # the right operand is evaluated before the assignment
            for c in ch:
                walk(c, anc + [n])
        walk(comp, [])

        def blocks(n):
            if n.get("kind") == "CompoundStmt":
                for c in kids(n):
                    if c.get("kind") == "DeclStmt":
                        yield n, c
            for c in kids(n):
                yield from blocks(c)
        for blk, ds in blocks(comp):
            vds = [d for d in kids(ds) if d.get("kind") == "VarDecl"]
            if len(vds) != 1 or len(kids(ds)) != 1 or not is_vec(self.cfg, vds[0].get("type")):
                continue
            vd = vds[0]
            if vd.get("init") or vd.get("storageClass") in ("static", "extern") or vd.get("tls"):
                continue
            rl = refs.get(vd["id"], [])
            if not rl or self.r47_kind(*rl[0]) != "read":
                continue                        # unused, or the first reference writes: not an R47 variable
            name = vd["name"]
            ref0, anc0 = rl[0]
            for r, a in rl:
                if self.r47_kind(r, a) == "other":
                    raise Reject("R47", f"{name} is read before it is written, and elsewhere its address is taken or it is "
                                        "used other than as a whole value (member access, sizeof, ...)", r)
            b = ref0.get("range", {}).get("begin")
            if not (self.low.plain(b) or self.low.argtoken(b)):
                raise Reject("R47", f"the first read of {name} is inside a macro body or another file", ref0)
            idx = next((i for i, a in enumerate(anc0) if a is blk), None)
            if idx is None or idx + 1 >= len(anc0):
                raise Reject("R47", f"cannot locate the statement of the first read of {name}", ref0)
            stmt = anc0[idx + 1]
            if stmt.get("kind") not in R47_STMT:
                raise Reject("R47", f"the first read of {name} is inside a {stmt.get('kind')} (control flow or nested block); "
                                    "it may be preceded by a write on another path", ref0)
            chain = anc0[idx + 1:]
            for j, a in enumerate(chain):
                k = a.get("kind")
                if k == "BinaryOperator":
                    nxt = chain[j + 1] if j + 1 < len(chain) else ref0
                    if a.get("opcode") != "=" or kids(a)[1] is not nxt:
                        raise Reject("R47", f"the first read of {name} is under a `{a.get('opcode')}` expression", ref0)
                elif k not in R47_PATH:
                    raise Reject("R47", f"the first read of {name} is under a {k} (not a plain call argument, initialiser, "
                                        "assignment source or return value)", ref0)
            cls = self.cls(vd["type"], vd)
            lane = r47_lane(cls)
            if lane is None:
                raise Reject("R47", f"the lane type of the vector type {cls} is not determined by its C type "
                                    "(no vindet operation)", vd)
            tag, fam, n = lane
            opname = f"{XC_OUT_PREFIX}vindet_{tag}"
            req, ens = r47_contract(fam, n)
            if opname in self.idents and opname not in self.vindet:
                raise Reject("R47", f"the name {opname} is already used in the unit", vd)
            rec = {"name": opname, "type": cls, "lanes": n, "family": fam + "Array", "require": req, "ensure": ens}
            old = self.vindet.get(opname)
            if old is not None and {k: v for k, v in old.items() if k != "sites"} != rec:
                raise Reject("R47", f"vector types {old['type']} and {cls} share the operation {opname}", vd)
            self.r47_plan[vd["id"]] = (opname, name, rec)

    # ---- per function ------------------------------------------------------------------------------
    def ref_write(self, ref, anc):
        child = ref
        for a in reversed(anc):
            k = a.get("kind")
            if k in ("ParenExpr", "MemberExpr", "ArraySubscriptExpr") and (k == "ParenExpr" or kids(a)[0] is child):
                child = a
                continue
            if k == "UnaryOperator" and a.get("opcode") in ("&", "++", "--") and kids(a)[0] is child:
                if id(a) in self.ptrform:
                    return None
                return a.get("opcode")
            if k in ("BinaryOperator", "CompoundAssignOperator") and a.get("opcode", "").endswith("=") \
                    and a.get("opcode") not in ("==", "!=", "<=", ">=") and kids(a)[0] is child:
                return a.get("opcode")
            return None
        return None

    def copy_in_params(self, f, comp):
        """G-R24w: by-value vector parameters of f that the body writes or whose address it takes."""
        mine = {p["id"] for p in kids(f) if p.get("kind") == "ParmVarDecl" and p["id"] in self.vparams}
        if not mine:
            return []
        found = set()

        def pre(n, anc):
            if n.get("kind") == "CallExpr" and self.cfg.get("xc_ptrform"):
                self.mark_ptrform(n)
            if n.get("kind") == "DeclRefExpr" and n.get("referencedDecl", {}).get("id") in mine \
                    and self.ref_write(n, anc):
                found.add(n["referencedDecl"]["id"])
            for c in kids(n):
                pre(c, anc + [n])
        pre(comp, [])
        return [p for p in kids(f) if p.get("kind") == "ParmVarDecl" and p["id"] in found]

    def finish_params(self, f, comp):
        low = self.low
        mine = {p["id"] for p in kids(f) if p.get("kind") == "ParmVarDecl" and p["id"] in self.vparams}
        if not mine:
            return
        done = set()

        def walk(n, anc):
            if n.get("kind") == "DeclRefExpr" and n.get("referencedDecl", {}).get("id") in mine:
                w = self.ref_write(n, anc)
                if w:
                    raise Reject("R24", f"vector parameter {n['referencedDecl']['name']} is written or has its address "
                                        f"taken (`{w}`) in the body", n)
                sp = self.ref_span(n)
                if sp not in done:
                    done.add(sp)
                    if sp not in self.consumed and not any(a <= sp[0] and sp[1] <= b for a, b in self.full):
                        low.edit(sp[0], sp[1], f"(*{self.vparams[n['referencedDecl']['id']]})", "R24", n)
            for c in kids(n):
                walk(c, anc + [n])
        walk(comp, [])

    def run(self):
        ast, mf, low = self.ast, self.main_file, self.low
        self.var_types = {}

        def scan(n):
            if n.get("kind") in ("VarDecl", "ParmVarDecl"):
                self.var_types[n["id"]] = n.get("type")
            for c in kids(n):
                scan(c)
        for d in top_decls(ast, mf):
            scan(d)
        self.collect()
        for name in sorted(self.conv):
            self.convert_signature(name)
        for name in sorted(self.drop):
            for d in self.drop[name]:
                s, e = low.span(d, "intrinsic wrapper")
                if not has_body(d):
                    m = re.match(r"\s*;", low.text[e:])
                    if m:
                        e += m.end()
                low.fn = name
                low.edit(s, e, "", "R33", d)
        for f in top_decls(ast, mf):
            if f.get("kind") != "FunctionDecl" or not has_body(f) or f["name"] in self.drop:
                continue
            name = f["name"]
            conv = self.conv.get(name)
            self.cur = (name, conv is not None, bool(conv and conv[2]))
            comp = [c for c in kids(f) if c.get("kind") == "CompoundStmt"][0]
            low.fn = name
            self.r47_scan(comp)
            wparams = self.copy_in_params(f, comp)
            if wparams:
                ind = low.indent_at(comp["range"]["begin"]["offset"]) + "  "
                lines = []
                for p in wparams:
                    if not p.get("name"):
                        raise Reject("R24", "an unnamed vector parameter cannot be written", p)
                    ty = self.spell(p["type"], p)
                    cc = self.copy_op(self.cls(p["type"], p))
                    lines.append(f"\n{ind}{ty} {p['name']};\n{ind}{cc}(&{p['name']}, {self.vparams[p['id']]});")
                    del self.vparams[p["id"]]
                    for cv in self.converted:
                        if cv["function"] == name:
                            for pr in cv["params"]:
                                if pr["name"] == p["name"]:
                                    pr["role"] = "const-ptr-copy-in"
                b0 = comp["range"]["begin"]["offset"] + 1
                low.edit(b0, b0, "".join(lines), "R24", comp, original="")
            self.cur_params = {p["id"]: self.vparams[p["id"]] for p in kids(f)
                               if p.get("kind") == "ParmVarDecl" and p["id"] in self.vparams}

            def visit(n):
                if self.cfg.get("_r52_active") and low.macro_body(n.get("range", {}).get("begin")) is not None:
                    return
                if n.get("kind") == "CompoundStmt":
                    for c in kids(n):
                        self.process(c)
                for c in kids(n):
                    visit(c)
            visit(comp)

            def vec_decls(n):
                if self.cfg.get("_r52_active") and low.macro_body(n.get("range", {}).get("begin")) is not None:
                    return
                if n.get("kind") == "VarDecl" and is_vec(self.cfg, n.get("type")) and n["id"] not in self.handled:
                    raise Reject("R31", f"vector variable {n.get('name')} is declared in a position the tool does not "
                                        "handle (not a direct child declaration of a compound statement)", n)
                for c in kids(n):
                    vec_decls(c)
            vec_decls(comp)
            self.finish_params(f, comp)
        return low.apply(), low.log


XC_HEADER_CHECK = """#ifdef QCP_XC_ALIASCHECK
#include <stdio.h>
#include <stdlib.h>
static inline void qcp_xc_distinct(const char *op, int n, const void *const *p) {
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++)
      if (p[i] == p[j]) { fprintf(stderr, "qcp_xc: aliased vector resources in %s\\n", op); abort(); }
}
#define QCP_XC_DISTINCT(op, ...) qcp_xc_distinct(op, (int)(sizeof((const void *const[]){__VA_ARGS__}) / sizeof(void *)), (const void *const[]){__VA_ARGS__})
#else
#define QCP_XC_DISTINCT(op, ...) ((void)0)
#endif
"""


XC_HOST_INCLUDE = {"x86": "immintrin.h", "neon": "arm_neon.h"}


def gen_xc_header(ops, copies, isa="x86", vindet=(), tupleops=()):
    out = ["/* generated by rvv_ptr_lower (X-C): host-side semantics of the out-parameter operations, as macros over the",
           "   original intrinsics (for compiling and differential-testing the lowered file). -DQCP_XC_ALIASCHECK traps",
           "   aliased vector resources (the separating-conjunction precondition of the contract library). Not a contract. */",
           f"#ifndef QCP_{isa.upper()}_PTR_OPS_H", f"#define QCP_{isa.upper()}_PTR_OPS_H",
           f"#include <{XC_HOST_INCLUDE[isa]}>", XC_HEADER_CHECK.rstrip()]
    for o in ops:
        name = o["name"]
        names = [f"a{i}" for i in range(len(o["params"]))]
        formal = (["r"] if o["result"] == "vec" else []) + names
        actual = [f"*({n})" if p["role"] == "vec-in" else f"({n})" for n, p in zip(names, o["params"])]
        ptrs = (["(r)"] if o["result"] == "vec" else []) + [f"({n})" for n, p in zip(names, o["params"]) if p["role"] == "vec-in"]
        chk = f'QCP_XC_DISTINCT("{name}", {", ".join(ptrs)})' if len(ptrs) > 1 else "((void)0)"
        m44 = re.match(r"^vq?t(bl|bx)([2-4])q?_\w+$", o["original"]) if isa == "neon" else None
        if m44:
            n44, off = int(m44.group(2)), (1 if m44.group(1) == "bx" else 0)
            comps = o["params"][off:off + n44]
            if len(o["params"]) == n44 + off + 1 and all(p["role"] == "vec-in" and p["type"] == comps[0]["type"] for p in comps) and \
                    comps[0]["type"].endswith("_t"):
                tup = comps[0]["type"][:-2] + f"x{n44}_t"
                actual = actual[:off] + [f"(({tup}){{{{{', '.join(actual[off:off + n44])}}}}})"] + actual[off + n44:]
        call = f"{o['original']}({', '.join(actual)})"
        body = f"({chk}, *(r) = {call})" if o["result"] == "vec" else f"({chk}, {call})"
        out.append(f"#define {name}({', '.join(formal)}) {body}")
    for c in sorted(copies):
        out.append(f'#define {XC_COPY_PREFIX}{c}(d, s) (QCP_XC_DISTINCT("{XC_COPY_PREFIX}{c}", (d), (s)), *(d) = *(s))')
    for v in vindet:
        out.append(f"/* R47: models the read of an indeterminate value; the host implementation leaves the object as it is */")
        out.append(f"#define {v['name']}(r) ((void)(r))")
    if "get" in tupleops:
        out.append('#define qcpo_tuple_get_uint32x2x2_t(d, s, k) (QCP_XC_DISTINCT("tuple_get", (d), (s)), *(d) = (s)->val[k])')
    if "set" in tupleops:
        out.append('#define qcpo_tuple_set_uint32x2x2_t(d, s, k) (QCP_XC_DISTINCT("tuple_set", (d), (s)), (d)->val[k] = *(s))')
    out.append("#endif")
    return "\n".join(out) + "\n"


def gen_xc_proto(ops, copies, vindet=(), tupleops=()):
    out = ["/* generated by rvv_ptr_lower (X-C): prototypes of the out-parameter operations the lowered file calls;",
           "   the contracts live in the contract library, this file only names the operations and their roles. */",
           "#include <stddef.h>", "#include <stdint.h>"]
    if "get" in tupleops:
        out.append("void qcpo_tuple_get_uint32x2x2_t(uint32x2_t *dst, const uint32x2x2_t *src, int component);")
    if "set" in tupleops:
        out.append("void qcpo_tuple_set_uint32x2x2_t(uint32x2x2_t *dst, const uint32x2_t *src, int component);")
    for o in ops:
        name = o["name"]
        ps = ([f"{o['result_type']} *qcp_r"] if o["result"] == "vec" else [])
        for i, p in enumerate(o["params"]):
            ps.append(f"const {p['type']} *a{i}" if p["role"] == "vec-in" else f"{p['type']} a{i}")
        ret = o["result_type"] if o["result"] == "scalar" else "void"
        out.append(f"{ret} {name}({', '.join(ps) or 'void'});")
    for c in sorted(copies):
        out.append(f"void {XC_COPY_PREFIX}{c}({c} *dst, const {c} *src);")
    for v in vindet:
        out.append("/* R47 (modelling assumption, not an equivalence): the read of an indeterminate value is modelled as some "
                   "arbitrary value of the lane type.")
        out.append(f"   Contract for the library: Require {v['require']}")
        out.append(f"                             Ensure {v['ensure']} */")
        out.append(f"void {v['name']}({v['type']} *qcp_r);")
    return "\n".join(out) + "\n"


def xc(cfg, text, ast, main_file, macros, entry=None):
    x = XC(cfg, text, ast, main_file, macros, entry)
    out, log = x.run()
    info = {"ops": [x.ops[k] for k in sorted(x.ops)], "converted_functions": sorted(x.converted, key=lambda r: r["function"]),
            "copies": sorted(x.copies)}
    if x.drop:
        info["r33_dropped"] = sorted(x.drop)
    if x.vindet:
        info["vindet"] = [x.vindet[k] for k in sorted(x.vindet)]
    return out, log, info


def xc_postcheck(cfg, ast, main_file):
    """After X-C: no by-value vector remains in the main file (parameters, results, call arguments,
    initialisers), and the only functions the lenient parse let through undeclared are the library's."""
    bad = []
    known_fns = {d.get("id") for d in kids(ast) if d.get("kind") == "FunctionDecl"}

    def walk(n, fn):
        k = n.get("kind")
        if k == "FunctionDecl":
            fn = n.get("name")
            m = re.match(r"(.*?)\s*\(", n.get("type", {}).get("qualType", ""))
            if m and is_vec(cfg, {"qualType": m.group(1).strip()}):
                bad.append(f"{fn}: vector result")
        if k == "ParmVarDecl" and is_vec(cfg, n.get("type")):
            bad.append(f"{fn}: vector parameter {n.get('name')}")
        if k == "VarDecl" and is_vec(cfg, n.get("type")) and kids(n):
            bad.append(f"{fn}: vector variable {n.get('name')} has an initialiser")
        if k == "CallExpr":
            if is_vec(cfg, n.get("type")) or any(is_vec(cfg, a.get("type")) for a in kids(n)[1:]):
                bad.append(f"{fn}: call {callee_name(n)} still has a by-value vector operand or result")
            c = strip(kids(n)[0])
            rd = c.get("referencedDecl", {}) if c.get("kind") == "DeclRefExpr" else {}
            nm = rd.get("name", "")
            implicit = (rd.get("kind") == "FunctionDecl" and rd.get("id") not in known_fns and
                        rd.get("type", {}).get("qualType") == "int ()")
            if implicit and nm in R33_DROP[0]:
                raise Reject("R33", f"{fn} still calls the dropped in-unit wrapper {nm} (the call was not redirected)")
            if implicit and not (nm.startswith(XC_OUT_PREFIX) or nm.startswith(XC_COPY_PREFIX)):
                bad.append(f"{fn}: call of the undeclared function {nm}")
        for c in kids(n):
            walk(c, fn)
    for d in top_decls(ast, main_file):
        walk(d, None)
    if bad:
        raise Reject("INTERNAL", "X-C post-condition violated: " + "; ".join(bad[:5]))


def lower_file(cfg, src, work_dir, header_name="qcp_rvv_ptr_ops.h", isa="rvv", preprocessed=False, entry=None):
    saved = list(PRE_INCLUDES)
    VOCAB_ACCEPTED.clear()
    with tempfile.TemporaryDirectory(prefix="rvv_ptr_lower_pre_") as d:
        # parse-only declaration of the R66 provider (never part of the output): used when R66 introduces the calls, and when a re-run reads
        # an output that already contains them
        decl = Path(d) / "qcp_conv_u64_s64.parse-only.h"
        decl.write_text("long long " + R66_PROVIDER + "(unsigned long long x);\n")
        PROVIDER_DECL[0] = str(decl)
        try:
            if R66_PROVIDER.encode() in Path(src).read_bytes():
                PRE_INCLUDES.append(str(decl))
            return _lower_file(cfg, src, work_dir, header_name, isa, preprocessed, entry)
        finally:
            PRE_INCLUDES[:] = saved
            R17_VOCAB[0] = None


def _lower_file(cfg, src, work_dir, header_name="qcp_rvv_ptr_ops.h", isa="rvv", preprocessed=False, entry=None):
    ALIGN_RECORDS.clear()
    src = Path(src).resolve()
    # clang reports byte offsets; latin-1 maps each byte to one character, so string
    # indices equal byte offsets and the file round-trips byte-exactly.
    orig_text = src.read_bytes().decode("latin-1")
    cfg = cfg_for(cfg, isa)
    cfg["_isa"] = isa
    if cfg.get("hvx_typed_uvector") and isa != "hvx":
        raise Reject("R67", "--hvx-typed-uvector is accepted only with --isa hvx")
    if cfg.get("lp64_view") and isa != "hvx":
        raise Reject("LP64VIEW", "--lp64-view is accepted only with --isa hvx ([VEKTO-M-ilp32]: HVX units are proved under QCP's LP64 view)")
    R17_VOCAB[0] = cfg if (cfg.get("enable_r17b") and preprocessed and isa == "x86") else None
    if isa == "hvx":
        header_name = cfg["ops_header"]
    if preprocessed and isa == "rvv":
        raise Reject("PREPROCESSED", "--preprocessed is supported for --isa neon/x86 only (R12 needs the macro text)")
    profile, ast, cmd = parse(cfg, src, preprocessed=preprocessed)
    annotate_files(ast, {"file": None})
    macros = dump_macros(cfg, profile, src, preprocessed) if isa == "hvx" else None
    main_file = str(src)
    text, r12 = orig_text, []
    with tempfile.TemporaryDirectory(prefix="rvv_ptr_lower_") as tmp:
        def reparse(txt, tag):
            path = (Path(tmp) / f"{src.stem}.{tag}{src.suffix}").resolve()
            path.write_bytes(txt.encode("latin-1"))
            prof, a, _ = parse(cfg, path, preprocessed=preprocessed)
            annotate_files(a, {"file": None})
            return prof, a, str(path)

        r53log = []
        if cfg.get("enable_r53", True):
            text, r53log = r53(cfg, text, ast, main_file, profile, preprocessed)
            if r53log:
                profile, ast, main_file = reparse(text, "r53")
                cfg["pure_extra"] = list(cfg.get("pure_extra", ())) + ["qcp_floor_i64", "qcp_floor_u64"]
        if isa == "rvv":
            text, r12 = expand_local_macros(cfg, text, ast, main_file, work_dir)
            if r12:
                epath = (work_dir / (src.stem + ".r12-expanded.c")).resolve()
                epath.write_bytes(text.encode("latin-1"))
                profile, ast, cmd = parse(cfg, epath)
                annotate_files(ast, {"file": None})
                main_file = str(epath)
        r40log = []
        if cfg.get("enable_r40") and not preprocessed:
            hm = dump_macros(cfg, profile, src, False)
            hdefs = {n: hm[n] for n in cfg.get("r40_macros", []) if n in hm}
            text, r40log = expand_local_macros(cfg, text, ast, main_file, work_dir, hdefs)
            if r40log:
                profile, ast, main_file = reparse(text, "r40")
        r39log = []
        if not preprocessed:
            nm39 = r39_macro_names(ast, text, main_file)
            if nm39:
                hm = dump_macros(cfg, profile, src, False)
                hdefs = {n: hm[n] for n in sorted(nm39) if n in hm}
                if hdefs:
                    text, r39log = expand_local_macros(cfg, text, ast, main_file, work_dir, hdefs, "R39")
                    if r39log:
                        profile, ast, main_file = reparse(text, "r39")
        r56log = []
        if not preprocessed and cfg.get("enable_r56", True):
            text, r56log = r56(cfg, text, ast, main_file, profile)
            if r56log:
                sig56 = ast_signature(ast, main_file)
                profile, ast, main_file = reparse(text, "r56")
                if ast_signature(ast, main_file) != sig56:
                    raise Reject("INTERNAL", "R56 changed the structure of the program")
        r55log = []
        if not preprocessed and cfg.get("enable_r55", True):
            text, r55log = r55(cfg, text, ast, main_file, profile)
            if r55log:
                profile, ast, main_file = reparse(text, "r55")
        r59log = []
        if cfg.get("enable_r59", False):   # opt-in (--alpha-rename-shadowed): historical outputs keep their shadowing declarations
            text, r59log = r59(text, ast, main_file)
            if r59log:
                sig59 = ast_binding_signature(ast, main_file)
                profile, ast, main_file = reparse(text, "r59")
                if ast_binding_signature(ast, main_file) != sig59:
                    raise Reject("INTERNAL", "R59 changed the binding structure of the program")
        r60log = []
        if cfg.get("enable_r60", False):   # opt-in (--brace-case-body)
            text, r60log = r60(text, ast, main_file)
            if r60log:
                sig60 = ast_signature(ast, main_file, True)
                profile, ast, main_file = reparse(text, "r60")
                if ast_signature(ast, main_file, True) != sig60:
                    raise Reject("INTERNAL", "R60 changed the structure of the program")
        r61log = []
        if cfg.get("enable_r61", False):   # opt-in (--drop-vector-self-assign)
            text, r61log = r61(cfg, text, ast, main_file)
            if r61log:
                profile, ast, main_file = reparse(text, "r61")
        r62log, r63log, r64log = [], [], []
        for flag, fn62, kind62, tag in (("enable_r62", r62, "AlwaysInlineAttr", "r62"), ("enable_r63", r63, "FallThroughAttr", "r63"),
                                        ("enable_r64", r64, "AlignedAttr", "r64")):
            if cfg.get(flag, False):   # opt-in (--drop-always-inline / --drop-fallthrough-attr / --local-aligned-sidefile)
                text, lg = fn62(text, ast, main_file)
                if lg:
                    sig62 = ast_signature(ast, main_file, False, (kind62,))
                    profile, ast, main_file = reparse(text, tag)
                    if ast_signature(ast, main_file, False, (kind62,)) != sig62:
                        raise Reject("INTERNAL", f"{tag.upper()} changed the structure of the program")
                {"r62": r62log, "r63": r63log, "r64": r64log}[tag].extend(lg)
        r65log = []
        if cfg.get("enable_r65", False):   # opt-in (--unsigned-intptr-arith)
            text, r65log = r65(cfg, text, ast, main_file)
            if r65log:
                sig65 = ast_signature(ast, main_file, False, (), True)
                profile, ast, main_file = reparse(text, "r65")
                if ast_signature(ast, main_file, False, (), True) != sig65:
                    raise Reject("INTERNAL", "R65 changed the structure of the program")
        r66log = []
        if cfg.get("enable_r66", False):   # opt-in (--u64-conv-provider)
            text, r66log = r66(cfg, text, ast, main_file)
            if r66log:
                # the provider has a pure contract (Require emp, Ensure __return == conv_u64_s64(x) && emp): R29 may lift it out of a nested call
                if R66_PROVIDER not in cfg.get("pure_extra", ()):
                    cfg["pure_extra"] = list(cfg.get("pure_extra", ())) + [R66_PROVIDER]
                long64 = _r65_width(cfg, "long") == 64
                lp64 = bool(cfg.get("lp64_view"))
                sig66 = ast_signature(ast, main_file, False, (), False, long64, lp64)
                if PROVIDER_DECL[0] not in PRE_INCLUDES:
                    PRE_INCLUDES.append(PROVIDER_DECL[0])       # parse-only: the output text carries no declaration (the contract is in the common library)
                profile, ast, main_file = reparse(text, "r66")
                if ast_signature(ast, main_file, False, (), False, long64, lp64) != sig66:
                    raise Reject("INTERNAL", "R66 changed the structure of the program")
        r41log = []
        if cfg.get("enable_r41") and preprocessed:
            for _ in range(8):
                text2, lg = r41(cfg, text, ast, main_file, work_dir)
                if not lg:
                    break
                text, r41log = text2, r41log + lg
                profile, ast, main_file = reparse(text, "r41")
        r20log, r20_retained = [], []
        if preprocessed:
            text, r20log, r20_retained = r20(text, ast, main_file)
            if r20log:
                profile, ast, main_file = reparse(text, "r20")
        r25log, r25_retained = [], []
        if entry:
            text, r25log, r25_retained = r25(text, ast, main_file, entry)
            if r25log:
                profile, ast, main_file = reparse(text, "r25")
        R33_DROP[0] = frozenset()
        if cfg.get("enable_r33") and cfg.get("enable_xc") and preprocessed:
            R33_DROP[0] = frozenset(r33_plan(cfg, ast, main_file, entry))
        r45log = []
        if cfg.get("enable_r45", True):
            text, r45log = r45(text, ast, main_file, system_dirs(cfg))
            if r45log:
                profile, ast, main_file = reparse(text, "r45")
        r44log = []
        if cfg.get("enable_r44", True):
            text, r44log = r44(text, ast, main_file)
            if r44log:
                profile, ast, main_file = reparse(text, "r44")
        r52log, tupleops = [], []
        if cfg.get("enable_r52", True):
            text, r52log, tupleops = r52(cfg, text, ast, main_file)
            if r52log:
                cfg["_r52_active"] = True
                profile, ast, main_file = reparse(text, "r52")
        r48log = []
        if cfg.get("enable_r48", True):
            text, r48log = r48(text, ast, main_file)
            if r48log:
                profile, ast, main_file = reparse(text, "r48")
        r49log = []
        if cfg.get("enable_r49", True):
            sig49 = cast_signature(ast, main_file)
            text, r49log = r49(text, ast, main_file)
            if r49log:
                profile, ast, main_file = reparse(text, "r49")
                if cast_signature(ast, main_file) != sig49:
                    raise Reject("INTERNAL", "R49 changed the type of an explicit cast")
        r51log = []
        if cfg.get("enable_r51", True):
            text, r51log = r51(text, ast, main_file)
            if r51log:
                profile, ast, main_file = reparse(text, "r51")
        text, r23log = r23(text, ast, main_file)
        if r23log:
            profile, ast, main_file = reparse(text, "r23")
        ntext, nlog = normalize(text, ast, main_file, system_dirs(cfg))
        if nlog:
            npath = (work_dir / (src.stem + ".normalized.c")).resolve()
            npath.write_bytes(ntext.encode("latin-1"))
            profile, ast, cmd = parse(cfg, npath, preprocessed=preprocessed)
            annotate_files(ast, {"file": None})
            main_file, text = str(npath), ntext
        r58log = []
        if cfg.get("enable_r58", False):   # opt-in (--do-while-normalise): historical outputs keep their do-while loops
            text, r58log = r58(text, ast, main_file)
            if r58log:
                profile, ast, main_file = reparse(text, "r58")
        text, r28log = r28(text, ast, main_file, cfg.get("enable_r43", True))
        if r28log:
            before = fl_values(ast)
            profile, ast, main_file = reparse(text, "r28")
            if fl_values(ast) != before:
                raise Reject("INTERNAL", "R28 changed the value of a floating literal")
        vmacros = None
        if cfg.get("enable_xc") and isa not in XC_ISAS:
            raise Reject("X-C", "enable_xc (vector out-parameter lowering) is supported for --isa " + "/".join(XC_ISAS) + " only")
        if cfg.get("enable_r29") or cfg.get("enable_r30") or cfg.get("enable_xc"):
            vmacros = dump_macros(cfg, profile, Path(main_file), preprocessed)
        r29log = []
        if cfg.get("enable_r29"):
            text, r29log = r29(cfg, text, ast, main_file, vmacros)
        if r29log:
            profile, ast, main_file = reparse(text, "r29")
        r21log = []
        if cfg.get("enable_r21"):
            text, r21log = r21(cfg, text, ast, main_file)
        if r21log:
            profile, ast, main_file = reparse(text, "r21")
        r42log = []
        if cfg.get("enable_xc"):
            text, r42log = r42(cfg, text, ast, main_file)
            if r42log:
                profile, ast, main_file = reparse(text, "r42")
        xclog, xcinfo = [], None
        if cfg.get("enable_xc"):
            text, xclog, xcinfo = xc(cfg, text, ast, main_file, vmacros, entry)
            if xclog:
                keep = LENIENT[0]
                LENIENT[0] = True
                try:
                    profile, ast, main_file = reparse(text, "xc")
                    text, r38log = r38(cfg, text, ast, main_file)
                    xclog = xclog + r38log
                    if r38log:
                        profile, ast, main_file = reparse(text, "xc-r38")
                    xc_postcheck(cfg, ast, main_file)
                    if R33_DROP[0]:
                        text, r20log2, r20_retained = r20(text, ast, main_file)
                        r20log += r20log2
                        if r20log2:
                            profile, ast, main_file = reparse(text, "xc-r20")
                            xc_postcheck(cfg, ast, main_file)
                finally:
                    LENIENT[0] = keep
        r22log = []
        if cfg.get("enable_xc"):
            pass
        elif cfg.get("enable_r30"):
            text, r22log = r30(cfg, text, ast, main_file, vmacros)
        elif isa != "hvx":
            text, r22log = r22(cfg, text, ast, main_file)
        if r22log:
            profile, ast, main_file = reparse(text, "r22")
    nlog = r53log + r40log + r39log + r56log + r55log + r59log + r60log + r61log + r62log + r63log + r64log + r65log + r66log + r41log + r20log + r25log + r45log + r44log + r52log + r48log + r49log + r51log + r23log + nlog + r58log + r28log + r29log + r21log + r42log + xclog + r22log
    if tupleops:
        # Temporary declarations served only to type-check intermediate sources.
        # Final pointer calls use the common library or the generated host header.
        for decl in ("void qcpo_tuple_get_uint32x2x2_t(uint32x2_t *dst, const uint32x2x2_t *src, int component);\n",
                     "void qcpo_tuple_set_uint32x2x2_t(uint32x2x2_t *dst, const uint32x2_t *src, int component);\n"):
            text = text.replace(decl, "")
    if isa not in ("rvv", "hvx"):
        res = {"tool": TOOL_VERSION, "isa": isa, "input": src.name,
               "input_sha256": hashlib.sha256(orig_text.encode("latin-1")).hexdigest(),
               "parse_profile": profile, "rewrites": nlog, "rejections": [],
               "output_sha256": hashlib.sha256(text.encode("latin-1")).hexdigest()}
        if preprocessed:
            res["r20_retained"] = r20_retained
        if VOCAB_ACCEPTED:
            res["r17b_vocabulary_accepted"] = list(VOCAB_ACCEPTED)
        if entry:
            res["r25_retained"] = r25_retained
        if xcinfo is not None:
            if tupleops:
                xcinfo["tuple_providers"] = tupleops
            res["xc"] = xcinfo
            return res, text, (gen_xc_header(xcinfo["ops"], xcinfo["copies"], isa, xcinfo.get("vindet", ()), tupleops), gen_xc_proto(xcinfo["ops"], xcinfo["copies"], xcinfo.get("vindet", ()), tupleops))
        return res, text, None
    low = Lowerer(text, main_file, cfg, ast, macros)
    low.log.extend(r12)
    low.log.extend(nlog)
    rejects = []
    fns = [n for n in kids(ast) if n.get("kind") == "FunctionDecl" and
           any(c.get("kind") == "CompoundStmt" for c in kids(n)) and
           n.get("loc", {}).get("_file", n.get("loc", {}).get("expansionLoc", {}).get("_file")) == main_file]
    for fn in fns:
        try:
            low.function(fn)
        except Reject as r:
            rejects.append({"function": fn.get("name"), "rule": r.rule, "message": r.message,
                            "line": low.line_of(r.node) if r.node else None})
    result = {"tool": TOOL_VERSION, "input": src.name,
              "input_sha256": hashlib.sha256(orig_text.encode("latin-1")).hexdigest(),
              "parse_profile": profile, "functions": [f["name"] for f in fns],
              "rejections": rejects}
    if isa == "hvx":
        result["isa"] = isa
    if cfg.get("hvx_typed_uvector"):
        result["hvx_typed_uvector"] = {"enabled": True, "view": "byte view: `*(HVX_UVector*)E` with E a pointer to a 16/64-bit integer type is lowered as an access "
                                       "through `(uint8_t*)E` / `(const uint8_t*)E` (qcp_p_{load,store}_<VT>_uint8_t)",
                                       "sites": len(low.r67_nodes)}
    if cfg.get("lp64_view"):
        result["lp64_view"] = {"enabled": True, "condition": "VEKTO-M-ilp32",
                               "meaning": "R66 judged integer widths by QCP's LP64 view of the HVX unit (size_t, uintptr_t, uint64_t 64-bit unsigned; ptrdiff_t, intptr_t, "
                                          "int64_t 64-bit signed) although Hexagon is ILP32; the package relies on [VEKTO-M-ilp32]",
                               "r66_rewrites_relying_on_it": sum(1 for e in nlog if e.get("rule") == "R66")}
    if preprocessed:
        result["r20_retained"] = r20_retained
    if entry:
        result["r25_retained"] = r25_retained
    if rejects:
        return result, None, None
    out = low.apply()
    if low.edits:
        out = f'#include "{header_name}"  /* inserted by rvv_ptr_lower */\n' + out
    def utf8(x):
        return x.encode("latin-1").decode("utf-8", "replace") if isinstance(x, str) else x
    result["rewrites"] = [{k: utf8(v) for k, v in e.items()} for e in low.log]
    result["rule_counts"] = {}
    for e in low.log:
        result["rule_counts"][e["rule"]] = result["rule_counts"].get(e["rule"], 0) + 1
    result["ptr_ops"] = [low.ops[k] for k in sorted(low.ops)]
    result["copy_types"] = sorted(low.copy_types)
    result["output_sha256"] = hashlib.sha256(out.encode()).hexdigest()
    return result, out, (gen_header(low.ops, low.copy_types, isa), gen_prototypes(low.ops, low.copy_types, isa))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("input")
    ap.add_argument("--out-dir", required=True)
    ap.add_argument("--config", default=str(HERE / "config.json"))
    ap.add_argument("--isa", choices=["rvv", "neon", "x86", "hvx"], default="rvv",
                    help="rvv: normalise + pointer-lower; neon/x86: normalise only")
    ap.add_argument("--preprocessed", action="store_true",
                    help="input is a self-contained preprocessed unit (gcc -E -P -CC with shim headers): "
                         "parsed alone, and R20 (drop unreferenced static inline functions) is applied")
    ap.add_argument("--entry", help="R25: keep only the call graph of this function (plus pinned and "
                                    "address-taken functions); applied to all ISAs, only when given")
    ap.add_argument("--lowered-input", action="store_true",
                    help="the input is this tool's own X-C output: accept calls of the undeclared qcpo_*/qcp_copy_* "
                         "library functions (re-running the tool on its output must change nothing)")
    ap.add_argument("--do-while-normalise", action="store_true",
                    help="R58 (opt-in): `do { S } while (C);` -> `while (1) { S if (!(C)) break; }` (QCP do-while crash workaround); "
                         "off by default so that historical outputs stay byte-identical")
    ap.add_argument("--alpha-rename-shadowed", action="store_true",
                    help="R59 (opt-in): rename block-scope locals that shadow a local or parameter of an enclosing scope to <name>__s<depth> "
                         "(QCP names cells by variable name); off by default so that historical outputs stay byte-identical")
    ap.add_argument("--brace-case-body", action="store_true",
                    help="R60 (opt-in): wrap the expression statement after a `case N:`/`default:` label in braces (R23 needs a direct "
                         "statement of a compound statement); off by default so that historical outputs stay byte-identical")
    ap.add_argument("--drop-vector-self-assign", action="store_true",
                    help="R61 (opt-in): delete the statement `v = v;` of an unqualified local vector variable (R32 rejects it; on the preprocessed "
                         "path an identity macro leaves exactly this); off by default so that historical outputs stay byte-identical")
    ap.add_argument("--drop-always-inline", action="store_true",
                    help="R62 (opt-in): delete __attribute__((__always_inline__)) on function definitions (QCP cannot parse it)")
    ap.add_argument("--drop-fallthrough-attr", action="store_true",
                    help="R63 (opt-in): turn the statement __attribute__((fallthrough)); into a null statement (QCP cannot parse it)")
    ap.add_argument("--local-aligned-sidefile", action="store_true",
                    help="R64 (opt-in): delete __attribute__((aligned(N))) on local arrays and record variable and N in <stem>.alignments.json")
    ap.add_argument("--unsigned-intptr-arith", action="store_true",
                    help="R65 (opt-in): `(intptr_t) p + e` with e unsigned and as wide as intptr_t -> `(uintptr_t) p + e` (QCP rejects the "
                         "pointer -> signed 64-bit conversion); off by default so that historical outputs stay byte-identical")
    ap.add_argument("--u64-conv-provider", action="store_true",
                    help="R66 (opt-in): `(ptrdiff_t|long long|int64_t) E` with E 64-bit unsigned -> qcp_conv_u64_s64(E) (QCP-017: QCP cannot translate "
                         "the conversion; the contract is in the common library); off by default so that historical outputs stay byte-identical")
    ap.add_argument("--trust-intrinsic-vocabulary", action="store_true",
                    help="R17b (opt-in, --isa x86 --preprocessed): R17/R45 accept a prototype-only `_mm*` callee that the x86 system intrinsic headers declare "
                         "and that only reads through a pointer-to-const; off by default")
    ap.add_argument("--lp64-view", action="store_true",
                    help="(--isa hvx only) judge integer widths for R66 by QCP's LP64 view of the HVX unit ([VEKTO-M-ilp32]): size_t/uintptr_t/uint64_t are "
                         "64-bit unsigned, ptrdiff_t/intptr_t/int64_t 64-bit signed, although Hexagon is ILP32; recorded in the result JSON; off by default")
    ap.add_argument("--hvx-typed-uvector", action="store_true",
                    help="R67 (opt-in, --isa hvx only): `*(HVX_UVector*)E` with E a pointer to a 16/64-bit integer type is lowered as an access through a byte pointer "
                         "(qcp_p_{load,store}_<VT>_uint8_t with a (uint8_t*) / (const uint8_t*) cast); recorded in the result JSON; off by default")
    a = ap.parse_args()
    LENIENT[0] = a.lowered_input
    cfg = json.loads(Path(a.config).read_text())
    if a.do_while_normalise:
        cfg["enable_r58"] = True
    if a.alpha_rename_shadowed:
        cfg["enable_r59"] = True
    if a.brace_case_body:
        cfg["enable_r60"] = True
    if a.drop_vector_self_assign:
        cfg["enable_r61"] = True
    if a.drop_always_inline:
        cfg["enable_r62"] = True
    if a.drop_fallthrough_attr:
        cfg["enable_r63"] = True
    if a.local_aligned_sidefile:
        cfg["enable_r64"] = True
    if a.unsigned_intptr_arith:
        cfg["enable_r65"] = True
    if a.u64_conv_provider:
        cfg["enable_r66"] = True
    if a.trust_intrinsic_vocabulary:
        cfg["enable_r17b"] = True
    if a.lp64_view:
        cfg["lp64_view"] = True
    if a.hvx_typed_uvector:
        cfg["hvx_typed_uvector"] = True
    out_dir = Path(a.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    stem = Path(a.input).stem
    try:
        result, out, header = lower_file(cfg, a.input, out_dir, isa=a.isa, preprocessed=a.preprocessed, entry=a.entry)
    except Reject as r:
        result, out, header = {"tool": TOOL_VERSION, "input": Path(a.input).name,
                               "rejections": [{"rule": r.rule, "message": r.message}]}, None, None
    if out is not None and cfg.get("enable_r64"):
        # R64: the alignment facts of the deleted `aligned(N)` attributes (the consumer turns them into assertions or contract premises)
        side = {"tool": TOOL_VERSION, "input": Path(a.input).name, "input_sha256": result.get("input_sha256"),
                "meaning": "each entry: the local array `variable` of `function` had __attribute__((aligned(alignment))); the attribute was deleted from the output",
                "alignments": list(ALIGN_RECORDS)}
        (out_dir / f"{stem}.alignments.json").write_text(json.dumps(side, indent=1) + "\n")
    if out is not None and any(e.get("rule") == "R53" for e in result.get("rewrites", [])):
        used = {e["provider"].removeprefix("qcp_floor_") for e in result["rewrites"] if e.get("rule") == "R53"}
        for kind in sorted(used):
            (out_dir / f"qcp_floor_{kind}_host.h").write_text(r53_host(kind))
            (out_dir / f"qcp_floor_{kind}.proto.h").write_text(R53_DECLS[kind])
    if out is not None and a.isa not in ("rvv", "hvx"):
        (out_dir / f"{stem}.normalized.c").write_bytes(out.encode("latin-1"))
        (out_dir / f"{stem}.normalization.json").write_text(json.dumps(result, indent=1, ensure_ascii=False) + "\n")
        if header:
            (out_dir / f"qcp_{a.isa}_ptr_ops.h").write_text(header[0])
            (out_dir / f"qcp_{a.isa}_ptr_ops.proto.h").write_text(header[1])
            (out_dir / f"{stem}.lowering.json").write_text(json.dumps(result, indent=1, ensure_ascii=False) + "\n")
        print(f"OK {Path(a.input).name} isa={a.isa} rewrites={len(result['rewrites'])}")
        return 0
    if out is not None:
        (out_dir / f"{stem}.lowered.c").write_bytes(out.encode("latin-1"))
        hname = json.loads(Path(a.config).read_text())["isa"]["hvx"]["ops_header"] if a.isa == "hvx" else "qcp_rvv_ptr_ops.h"
        (out_dir / hname).write_text(header[0])
        (out_dir / (hname[:-2] + ".proto.h")).write_text(header[1])
    (out_dir / f"{stem}.lowering.json").write_text(json.dumps(result, indent=1, ensure_ascii=False) + "\n")
    status = "REJECTED" if result.get("rejections") else "OK"
    print(f"{status} {Path(a.input).name} rewrites={len(result.get('rewrites', []))} "
          f"rejections={len(result.get('rejections', []))}")
    return 1 if result.get("rejections") else 0


if __name__ == "__main__":
    sys.exit(main())
