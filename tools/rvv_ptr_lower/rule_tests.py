#!/usr/bin/env python3
"""Unit tests of the rules R17, R20, R21, R22, R23, R25, R26 on small self-contained fixtures
(`--isa x86 --preprocessed`; R26 and the HVX cases use `--isa hvx` on plain kernel files). Each case states the expected outcome (rewrite or rejection).
usage: rule_tests.py [--out DIR]    exit code 0 = all cases as expected
"""
import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import rvv_ptr_lower as L  # noqa: E402

TYPES = """typedef struct { float s0, s1, s2, s3; } __m128;
typedef struct { float s0, s1, s2, s3, s4, s5, s6, s7; } __m256;
__m128 op(__m128 a, __m128 b);
__m128 op3(__m128 a, __m128 b, __m128 c);
__m128 id(__m128 a);
int cond(__m128 a);
void qcp_mm256_storeu_ps(float *p, const __m256 *a);
"""

CASES = []


def case(name, body, expect, check=None, pre=True, isa="x86", extra=()):
    """pre=True: preprocessed fixture (TYPES prelude, `--preprocessed`); pre=False: a plain
    kernel file parsed with the ISA profile (system headers available)."""
    CASES.append((name, (TYPES if pre else "") + body, expect, check, pre, isa, list(extra)))


def survivors(text):
    return sorted(re.findall(r"^(?:static\s+(?:inline\s+)?)?(?:int|void)\s+(\w+)\s*\(", text.split("/* END-TYPES */")[-1], re.M))


# ---- R20 -------------------------------------------------------------------
case("R20 unreferenced / chain / recursion / prototype deleted; non-static, non-inline, referenced kept",
     """/* END-TYPES */
static inline int dead_a(void) { return 1; }
static inline int dead_b(void) { return 2; }
static inline int dead_c(void) { return dead_b(); }
static inline int dead_rec(int n) { return n ? dead_rec(n - 1) : 0; }
static inline int dead_proto(void);
static inline int dead_proto(void) { return 3; }
static inline int keep_ref(void) { return 4; }
static inline int keep_fp(void) { return 5; }
static int keep_plain(void) { return 6; }
int keep_extern(void) { return 7; }
int (*gp)(void) = keep_fp;
int user(void) { return keep_ref() + keep_plain(); }
""", "ok", lambda t, rw: (
    sorted({e["function"] for e in rw if e["rule"] == "R20"}) ==
    ["dead_a", "dead_b", "dead_c", "dead_proto", "dead_rec"] and
    sorted(re.findall(r"\b(keep_\w+)\s*\(void\)\s*{", t)) == ["keep_extern", "keep_fp", "keep_plain", "keep_ref"] and
    "dead_" not in t))

def retained(js):
    return {r["function"]: r["reason"] for r in js["r20_retained"]}


case("R20 negative controls: constructor / destructor / used / retain / alias target / cleanup function are kept; only the dead one goes",
     """/* END-TYPES */
static inline void ctor(void) __attribute__((constructor));
static inline void ctor(void) {}
static inline __attribute__((destructor)) void dtor(void) {}
static inline __attribute__((used)) int usedf(void) { return 1; }
static inline __attribute__((retain)) int retf(void) { return 1; }
static inline int al_target(void) { return 0; }
int al_name(void) __attribute__((alias("al_target")));
static inline void clean_f(int *p) { (void)p; }
void g(void) { int x __attribute__((cleanup(clean_f))) = 0; (void)x; }
static inline int dead_one(void) { return 9; }
""", "ok", lambda t, rw, js: (
    [e["function"] for e in rw if e["rule"] == "R20"] == ["dead_one"] and
    set(retained(js)) == {"ctor", "dtor", "usedf", "retf", "al_target", "clean_f"} and
    "attribute: constructor" in retained(js)["ctor"] and
    "attribute: destructor" in retained(js)["dtor"] and
    "attribute: used" in retained(js)["usedf"] and
    "attribute: retain" in retained(js)["retf"] and
    "referenced by FunctionDecl al_name" in retained(js)["al_target"] and
    "referenced by FunctionDecl g" in retained(js)["clean_f"] and
    "dead_one" not in t))
case("R20 negative controls: referenced by call, address-of, function-pointer store, array initialiser; reference cycle kept",
     """/* END-TYPES */
static inline int by_call(void) { return 1; }
static inline int by_addr(void) { return 2; }
static inline int by_store(void) { return 3; }
static inline int by_init(void) { return 4; }
static inline int cyc_a(int n);
static inline int cyc_b(int n) { return n ? cyc_a(n - 1) : 0; }
static inline int cyc_a(int n) { return n ? cyc_b(n - 1) : 0; }
static inline int chain_leaf(void) { return 5; }
static inline int chain_mid(void) { return chain_leaf(); }
static inline int dead_top(void) { return chain_mid(); }
int (*tab[])(void) = { by_init };
int use(int (**out)(void)) { *out = by_store; (void)&by_addr; return by_call(); }
""", "ok", lambda t, rw, js: (
    sorted({e["function"] for e in rw if e["rule"] == "R20"}) == ["chain_leaf", "chain_mid", "dead_top"] and
    set(retained(js)) == {"by_call", "by_addr", "by_store", "by_init", "cyc_a", "cyc_b"} and
    "reference cycle kept conservatively" in retained(js)["cyc_a"] and
    "reference cycle kept conservatively" in retained(js)["cyc_b"] and
    "reference cycle" not in retained(js)["by_init"] and
    "chain_" not in t))

# ---- R17 (x86: the callee must be a builtin or declared in a system header) ---------
R17_BODY = """void f(float *out) {
  static const float tbl[8] = {1, 2, 3, 4, 5, 6, 7, 8};
  __m256 v = %s(tbl);
  _mm256_storeu_ps(out, v);
}
"""
case("R17 positive control: static const table passed to the system intrinsic _mm256_loadu_ps",
     R17_BODY % "_mm256_loadu_ps", "ok",
     lambda t, rw: sum(e["rule"] == "R17" for e in rw) == 1 and "static const float tbl" not in t, pre=False)
case("R17 rejected: user-defined function named _mm_my_load receives the table",
     "static inline __m256 _mm_my_load(const float *p) { return _mm256_loadu_ps(p); }\n" + R17_BODY % "_mm_my_load",
     "reject:STATIC", pre=False)
case("R17 rejected: _mm_ext only declared in the kernel file",
     "__m256 _mm_ext(const float *p);\n" + R17_BODY % "_mm_ext", "reject:STATIC", pre=False)

# ---- R21 -------------------------------------------------------------------
case("R21 declaration initialiser, assignment, expression statement, triple use",
     """void f(__m128 v, __m128 w) {
  __m128 r = op(v, v);
  r = op(r, r);
  op(v, v);
  r = op3(v, w, v);
  r = op3(v, v, v);
  r = op(v, w);
}
""", "ok", lambda t, rw: (
    sum(e["rule"] == "R21" and e["original"] == "" for e in rw) == 5 and
    len(re.findall(r"__m128 qcpv_dup\d+ = ", t)) == 6 and
    "op(v, w);" in t))
case("R21 is off for --isa neon (negative control: same-variable repeated argument is left alone)",
     """typedef struct { float s[4]; } float32x4_t;
float32x4_t vop(float32x4_t a, float32x4_t b);
void g(float32x4_t v) { float32x4_t r = vop(v, v); (void)r; }
""", "ok", lambda t, rw: not rw and "qcpv_dup" not in t, isa="neon")
case("R21 inside a nested block and loop body block",
     """void f(__m128 v) {
  for (int i = 0; i < 2; i++) { __m128 r = op(v, v); (void)r; }
}
""", "ok", lambda t, rw: len(re.findall(r"qcpv_dup", t)) == 2)
case("R21 rejected: nested call", "void f(__m128 v) { __m128 r = id(op(v, v)); (void)r; }\n", "reject:R21")
case("R21 rejected: call in an if condition", "void f(__m128 v) { if (cond(op(v, v))) { } }\n", "reject:R21")
case("R21 rejected: bare statement body of a loop", "void f(__m128 v) { for (int i = 0; i < 2; i++) op(v, v); }\n", "reject:R21")
case("R21 rejected: argument contains a call", "void f(__m128 v) { __m128 r = op3(v, id(v), v); (void)r; }\n", "reject:R21")

# ---- R22 -------------------------------------------------------------------
case("R22 wrapper call annotated; pure by-value function and pointer form untouched",
     """static inline void st(float* p, __m256 v) { qcp_mm256_storeu_ps(p, &v); }
static inline void st2(float* p, __m256 a, __m256 b) { qcp_mm256_storeu_ps(p, &a); qcp_mm256_storeu_ps(p + 8, &b); }
static inline __m256 pure(__m256 a) { return a; }
void f(float* o, __m256 x, __m256 y) {
  st(o, x);
  st2(o, x, y);
  __m256 z = pure(x);
  qcp_mm256_storeu_ps(o, &z);
}
""", "ok", lambda t, rw: (
    [e["rewritten"] for e in rw if e["rule"] == "R22"] == ["\n/*@ where v=&x */\n", "\n/*@ where a=&x, b=&y */\n"] and
    t.count("/*@") == 2))
case("R22 rejected: by-value argument is not a plain variable",
     """__m256 make(void);
static inline void st(float* p, __m256 v) { qcp_mm256_storeu_ps(p, &v); }
void f(float* o) { st(o, make()); }
""", "reject:R22")


# ---- R23 (`*p++` split; all ISAs) --------------------------------------------------
R23_POS = """#include <stdint.h>
#include <stdio.h>
static const int8_t buf[16] = {1, -2, 3, -4, 5, -6, 7, -8, 9, -10, 11, -12, 13, -14, 15, -16};
int f_decl(const int8_t* p) { const int8_t v = *p++; return v * 100 + p[0]; }
int f_assign(const int8_t* p) { int x; x = *p++; return x * 100 + p[0]; }
int f_postdec(const int8_t* p) { p += 4; int x = *p--; return x * 100 + p[0]; }
int f_preinc(const int8_t* p) { int x = *++p; return x * 100 + p[0]; }
int f_predec(const int8_t* p) { p += 4; int x = *--p; return x * 100 + p[0]; }
int f_assign_pre(const int8_t* p) { int x; x = *++p; return x * 100 + p[0]; }
int f_loop(const int8_t* p, int n) { int s = 0; do { const int8_t v = *p++; s += v; } while (--n != 0); return s * 100 + p[0]; }
int f_binop(const int8_t* p, int a) { int x = a + 2 * *p++; return x * 100 + p[0]; }
int f_cast(const int8_t* p) { long x = (long)*p++; return (int)x * 100 + p[0]; }
int f_paren(const int8_t* q) { const int8_t* p = q; int x = *(p++); return x * 100 + *p; }
int f_ptrptr(const int8_t* const* ids) { const int8_t* r = *ids; int x = *r++; return x * 100 + r[0]; }
int main(void) {
  const int8_t* b = buf;
  printf("%d %d %d %d %d %d %d %d %d %d %d\\n", f_decl(b), f_assign(b), f_postdec(b), f_preinc(b), f_predec(b + 1),
         f_assign_pre(b), f_loop(b, 3), f_binop(b, 7), f_cast(b), f_paren(b), f_ptrptr(&b));
  return 0;
}
"""


def exec_equal(orig, new):
    """Compile both programs with the host gcc and compare stdout and exit code."""
    outs = []
    with tempfile.TemporaryDirectory(prefix="r23exec_") as tmp:
        for tag, txt in (("o", orig), ("n", new)):
            c = Path(tmp) / (tag + ".c")
            c.write_text(txt)
            b = Path(tmp) / (tag + ".exe")
            try:
                r = subprocess.run(["gcc", "-O0", "-w", "-o", str(b), str(c)], capture_output=True, text=True, timeout=120)
                if r.returncode:
                    return False
                q = subprocess.run([str(b)], capture_output=True, text=True, timeout=60)
            except subprocess.TimeoutExpired:
                return False
            outs.append((q.returncode, q.stdout))
    return outs[0] == outs[1] and outs[0][1].strip() != ""


R23_LEFT = re.compile(r"\*\s*\(?\s*(?:\+\+|--)?\s*\w+\s*(?:\+\+|--)")
R23_LEFT2 = re.compile(r"\*\s*\(?\s*(?:\+\+|--)")


def r23_pos_check(orig):
    def chk(t, rw):
        r = [e for e in rw if e["rule"] == "R23"]
        ins = [e["rewritten"].strip() for e in r if e["original"] == ""]
        # 11 sites; each is two log entries (the operand edit and the inserted update)
        return (len(r) == 22 and len(ins) == 11 and not R23_LEFT.search(t) and not R23_LEFT2.search(t) and
                "const int8_t v = *p; p += 1;" in t and "x = *p; p += 1;" in t and
                "int x = *p; p -= 1;" in t and "p += 1; int x = *p;" in t and "p -= 1; int x = *p;" in t and
                "p += 1; x = *p;" in t and exec_equal(orig, t))
    return chk


case("R23 positive (x86): declaration, assignment, ++/-- prefix and postfix, cast, binary operand, parentheses, do-while body",
     R23_POS, "ok", r23_pos_check(R23_POS), pre=False)
case("R23 positive (neon profile): same fixture", R23_POS, "ok", r23_pos_check(R23_POS), pre=False, isa="neon")

R23_NEG_HEAD = "#include <stdint.h>\nextern const int8_t gbuf[4];\nconst int8_t* gp;\nstruct S { const int8_t* p; };\n"
for _name, _body in [
    ("p is a global", "int f(void) { int x = *gp++; return x; }"),
    ("p is a function-local static", "int f(void) { static const int8_t* sp = gbuf; int x = *sp++; return x; }"),
    ("p occurs again in the statement (initialiser)", "int f(const int8_t* p) { int x = *p++ + p[0]; return x; }"),
    ("p occurs again in the statement (assignment right-hand side)", "int f(const int8_t* p) { int x; x = *p++ * *p; return x; }"),
    ("p occurs again on the left-hand side", "int g(int* q, const int8_t* p) { q[*p] = *p++; return 0; }"),
    ("in an if condition", "int f(const int8_t* p) { int x = 0; if (*p++ > 0) { x = 1; } return x; }"),
    ("in a while condition", "int f(const int8_t* p) { int x = 0; while (*p++) { x++; } return x; }"),
    ("in a do-while condition", "int f(const int8_t* p) { int x = 0; do { x++; } while (*p++); return x; }"),
    ("in a for condition", "int f(const int8_t* p) { int x = 0; for (; *p++; ) { x++; } return x; }"),
    ("in a for initialiser", "int f(const int8_t* p) { int x = 0; for (int y = *p++; y < 3; y++) { x++; } return x; }"),
    ("unbraced if body", "int f(const int8_t* p, int n) { int x = 0; if (n) x = *p++; return x; }"),
    ("unbraced for body", "int f(const int8_t* p, int n) { int x = 0; for (int i = 0; i < n; i++) x = *p++; return x; }"),
    ("member expression operand", "int f(struct S* s) { int x = *s->p++; return x; }"),
    ("volatile pointer", "int f(const int8_t* volatile p) { int x = *p++; return x; }"),
    ("address of p taken in the function", "int f(const int8_t* p) { const int8_t** pp = &p; int x = *p++; return x + (**pp); }"),
    ("conditional operator arm", "int f(const int8_t* p, int n) { int x = n ? *p++ : 0; return x; }"),
    ("right operand of &&", "int f(const int8_t* p, int n) { int x = n && *p++; return x; }"),
    ("declarator without site next to one with", "int f(const int8_t* p) { int x = *p++, y = 5; return x + y; }"),
    ("return statement", "int f(const int8_t* p) { return *p++; }"),
    ("compound assignment", "int f(const int8_t* p) { int x = 0; x += *p++; return x; }"),
    ("bare expression statement", "void f(const int8_t* p) { *p++; }"),
    ("case label statement", "int f(const int8_t* p, int n) { int x = 0; switch (n) { case 1: x = *p++; break; } return x; }"),
    ("inside a macro expansion", "#define NEXT(q) (*q++)\nint f(const int8_t* p) { int x = NEXT(p); return x; }"),
]:
    case("R23 rejected: " + _name, R23_NEG_HEAD + _body + "\n", "reject:R23", pre=False)
case("R23 rejected (neon profile): p is a global", R23_NEG_HEAD + "int f(void) { int x = *gp++; return x; }\n",
     "reject:R23", pre=False, isa="neon")


# ---- R25 (`--entry`: keep only the call graph of the entry) --------------------------
def r25_removed(rw):
    return sorted({e["function"] for e in rw if e["rule"] == "R25"})


def r25_retained(js):
    return {r["function"]: r["reason"] for r in js["r25_retained"]}


ENTRY = ["--entry", "user"]
case("R25 positive: unreferenced (also non-static / non-inline), chains, recursion, prototypes are deleted; callees of the entry kept",
     """static inline int callee(int x) { return x + 1; }
static inline int callee2(int x);
static inline int callee2(int x) { return callee(x) + 2; }
int dead_extern(void) { return 1; }
static int dead_plain(void) { return 2; }
static inline int dead_b(void) { return 3; }
static inline int dead_c(void) { return dead_b(); }
static inline int dead_rec(int n) { return n ? dead_rec(n - 1) : 0; }
static inline int dead_proto(void);
static inline int dead_proto(void) { return 4; }
int user(int x) { return callee2(x); }
""", "ok", lambda t, rw, js: (
    r25_removed(rw) == ["dead_b", "dead_c", "dead_extern", "dead_plain", "dead_proto", "dead_rec"] and
    set(r25_retained(js)) == {"user", "callee", "callee2"} and
    r25_retained(js)["user"] == "entry" and
    r25_retained(js)["callee"] == "called from callee2" and
    sorted(re.findall(r"\b(\w+)\s*\(int x\)\s*[{;]", t)) == ["callee", "callee2", "callee2", "user"] and
    "dead" not in t), extra=ENTRY, pre=False)
case("R25 positive: reference cycle reachable from the entry is kept, unreachable cycle is deleted",
     """static inline int a(int n);
static inline int b(int n) { return n ? a(n - 1) : 0; }
static inline int a(int n) { return n ? b(n - 1) : 0; }
static inline int dx(int n);
static inline int dy(int n) { return n ? dx(n - 1) : 0; }
static inline int dx(int n) { return n ? dy(n - 1) : 0; }
int user(int n) { return a(n); }
""", "ok", lambda t, rw, js: (
    r25_removed(rw) == ["dx", "dy"] and set(r25_retained(js)) == {"user", "a", "b"} and "dx" not in t and "dy" not in t),
     extra=ENTRY, pre=False)
case("R25 negative controls: address taken (call-free reference, function-pointer store, array initialiser, global initialiser, cast) keeps the function and its callees",
     """static inline int leaf2(int x) { return x; }
static inline int leaf(int x) { return leaf2(x); }
static inline int by_store(int x) { return leaf(x); }
static inline int by_init(int x) { return x; }
static inline int by_glob(int x) { return x; }
static inline int by_addr(int x) { return x; }
static inline int by_cast(int x) { return x; }
static inline int dead_one(int x) { return x; }
int (*tab[])(int) = { by_init };
int (*gfp)(int) = by_glob;
int user(int (**out)(int)) { *out = by_store; (void)&by_addr; (void)(long)by_cast; return 0; }
""", "ok", lambda t, rw, js: (
    r25_removed(rw) == ["dead_one"] and
    set(r25_retained(js)) == {"user", "leaf", "leaf2", "by_store", "by_init", "by_glob", "by_addr", "by_cast"} and
    r25_retained(js)["leaf2"] == "called from leaf" and
    r25_retained(js)["by_store"].startswith("address taken or referenced outside a call") and
    r25_retained(js)["by_init"] == "address taken or referenced outside a call" and
    r25_retained(js)["by_glob"] == "address taken or referenced outside a call" and
    r25_retained(js)["leaf"] == "called from by_store" and
    "dead_one" not in t), extra=ENTRY, pre=False)
case("R25 negative controls: constructor / destructor / used / retain / weak / alias target / cleanup function are kept with their reason",
     """static inline void ctor(void) __attribute__((constructor));
static inline void ctor(void) {}
static inline __attribute__((destructor)) void dtor(void) {}
static inline __attribute__((used)) int usedf(void) { return 1; }
static inline __attribute__((retain)) int retf(void) { return 1; }
__attribute__((weak)) int weakf(void) { return 1; }
static inline int al_target(void) { return 0; }
int al_name(void) __attribute__((alias("al_target")));
static inline void clean_f(int *p) { (void)p; }
static inline void clean_dead(int *p) { (void)p; }
static inline int dead_one(void) { return 9; }
static inline int dead_user(void) { int y __attribute__((cleanup(clean_dead))) = 0; return y; }
int user(void) { int x __attribute__((cleanup(clean_f))) = 0; return x; }
""", "ok", lambda t, rw, js: (
    r25_removed(rw) == ["dead_one", "dead_user"] and
    set(r25_retained(js)) == {"user", "ctor", "dtor", "usedf", "retf", "weakf", "al_target", "clean_f", "clean_dead"} and
    r25_retained(js)["clean_dead"] == "address taken or referenced outside a call" and
    "attribute: constructor" in r25_retained(js)["ctor"] and
    "attribute: destructor" in r25_retained(js)["dtor"] and
    "attribute: used" in r25_retained(js)["usedf"] and
    "attribute: retain" in r25_retained(js)["retf"] and
    "attribute: weak" in r25_retained(js)["weakf"] and
    "dead_one" not in t), extra=ENTRY, pre=False)
case("R25 rejected: the entry function is not defined in the input", "int other(void) { return 1; }\n", "reject:R25",
     extra=["--entry", "user"], pre=False)
case("R25 is off without --entry (negative control: unreferenced functions are kept)",
     """int dead_extern(void) { return 1; }
int user(void) { return 0; }
""", "ok", lambda t, rw, js: not any(e["rule"] == "R25" for e in rw) and "dead_extern" in t and "r25_retained" not in js, pre=False)


# ---- R26 (HVX lane-0 pun `*(T *)&v`) and the HVX front end ----------------------------
HVX_HEAD = """#include <stdint.h>
#include <hexagon_types.h>
#include <hvx_hexagon_protos.h>
#include <hexagon_protos.h>
"""


def r26_log(rw):
    return [e for e in rw if e["rule"] == "R26"]


case("R26 positive (hvx): lane 0 of a local vector read as char class and as the element type; parenthesised; in an expression",
     HVX_HEAD + """int f(const int8_t* p) {
  HVX_Vector v = Q6_V_vsplat_R(*p);
  int8_t a = *(int8_t*)&v;
  uint8_t b = *(uint8_t*)&v;
  char c = *(char*)&v;
  long d = *(long*)&v;
  int e = (int)(*((int8_t*)&v));
  return a + b + c + (int)d + e;
}
int g(const int8_t* q) {
  const HVX_Vector w = Q6_V_vsplat_R(*q);
  HVX_VectorPair pr = Q6_W_vcombine_VV(w, w);
  return *(uint8_t*)&w + *(int8_t*)&pr;
}
""", "ok", lambda t, rw, js: (
    len(r26_log(rw)) == 7 and
    "qcp_p_lane0_HVX_Vector_int8_t(&v)" in t and "qcp_p_lane0_HVX_Vector_uint8_t(&v)" in t and "qcp_p_lane0_HVX_Vector_long(&v)" in t and "qcp_p_lane0_HVX_Vector_char(&v)" in t and
    "qcp_p_lane0_HVX_Vector_uint8_t(&w)" in t and "qcp_p_lane0_HVX_VectorPair_int8_t(&pr)" in t and
    not re.search(r"\*\s*\(\s*(?:u?int8_t|char|long)\s*\*\s*\)\s*&", t) and
    all(e["original"].startswith("*") for e in r26_log(rw))), pre=False, isa="hvx")

R26_NEG_BODIES = [
    ("vector parameter (already rejected by VECPARAM)", "int f(HVX_Vector v) { return *(int8_t*)&v; }", "VECPARAM"),
    ("function-local static vector (already rejected by STATIC)", "int f(const int8_t* p) { static HVX_Vector v; v = Q6_V_vsplat_R(*p); return *(int8_t*)&v; }", "STATIC"),
    ("global vector", "HVX_Vector gv;\nint f(const int8_t* p) { gv = Q6_V_vsplat_R(*p); return *(int8_t*)&gv; }", "ADDROF"),
    ("volatile local vector", "int f(const int8_t* p) { volatile HVX_Vector v = Q6_V_vsplat_R(*p); return *(int8_t*)&v; }", "ADDROF"),
    ("target type is neither a char class nor the element type", "int f(const int8_t* p) { HVX_Vector v = Q6_V_vsplat_R(*p); return *(int16_t*)&v; }", "ADDROF"),
    ("target type int32_t (the element type is long)", "int f(const int8_t* p) { HVX_Vector v = Q6_V_vsplat_R(*p); return *(int32_t*)&v; }", "ADDROF"),
    ("target is a float", "float f(const int8_t* p) { HVX_Vector v = Q6_V_vsplat_R(*p); return *(float*)&v; }", "ADDROF"),
    ("offset form `*((T*)&v + 1)`", "int f(const int8_t* p) { HVX_Vector v = Q6_V_vsplat_R(*p); return *((int8_t*)&v + 1); }", "ADDROF"),
    ("array form `((T*)&v)[0]`", "int f(const int8_t* p) { HVX_Vector v = Q6_V_vsplat_R(*p); return ((int8_t*)&v)[0]; }", "ADDROF"),
    ("pointer form `*(T*)(&v)` through an intermediate pointer variable", "int f(const int8_t* p) { HVX_Vector v = Q6_V_vsplat_R(*p); int8_t* q = (int8_t*)&v; return *q; }", "ADDROF"),
    ("write through the pun", "void f(const int8_t* p) { HVX_Vector v = Q6_V_vsplat_R(*p); *(int8_t*)&v = 5; }", "R26"),
    ("compound write through the pun", "void f(const int8_t* p) { HVX_Vector v = Q6_V_vsplat_R(*p); *(int8_t*)&v += 5; }", "R26"),
    ("increment through the pun", "void f(const int8_t* p) { HVX_Vector v = Q6_V_vsplat_R(*p); (*(int8_t*)&v)++; }", "R26"),
    ("address of the pun result", "int8_t* f(const int8_t* p) { HVX_Vector v = Q6_V_vsplat_R(*p); return &*(int8_t*)&v; }", "R26"),
    ("plain address of a vector passed to a function", "void h(HVX_Vector* q);\nvoid f(const int8_t* p) { HVX_Vector v = Q6_V_vsplat_R(*p); h(&v); }", "ADDROF"),
    ("pun of a scalar is not touched but a second plain &v is rejected", "int f(const int8_t* p) { HVX_Vector v = Q6_V_vsplat_R(*p); HVX_Vector* q = &v; return *(int8_t*)&v + (q != 0); }", "ADDROF"),
]
for _name, _body, _rule in R26_NEG_BODIES:
    case("R26 rejected (hvx): " + _name, HVX_HEAD + _body + "\n", "reject:" + _rule, pre=False, isa="hvx")

case("R26 not applied (hvx): `*(char*)&x` on a scalar variable is left untouched",
     HVX_HEAD + "int f(int x) { int y = x + 1; return *(char*)&y; }\n", "ok",
     lambda t, rw, js: not r26_log(rw) and "return *(char*)&y;" in t, pre=False, isa="hvx")
HVX_R25 = HVX_HEAD + """static inline HVX_Vector dead_helper(HVX_Vector a, HVX_Vector b) { return Q6_Vb_vmax_VbVb(a, b); }
int8_t user(const int8_t* p) {
  HVX_Vector v = Q6_V_vsplat_R(*p);
  return *(int8_t*)&v;
}
"""
case("R25 (hvx): a dead function with vector parameter and return is deleted; the entry lowers", HVX_R25, "ok",
     lambda t, rw, js: (r25_removed(rw) == ["dead_helper"] and "dead_helper" not in t and
                        set(r25_retained(js)) == {"user"} and len(r26_log(rw)) == 1),
     pre=False, isa="hvx", extra=ENTRY)
case("R25 (hvx) negative control: without --entry the same input is rejected (VECPARAM)", HVX_R25, "reject:VECPARAM",
     pre=False, isa="hvx")
case("HVX positive: Q6 macro call, vector copy, load through a char pointer, lane-0 read, 2-operand op with a pointer result",
     HVX_HEAD + """int8_t f(const int8_t* p, const int8_t* q) {
  HVX_Vector a = *((const HVX_UVector*)p);
  HVX_Vector b = Q6_V_vsplat_R(*q);
  HVX_Vector c = Q6_Vb_vmax_VbVb(a, b);
  HVX_Vector d = c;
  return *(int8_t*)&d;
}
""", "ok", lambda t, rw, js: (
    "qcp_p_load_HVX_UVector_int8_t" in t and
    "qcp_p_Q6_V_vsplat_R" in t and "qcp_p_Q6_Vb_vmax_VbVb" in t and "qcp_p_copy_HVX_Vector" in t and
    "qcp_p_lane0_HVX_Vector_int8_t(&d)" in t and len(r26_log(rw)) == 1), pre=False, isa="hvx")
case("HVX rejected: vector load through an int16 pointer (the pointee must be a char class, void or, since v1.22 (R54), uint32_t/int/float)",
     HVX_HEAD + "int f(const int16_t* p) { HVX_Vector a = *((const HVX_UVector*)p); return *(int8_t*)&a; }\n",
     "reject:VECEXPR", pre=False, isa="hvx")

# ---- R27: empty-template asm with input operands only ------------------------------------------
R27_POS = r"""#include <stdio.h>
#define FORCE(x) __asm volatile("" ::"m"(x));
#define FORCE_NOSEMI(x) __asm__ volatile("" : : "r"(x))
#define FORCE_CONT(x) \
  __asm__ ("" :: "m"(x), \
           "r"((x) + 1)) ;
#define FORCE_MULTI(x, y) __asm volatile("" ::"m"(x), "m"(y));
static float arr[4] = {1, 2, 3, 4};
struct S { int a; float b[2]; };
int f1(int n) { int b = n * 3 + 1; FORCE(b); return b; }
int f2(int n) { int b = n + 5; FORCE(b) return b * 2; }
int f3(int n) { int b = n; if (n > 2) FORCE_NOSEMI(b); else b = 7; return b; }
int f4(int n) { int b = n * 2; FORCE_CONT(b); return b; }
int f5(int n) { int b = n, c = n + 1; FORCE_MULTI(b, c); return b + c; }
int f6(int n) { int b = n; FORCE (b); return b; }
int f7(int n) { struct S s = {n, {1.5f, 2.5f}}; FORCE(s.b[1]); FORCE(arr[n & 3]); return s.a + (int)s.b[1]; }
int f8(int n) {
  int b = n;
  asm volatile("" :: "m"(b));
  __asm__("" ::"r"(b));
  __asm__ __volatile__("" : : "m"(b));
  __asm("" :: "m"(b));
  return b;
}
int f9(int n) { int b = n; if (n > 2) FORCE(b) else b = 9; return b; }
int f10(int n) { int b = n; if (n > 2) asm volatile("" :: "m"(b)); else b += 4; return b; }
int main(void) {
  printf("%d %d %d %d %d %d %d %d\n", f1(4), f2(4), f3(4), f4(4), f5(4), f6(4), f7(4), f8(4));
  printf("%d %d %d\n", f3(1), f1(0), f7(2));
  printf("%d %d %d %d\n", f9(1), f9(5), f10(1), f10(5));
  return 0;
}
"""


def r27_events(rw):
    return [e for e in rw if e["rule"] == "R27"]


def no_asm_outside_defines(t):
    code = re.sub(r"/\*.*?\*/", " ", t, flags=re.S).replace("\\\n", " ")
    return not re.search(r"\b(?:asm|__asm__|__asm)\b", "\n".join(l for l in code.splitlines() if not l.lstrip().startswith("#define")))


case("R27 positive: macro and plain forms, asm/__asm__/__asm, volatile spellings, several operands, continuation lines",
     R27_POS, "ok", lambda t, rw: (len(r27_events(rw)) == 14 and not [e for e in rw if e["rule"] == "R14"] and
                                   no_asm_outside_defines(t) and "else b = 7;" in t and exec_equal(R27_POS, t)),
     pre=False)
R27_R14 = r"""#define FORCE(x) __asm volatile("" ::"m"(x));
int f(int n) { int b = n + 1; __asm__ volatile(".balign 16"); FORCE(b); return b; }
"""
case("R27 positive: an alignment-only asm is still R14, the empty asm is R27", R27_R14, "ok",
     lambda t, rw: (len(r27_events(rw)) == 1 and len([e for e in rw if e["rule"] == "R14"]) == 1 and
                    no_asm_outside_defines(t)), pre=False)
R27_REDEF = r"""#include <stdio.h>
#define FORCE(x) __asm volatile("" ::"m"(x));
int f(int n) { int b = n * 3; FORCE(b); return b; }
#undef FORCE
#define FORCE(x) (void)(x)
int g(int n) { int b = n * 5; FORCE(b); return b; }
int main(void) { printf("%d %d\n", f(3), g(3)); return 0; }
"""
case("R27 positive: the macro is redefined after the use (the definition at the use site decides)", R27_REDEF, "ok",
     lambda t, rw: len(r27_events(rw)) == 1 and "FORCE(b); return b; }\nint main" in t and exec_equal(R27_REDEF, t), pre=False)
R27_PP = """int f(int n) { int b = n + 1; __asm volatile("" ::"m"(b)); return b; }
"""
case("R27 positive (preprocessed unit): the plain statement form", R27_PP, "ok",
     lambda t, rw: len(r27_events(rw)) == 1 and "asm" not in t.replace("R27: empty asm removed", ""), pre=True)
R27_ISA = r"""#define FORCE(x) __asm volatile("" ::"m"(x));
int f(int n) { int b = n + 1; FORCE(b); __asm volatile("" :: "r"(b)); return b; }
"""
case("R27 positive (neon profile): macro and plain forms", R27_ISA, "ok",
     lambda t, rw: len(r27_events(rw)) == 2 and no_asm_outside_defines(t), pre=False, isa="neon")
case("R27 positive (hvx profile): macro and plain forms", R27_ISA, "ok",
     lambda t, rw, js: len(r27_events(rw)) == 2 and no_asm_outside_defines(t), pre=False, isa="hvx")


def r27_neg(tag, name, defs, body, rule="ASM"):
    case(f"R27 rejected {tag}: {name}",
         "#include <stdio.h>\n" + defs + "\nvolatile int vg;\nint g;\nint h(void);\n"
         "int f(int n) { int b = n; " + body + " return b; }\n", "reject:" + rule, pre=False)


R27_FORCE = '#define FORCE(x) __asm volatile("" ::"m"(x));'
r27_neg("01", "non-empty template", "", '__asm volatile("nop" :: "m"(b));')
r27_neg("02", "output operand", "", '__asm volatile("" : "=m"(b) : "m"(n));')
r27_neg("03", "clobber list", "", '__asm volatile("" :: "m"(b) : "memory");')
r27_neg("04", "asm goto with a label list", "", '__asm goto("" :: "m"(b) :: lbl); lbl: ;')
r27_neg("05", "no operands at all", "", '__asm volatile("");')
r27_neg("05b", "empty input list", "", '__asm volatile("" ::);')
r27_neg("06", "operand with a side effect (b++)", "", '__asm volatile("" :: "r"(b++));')
r27_neg("07", "operand that calls a function", "", '__asm volatile("" :: "r"(h()));')
r27_neg("08", "operand that assigns", "", '__asm volatile("" :: "r"(b = 3));')
r27_neg("09", "volatile object as a memory operand", "", '__asm volatile("" :: "m"(vg));')
r27_neg("10", "volatile object read through a register operand", "", '__asm volatile("" :: "r"(vg));')
r27_neg("11", "comment inside the asm statement", "", '__asm volatile("" :: "m"(b) /* c */);')
r27_neg("12", "macro body has another statement before the asm", '#define BOTH(x) (x)++; __asm volatile("" :: "m"(x));',
        "BOTH(b);", "MACRO")
r27_neg("13", "macro body has another statement after the asm", '#define BOTH(x) __asm volatile("" :: "m"(x)); (x)++;',
        "BOTH(b);", "MACRO")
r27_neg("14", "asm comes from an inner macro of an outer macro with more statements",
        R27_FORCE + "\n#define OUTER(x) FORCE(x) (x)++;", "OUTER(b);", "MACRO")
r27_neg("15", "macro invocation inside the argument of another macro", R27_FORCE + "\n#define WRAP(s) s", "WRAP(FORCE(b))", "MACRO")
r27_neg("16", "object-like macro", '#define FR __asm volatile("" :: "m"(g));', "FR", "MACRO")
r27_neg("17", "statement assembled from two macros",
        '#define PART_A(z) __asm volatile("" ::\n#define PART_B(w) "m"(w));', "PART_A(0) PART_B(b)", "MACRO")
r27_neg("18", "operand with a side effect inside a macro", '#define FORCE_R(x) __asm volatile("" ::"r"(x));', "FORCE_R(b++);")
r27_neg("19", "macro whose template is not empty", '#define FORCE_N(x) __asm volatile("nop" ::"m"(x));', "FORCE_N(b);", "MACRO")


exec(compile((HERE / "rule_tests_v19.py").read_text(), str(HERE / "rule_tests_v19.py"), "exec"))   # R28 / R29 / R30 fixtures
exec(compile((HERE / "rule_tests_v110.py").read_text(), str(HERE / "rule_tests_v110.py"), "exec"))   # X-C: R24 / R31 / R32 fixtures
exec(compile((HERE / "rule_tests_v111.py").read_text(), str(HERE / "rule_tests_v111.py"), "exec"))   # R23b / R33 / NEON R29 fixtures
exec(compile((HERE / "rule_tests_v111b.py").read_text(), str(HERE / "rule_tests_v111b.py"), "exec"))   # R33 / R20 widening / R31 record fixtures
exec(compile((HERE / "rule_tests_v111c.py").read_text(), str(HERE / "rule_tests_v111c.py"), "exec"))   # NEON R29 fixtures
exec(compile((HERE / "rule_tests_v111d.py").read_text(), str(HERE / "rule_tests_v111d.py"), "exec"))   # R37 (HVX vector store) fixtures
exec(compile((HERE / "rule_tests_v112.py").read_text(), str(HERE / "rule_tests_v112.py"), "exec"))   # X-C for NEON (R38, pointer-form exemption, pure_extra) fixtures
exec(compile((HERE / "rule_tests_v1121.py").read_text(), str(HERE / "rule_tests_v1121.py"), "exec"))   # G-R24w, R35, R36 fixtures
exec(compile((HERE / "rule_tests_v113.py").read_text(), str(HERE / "rule_tests_v113.py"), "exec"))   # G1, R34, R39, R40, R41, R42 fixtures
exec(compile((HERE / "rule_tests_v114.py").read_text(), str(HERE / "rule_tests_v114.py"), "exec"))   # R46, R45, R44, R43 fixtures
exec(compile((HERE / "rule_tests_v114b.py").read_text(), str(HERE / "rule_tests_v114b.py"), "exec"))   # R44, R43 fixtures (part 2)
exec(compile((HERE / "rule_tests_v115.py").read_text(), str(HERE / "rule_tests_v115.py"), "exec"))   # R47 fixtures
exec(compile((HERE / "rule_tests_v116.py").read_text(), str(HERE / "rule_tests_v116.py"), "exec"))   # R48 fixtures
exec(compile((HERE / "rule_tests_v117.py").read_text(), str(HERE / "rule_tests_v117.py"), "exec"))   # R49 fixtures
exec(compile((HERE / "rule_tests_v118.py").read_text(), str(HERE / "rule_tests_v118.py"), "exec"))   # R51 fixtures

exec(compile((HERE / "rule_tests_v119.py").read_text(), str(HERE / "rule_tests_v119.py"), "exec"))

TOOL_TIMEOUT = 120                 # seconds per tool subprocess (supervisor notice 2026-11-07: mutants must not hang or eat memory)
TOOL_AS = 8 * 1024 ** 3            # address-space cap per tool subprocess


def _cap():
    import resource
    resource.setrlimit(resource.RLIMIT_AS, (TOOL_AS, TOOL_AS))


def run_tool(cmd):
    """Run one tool subprocess under a 120 s timeout and an 8 GiB cap; raises ToolLimit on timeout, a memory error or a crash by signal."""
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, env=L.clang_env(), timeout=TOOL_TIMEOUT, preexec_fn=_cap)
    except subprocess.TimeoutExpired:
        raise ToolLimit(f"TIMEOUT: the tool did not finish within {TOOL_TIMEOUT} s")
    if p.returncode < 0 or "MemoryError" in p.stderr or "std::bad_alloc" in p.stderr or "out of memory" in p.stderr.lower():
        raise ToolLimit(f"OOM/CRASH: rc={p.returncode} {p.stderr[-200:]}")
    return p


exec(compile((HERE / "rule_tests_v120.py").read_text(), str(HERE / "rule_tests_v120.py"), "exec"))

exec(compile((HERE / "rule_tests_v121.py").read_text(), str(HERE / "rule_tests_v121.py"), "exec"))

exec(compile((HERE / "rule_tests_v122.py").read_text(), str(HERE / "rule_tests_v122.py"), "exec"))   # R54 / R55 / R56 / R57 fixtures

class ToolLimit(Exception):
    pass


def run_case(name, text, expect, check, pre, isa, extra, work):
    d = work / re.sub(r"\W+", "_", name)[:50]
    d.mkdir(parents=True, exist_ok=True)
    src = d / "t.c"
    src.write_text(text)
    out1, out2 = d / "o1", d / "o2"
    flags = ["--isa", isa] + (["--preprocessed"] if pre else []) + extra
    hvx = isa in ("hvx", "rvv")
    stem = "t.lowered.c" if hvx else "t.normalized.c"
    jname = "t.lowering.json" if hvx else "t.normalization.json"
    cmd = [sys.executable, "-I", str(HERE / "rvv_ptr_lower.py"), str(src)] + flags
    try:
        p1 = run_tool(cmd + ["--out-dir", str(out1)])
    except ToolLimit as e:
        return False, str(e)
    if expect.startswith("reject:"):
        rule = expect.split(":")[1]
        js = json.loads((out1 / "t.lowering.json").read_text()) if (out1 / "t.lowering.json").exists() else {}
        if not js and (out1 / "t.normalization.json").exists():
            js = json.loads((out1 / "t.normalization.json").read_text())
        ok = p1.returncode == 1 and any(r.get("rule") == rule for r in js.get("rejections", []))
        return ok, (js.get("rejections") or p1.stdout + p1.stderr)
    if p1.returncode:
        return False, p1.stdout + p1.stderr
    norm = (out1 / stem).read_text()
    js = json.loads((out1 / jname).read_text())
    rw = js["rewrites"]
    nargs = check.__code__.co_argcount
    ok = check(norm, rw, js, out1) if nargs == 4 else check(norm, rw, js) if nargs == 3 else check(norm, rw)
    try:
        p2 = run_tool(cmd + ["--out-dir", str(out2)])
    except ToolLimit as e:
        return False, str(e)
    ok = ok and p2.returncode == 0 and (out2 / stem).read_text() == norm
    if hvx:
        return ok, ""
    if name.startswith("R33 negative control: the entry"):   # the entry is a wrapper that the second pass (no --entry) would delete by R20
        return ok, ""
    # idempotence: second pass over the output rewrites nothing
    d3 = d / "o3"
    (d / "t2.c").write_text(norm)
    try:
        p3 = run_tool([sys.executable, "-I", str(HERE / "rvv_ptr_lower.py"), str(d / "t2.c")] + [f for f in flags if f not in extra or f == "--preprocessed"] + (["--config", extra[extra.index("--config") + 1]] if "--config" in extra else []) +
                      (["--lowered-input"] if (out1 / "qcp_x86_ptr_ops.h").exists() or (out1 / "qcp_neon_ptr_ops.h").exists() else []) +
                      ["--out-dir", str(d3)])
    except ToolLimit as e:
        return False, str(e)
    ok = ok and p3.returncode == 0 and not json.loads((d3 / "t2.normalization.json").read_text())["rewrites"]
    return ok, ""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out")
    ap.add_argument("--only", action="append", default=[], help="run only the cases whose name starts with one of these prefixes")
    a = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="rule_tests_") as tmp:
        work = Path(a.out).resolve() if a.out else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        bad = 0
        for name, text, expect, check, pre, isa, extra in CASES:
            if a.only and not any(name.startswith(o) for o in a.only):
                continue
            try:
                ok, info = run_case(name, text, expect, check, pre, isa, extra, work)
            except ToolLimit as e:
                ok, info = False, str(e)
            print("PASS" if ok else "FAIL", name, "" if ok else info)
            bad += not ok
    n = len(CASES) if not a.only else sum(any(c[0].startswith(o) for o in a.only) for c in CASES)
    print(f"{n - bad}/{n} cases as expected")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
