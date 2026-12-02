"""Fixtures of the v1.10 rules R24 / R31 / R32 (X-C, x86 vector out-parameter lowering). Exec'd by rule_tests.py after
rule_tests_v19.py: uses its `case`, `CASES`, `Path`, `re`, `json`, `subprocess`, `tempfile`, `HERE`, `L`, `ev`, `code_only`."""

XC_HEAD = r"""#include <immintrin.h>
#include <stdio.h>
#include <string.h>
"""
XC_MAIN = r"""
static void show(const float* p, int n) { for (int i = 0; i < n; i++) { unsigned u; memcpy(&u, p + i, 4); printf("%08x ", u); } printf("\n"); }
int main(void) {
  float in[40], out[40];
  for (int i = 0; i < 40; i++) { in[i] = (float)(i * 3 - 20) * 0.37f; out[i] = 0; }
  k(in, out, 5);
  show(out, 40);
  return 0;
}
"""


def xfx(body, defs="", main=True, pre=""):
    return (XC_HEAD + defs + "void k(const float* in, float* out, int n) {\n  __m256 a = _mm256_loadu_ps(in);\n"
            "  __m256 b = _mm256_loadu_ps(in + 8);\n  __m256 r = a;\n" + body + "\n}\n" + (XC_MAIN if main else ""))


def exec_equal_xc(orig, new, js, alias=True):
    """Host gcc (AVX2/FMA): original vs lowered program; the lowered one is compiled against the generated host header
    (-DQCP_XC_ALIASCHECK makes aliased out/in storage abort, as the contract library's separating conjunction forbids)."""
    hdr = L.gen_xc_header(js["xc"]["ops"], js["xc"]["copies"])
    outs = []
    with tempfile.TemporaryDirectory(prefix="xcexec_") as tmp:
        for tag, txt in (("o", orig), ("n", hdr + new)):
            c = Path(tmp) / (tag + ".c")
            c.write_text(txt)
            b = Path(tmp) / (tag + ".exe")
            r = subprocess.run(["gcc", "-O1", "-mavx2", "-mfma", "-w", "-ffp-contract=off"] + (["-DQCP_XC_ALIASCHECK"] if alias and tag == "n" else []) +
                               ["-o", str(b), str(c)], capture_output=True, text=True)
            if r.returncode:
                return False
            q = subprocess.run([str(b)], capture_output=True, text=True)
            outs.append((q.returncode, q.stdout))
    return outs[0] == outs[1] and outs[0][1].strip() != ""


def run_lowered(new, js, alias=True):
    hdr = L.gen_xc_header(js["xc"]["ops"], js["xc"]["copies"])
    with tempfile.TemporaryDirectory(prefix="xcrun_") as tmp:
        c = Path(tmp) / "n.c"
        c.write_text(hdr + new)
        b = Path(tmp) / "n.exe"
        r = subprocess.run(["gcc", "-O1", "-mavx2", "-w", "-DQCP_XC_ALIASCHECK", "-o", str(b), str(c)], capture_output=True, text=True)
        if r.returncode:
            return None
        return subprocess.run([str(b)], capture_output=True, text=True).returncode


def k_text(t):
    i = t.index("void k(")
    return code_only(t[i:t.index("static void show")] if "static void show" in t else t[i:])


def no_byvalue(t):
    """No by-value vector initialiser/argument/result is left in the lowered text (comments removed)."""
    c = code_only(t)
    return not re.search(r"__m(?:128|256)\w* \w+ = ", c) and not re.search(r"\b_mm(?:256)?_\w+\([^;]*\b(?:a|b|r|c|d|m)\b[,)]", re.sub(r"qcpo_\w+\([^;]*;", "", c)
                                                                       .replace("sizeof", ""))


# ---- R31 / R32 positive -------------------------------------------------------------
XC_P1 = xfx(r"""  __m256 c = _mm256_add_ps(a, b);
  r = _mm256_mul_ps(c, b);
  r = _mm256_add_ps(r, c);
  a = b;
  __m256 d = a;
  int mm = _mm256_movemask_ps(d);
  _mm256_storeu_ps(out, r);
  _mm256_storeu_ps(out + 8, _mm256_set1_ps((float)mm));
  __m256 m = _mm256_cmp_ps(c, d, _CMP_LT_OQ);
  _mm256_storeu_ps(out + 16, m);
  __m128 lo = _mm256_castps256_ps128(r);
  _mm_storeu_ps(out + 24, lo);
  __m256 e = _mm256_setzero_ps();
  _mm256_storeu_ps(out + 28, _mm256_add_ps(e, r));""")


def xc_p1(t, rw, js):
    k = k_text(t)
    ops = {o["name"]: o for o in js["xc"]["ops"]}
    return (re.search(r"__m256 c;\s*qcpo__mm256_add_ps\(&c, &a, &b\);", k) and
            re.search(r"\n  qcpo__mm256_mul_ps\(&r, &c, &b\);", k) and
            re.search(r"__m256 (qcpv_t\d+);\s*qcpo__mm256_add_ps\(&\1, &r, &c\);\s*qcp_copy___m256\(&r, &\1\);", k) and
            re.search(r"\n  qcp_copy___m256\(&a, &b\);", k) and
            re.search(r"__m256 d;\s*qcp_copy___m256\(&d, &a\);", k) and
            "int mm = qcpo__mm256_movemask_ps(&d);" in k and
            "qcpo__mm256_storeu_ps(out, &r);" in k and
            "qcpo__mm256_cmp_ps(&m, &c, &d, _CMP_LT_OQ);" in k and
            re.search(r"__m256 qcpv_h\d+;\s*qcpo__mm256_set1_ps\(&qcpv_h\d+, \(float\)qcpv_h\d+\);", k) is None and
            re.search(r"qcpo__mm256_set1_ps\(&(qcpv_h\d+), \(float\)mm\);\s*qcpo__mm256_storeu_ps\(out \+ 8, &\1\);", k) and
            re.search(r"qcpo__mm256_castps256_ps128\(&lo, &r\);", k) and
            re.search(r"qcpo__mm256_setzero_ps\(&e\);", k) and
            len(ev(rw, "R31")) >= 14 and len(ev(rw, "R32")) == 3 and
            ops["qcpo__mm256_cmp_ps"]["params"][2] == {"role": "scalar", "type": "int"} and
            ops["qcpo__mm256_cmp_ps"]["params"][0] == {"role": "vec-in", "type": "__m256"} and
            ops["qcpo__mm256_cmp_ps"]["result"] == "vec" and ops["qcpo__mm256_cmp_ps"]["origin"] == "function-like macro" and
            ops["qcpo__mm256_storeu_ps"]["result"] == "void" and ops["qcpo__mm256_movemask_ps"]["result"] == "scalar" and
            ops["qcpo__mm256_movemask_ps"]["result_type"] == "int" and
            js["xc"]["copies"] == ["__m256"] and no_byvalue(t) and exec_equal_xc(XC_P1, t, js))


case("X-C positive (x86): R31 declaration/assignment/in-place forms, aliasing temporary, R32 copies, macro intrinsic with an immediate, "
     "scalar result, store, cross-type cast; ops recorded with roles; host gcc equal (aliasing trapped)", XC_P1, "ok", xc_p1, pre=False)

# aliasing control: writing the call's result straight into an operand is wrong (the host header traps it), the temporary is not optional
case("X-C aliasing control: the host header traps an out-parameter operation whose output is also an input (the fixture notices a missing temporary)",
     XC_P1, "ok",
     lambda t, rw, js: (run_lowered(t, js) == 0 and
                        run_lowered(re.sub(r"(qcpo__mm256_add_ps\()&qcpv_t\d+(, &r, &c\))", r"\1&r\2", t, count=1), js) not in (0, None)),
     pre=False)

# the temporary is only made when the output is among the operands
XC_P1b = xfx(r"""  r = _mm256_mul_ps(a, b);
  _mm256_storeu_ps(out, r);
  r = _mm256_add_ps(r, a);
  _mm256_storeu_ps(out + 8, r);""")
case("X-C positive: a temporary only where the result variable is an operand (exactly one temporary here)", XC_P1b, "ok",
     lambda t, rw, js: (len(re.findall(r"__m256 qcpv_t\d+;", k_text(t))) == 1 and "qcpo__mm256_mul_ps(&r, &a, &b);" in t and exec_equal_xc(XC_P1b, t, js)),
     pre=False)

XC_P1c = xfx(r"""  r = _mm256_add_ps(a, a);
  _mm256_storeu_ps(out, r);
  __m256 q = _mm256_mul_ps(b, b);
  _mm256_storeu_ps(out + 8, q);""")
case("X-C positive: the same vector variable twice as operand (R21 gives the second use its own copy, so the operands are distinct storage)", XC_P1c, "ok",
     lambda t, rw, js: (not re.search(r"qcpo__mm256_(?:add|mul)_ps\([^;]*(&\w+)[^;]*\1[,)]", k_text(t).replace("&r, &a", "")) and exec_equal_xc(XC_P1c, t, js)),
     pre=False)

XC_PM = xfx(r"""  r = MADD(a, b);
  _mm256_storeu_ps(out, r);""", defs="#define MADD(x, y) _mm256_add_ps(_mm256_mul_ps(x, y), x)\n")
case("X-C positive: a function-like macro that wraps intrinsics is one operation named after the macro (origin recorded; the contract-library "
     "closure check must then find qcpo_MADD or fail)", XC_PM, "ok",
     lambda t, rw, js: ("qcpo_MADD(&r, &a, &b);" in t and
                        any(o["name"] == "qcpo_MADD" and o["origin"] == "function-like macro" for o in js["xc"]["ops"]) and exec_equal_xc(XC_PM, t, js)),
     pre=False)

# ---- R24 ---------------------------------------------------------------------------------
XC_R24_DEFS = r"""
static __m256 fwd(__m256 x);
static __m256 g2(__m256 x, __m256 y, int k) {
  __m256 t = _mm256_mul_ps(x, y);
  if (k) { return t; }
  return _mm256_add_ps(t, x);
}
static __m256 idp(__m256 x) { return x; }
static void st2(float* p, __m256 v) { _mm256_storeu_ps(p, v); }
static __m256 h2(__m256 x) { __m256 u = g2(x, idp(x), 1); return g2(u, x, 0); }
static __m256 fwd(__m256 x) { return _mm256_sub_ps(x, _mm256_set1_ps(2.0f)); }
"""
XC_R24 = xfx(r"""  r = g2(a, b, n);
  r = g2(r, b, 0);
  __m256 q = h2(a);
  st2(out, r);
  st2(out + 8, q);
  __m256 w = fwd(b);
  st2(out + 16, w);
  _mm256_storeu_ps(out + 24, idp(w));
  r = idp(r);
  st2(out + 32, r);""", defs=XC_R24_DEFS)


def xc_r24(t, rw, js):
    c = code_only(t)
    fns = {f["function"]: f for f in js["xc"]["converted_functions"]}
    return (re.search(r"static void fwd\(__m256 \*qcp_r, const __m256 \*qcpp_x\);", c) and
            re.search(r"static void g2\(__m256 \*qcp_r, const __m256 \*qcpp_x, const __m256 \*qcpp_y, int k\) \{", c) and
            re.search(r"static void st2\(float\* p, const __m256 \*qcpp_v\) \{\s*qcpo__mm256_storeu_ps\(p, qcpp_v\);", c) and
            re.search(r"qcpo__mm256_mul_ps\(&t, qcpp_x, qcpp_y\);", c) and
            re.search(r"if \(k\) \{ \{\s*qcp_copy___m256\(qcp_r, &t\);\s*return;\s*\} \}", c) and
            re.search(r"\{\s*qcpo__mm256_add_ps\(qcp_r, &t, qcpp_x\);\s*return;\s*\}", c) and
            re.search(r"static void idp\(__m256 \*qcp_r, const __m256 \*qcpp_x\) \{\s*\{\s*qcp_copy___m256\(qcp_r, qcpp_x\);\s*return;", c) and
            "g2(&r, &a, &b, n);" in c and
            re.search(r"__m256 (qcpv_t\d+);\s*g2\(&\1, &r, &b, 0\);\s*qcp_copy___m256\(&r, &\1\);", c) and
            "st2(out, &r);" in c and "fwd(&w, &b);" in c and
            re.search(r"idp\(&(qcpv_h\d+), &w\);\s*qcpo__mm256_storeu_ps\(out \+ 24, &\1\);", c) and
            re.search(r"__m256 (qcpv_t\d+);\s*idp\(&\1, &r\);\s*qcp_copy___m256\(&r, &\1\);", c) and
            set(fns) == {"fwd", "g2", "idp", "st2", "h2"} and fns["g2"]["vector_result"] == "__m256" and
            [p["role"] for p in fns["g2"]["params"]] == ["const-ptr", "const-ptr", "unchanged"] and
            fns["st2"]["vector_result"] is None and not any(o["name"] in ("qcpo_g2", "qcpo_idp") for o in js["xc"]["ops"]) and
            no_byvalue(t) and exec_equal_xc(XC_R24, t, js))


case("X-C positive (R24): in-unit functions with by-value vector parameters/results (prototype, `const T *` parameters, `T *qcp_r`, return forms, "
     "call sites with &var, aliasing temporary at the call, forward declaration, nested pure call lifted); host gcc equal", XC_R24, "ok", xc_r24, pre=False)

# ---- the switch and the ISA restriction ----------------------------------------------------
_xc_dir = Path(tempfile.mkdtemp(prefix="xcswitch_"))
_cfg = json.loads((HERE / "config.json").read_text())
_cfg["isa"]["neon"]["enable_xc"] = True
XC_NEON_CFG = _xc_dir / "neon-xc.json"
XC_NEON_CFG.write_text(json.dumps(_cfg, indent=1))
_cfg["isa"]["hvx"]["enable_xc"] = True
XC_HVX_CFG = _xc_dir / "hvx-xc.json"
XC_HVX_CFG.write_text(json.dumps(_cfg, indent=1))
case("X-C rejected: enable_xc on an ISA other than x86/neon (hvx; since v1.12 neon is supported)",
     "#include <hexagon_types.h>\nvoid f(const int* p, int* q) { *q = *p; }\n",
     "reject:X-C", pre=False, isa="hvx", extra=["--config", str(XC_HVX_CFG)])
_cfg = json.loads((HERE / "config.json").read_text())
_cfg["isa"]["x86"]["enable_xc"] = False
XC_OFF_CFG = _xc_dir / "xc-off.json"
XC_OFF_CFG.write_text(json.dumps(_cfg, indent=1))
case("X-C off (config): no by-value out-parameter lowering and no ops file", XC_P1b, "ok",
     lambda t, rw, js: "xc" not in js and not ev(rw, "R31") and "qcpo_" not in t and "_mm256_mul_ps(a, b)" in t,
     pre=False, extra=["--config", str(XC_OFF_CFG)])
case("X-C default (x86): enable_xc on, R30 off, R22 not applied", XC_P1b, "ok",
     lambda t, rw, js: "xc" in js and not ev(rw, "R30") and not ev(rw, "R22") and "/*@ where" not in t, pre=False)
case("X-C not applied (neon default): vector code is untouched", "#include <arm_neon.h>\nvoid f(const float* p, float* q) { float32x4_t a = vld1q_f32(p); float32x4_t b = vaddq_f32(a, a); vst1q_f32(q, b); }\n",
     "ok", lambda t, rw, js: "xc" not in js and "qcpo_" not in t and not ev(rw, "R31"), pre=False, isa="neon")

# ---- rejections ---------------------------------------------------------------------------
XR_DEFS_USE = "static void use(__m256* p) { _mm256_storeu_ps((float*)0, *p); }\n"
XR = [
    # control statements
    ("vector call in an `if` condition", "", "if (_mm256_movemask_ps(a)) n = 1;", "R31"),
    ("vector call in a `while` condition", "", "while (_mm256_movemask_ps(a) > n) { n++; }", "R31"),
    ("vector call in a `for` header", "", "for (; _mm256_movemask_ps(a) > n; n++) { }", "R31"),
    ("vector call in a `switch` operand", "", "switch (_mm256_movemask_ps(a)) { default: break; }", "R31"),
    ("vector call in an unbraced `if` body", "", "if (n) _mm256_storeu_ps(out, a);", "R31"),
    ("vector call in an unbraced `while` body", "", "while (n > 0) _mm256_storeu_ps(out, a);", "R31"),
    # evaluation path
    ("vector call under `?:`", "", "int t = n ? _mm256_movemask_ps(a) : 0; out[0] = (float)t;", "R31"),
    ("vector call under `&&`", "", "int t = n && _mm256_movemask_ps(a); out[0] = (float)t;", "R31"),
    ("vector call under `||`", "", "int t = n || _mm256_movemask_ps(a); out[0] = (float)t;", "R31"),
    ("vector call under a comma", "", "int t = (n, _mm256_movemask_ps(a)); out[0] = (float)t;", "R31"),
    ("vector call under sizeof", "", "int t = (int)sizeof(_mm256_movemask_ps(a)); out[0] = (float)t;", "R31"),
    # addresses
    ("address of a vector variable taken (pointer variable)", "", "__m256* p = &a; _mm256_storeu_ps(out, *p);", "R31"),
    ("address of a vector variable passed to a function", XR_DEFS_USE, "use(&a);", "R31"),
    ("address of a vector variable passed to memcpy", "", "memcpy(out, &a, 32);", "R31"),
    # vector expressions of other kinds
    ("vector-valued `?:`", "", "r = n ? _mm256_add_ps(a, b) : a;", "R31"),
    ("GCC vector operator", "", "r = a + b;", "R31"),
    ("vector cast", "", "_mm256_storeu_ps(out, (__m256)b);", "R31"),
    ("vector initialiser list", "", "__m256 z = {0}; _mm256_storeu_ps(out, z);", "R31"),
    ("dereference of a vector pointer", "", "r = *(const __m256*)in;", "R31"),
    # declarations
    ("two declarators, a vector and a pointer (R42 splits only all-vector declarations; v1.13: the all-vector form is now accepted)", "", "__m256 q = _mm256_add_ps(a, b), *s = &q; _mm256_storeu_ps(out, *s);", "R31"),
    ("static vector local", "", "static __m256 sv; _mm256_storeu_ps(out, sv);", "STATIC"),
    ("vector declared in a `for` initialiser", "", "for (__m256 v = a; n > 0; n--) { _mm256_storeu_ps(out, v); }", "R31"),
    ("vector-typed file-scope variable", "static __m256 gv;\n", "_mm256_storeu_ps(out, gv);", "R31"),
    ("vector-typed record field (the record is named in the kernel)", "struct vs { __m256 v; };\n", "struct vs sv; (void)sizeof(sv);", "R31"),
    # results and copies
    ("result of a vector call discarded", "", "_mm256_add_ps(a, b);", "R31"),
    ("self-assignment of a vector variable", "", "a = a;", "R32"),
    # nested macro intrinsic
    ("macro intrinsic nested in the arguments of another macro intrinsic", "", "r = _mm256_cmp_ps(_mm256_cmp_ps(a, b, _CMP_LT_OQ), a, _CMP_LT_OQ);", "R31"),
    # R24
    ("vector parameter written with a GCC vector operator", "static void wr(float* p, __m256 v, __m256 w) { v += w; _mm256_storeu_ps(p, v); }\n", "", "R31"),
    ("function with a vector parameter has external linkage", "__m256 ext2(__m256 x) { return x; }\n", "", "R24"),
    ("address of an in-unit vector function taken", "static __m256 gi(__m256 x) { return x; }\n", "__m256 (*fp)(__m256) = gi; (void)fp;", "R24"),
    ("scalar argument mentions a vector parameter of the enclosing function", "static void sp(float* p, __m256 v) { _mm256_storeu_ps(p + sizeof(v) - 32, v); }\n", "", "R24"),
    ("non-variable vector argument of an in-unit call (dereference)", "static void st3(float* p, __m256 v) { _mm256_storeu_ps(p, v); }\n", "st3(out, *(const __m256*)in);", "R31"),
    ("vector return in a function with a qualified vector return type", "static const __m256 cq(__m256 x) { return x; }\n", "", "R24"),
]
for _i, (_name, _defs, _stmt, _rule) in enumerate(XR):
    case(f"X-C rejected {_i:02d}: {_name}", xfx("  " + _stmt, defs=_defs, main=False), "reject:" + _rule, pre=False)

# ---- positives that pin forms the rejections must not catch ----------------------------------
XC_PP = xfx(r"""  __m256 s = _mm256_set1_ps(2.0f);
  for (int i = 0; i < 2; i++) {
    __m256 t = _mm256_loadu_ps(in + 8 * i);
    t = _mm256_mul_ps(t, s);
    if (n > i) {
      __m256 u = _mm256_add_ps(t, t);
      _mm256_storeu_ps(out + 8 * i, u);
    } else {
      _mm256_storeu_ps(out + 8 * i, t);
    }
  }
  do { r = _mm256_add_ps(r, s); n--; } while (n > 3);
  _mm256_storeu_ps(out + 16, r);""")
case("X-C positive: vector locals declared in nested compound statements (loop, if/else, do-while bodies)", XC_PP, "ok",
     lambda t, rw, js: no_byvalue(t) and exec_equal_xc(XC_PP, t, js), pre=False)
