"""Fixtures of the v1.9 rules R28 (hexadecimal floating literals), R29 (nested-call lifting) and
R30 (`where` annotation of vector calls). Imported by rule_tests.py (exec(open(..)) style): uses its
`case`, `Path`, `re`, `subprocess`, `tempfile`."""

X86_FLAGS = ["-O1", "-mavx2", "-mfma", "-w"]


def exec_equal_x86(orig, new):
    """Compile both programs with the host gcc (AVX2/FMA) and compare stdout and exit code."""
    outs = []
    with tempfile.TemporaryDirectory(prefix="r29exec_") as tmp:
        for tag, txt in (("o", orig), ("n", new)):
            c = Path(tmp) / (tag + ".c")
            c.write_text(txt)
            b = Path(tmp) / (tag + ".exe")
            r = subprocess.run(["gcc", *X86_FLAGS, "-o", str(b), str(c)], capture_output=True, text=True)
            if r.returncode:
                return False
            q = subprocess.run([str(b)], capture_output=True, text=True)
            outs.append((q.returncode, q.stdout))
    return outs[0] == outs[1] and outs[0][1].strip() != ""


def ev(rw, rule):
    return [e for e in rw if e["rule"] == rule]


def code_only(t):
    return re.sub(r"/\*.*?\*/", " ", t, flags=re.S)


# ---- R28 -------------------------------------------------------------------
R28_POS = r"""#include <stdio.h>
#include <string.h>
#define HALF 0x1p-1f
static float getf(void) { return 0x1.8p+1f; }
int main(void) {
  float a = 0x1.8p+1f, b = -0x1.fffffep+127f, c = 0x1p-149f, d = 0x1.0p0f, e = 0X.8P1F, z = 0x0p0f, g = 0x1.fffffcp-127f;
  double x = 0x1.8p3, y = 0x1p-1074, w = 0x1.fffffffffffffp+1023, v = 0x1.5555555555555p-2;
  float h = HALF + getf() + HALF;
  float all[7] = {a, b, c, d, e, z, g};
  double dall[4] = {x, y, w, v};
  for (int i = 0; i < 7; i++) { unsigned u; memcpy(&u, &all[i], 4); printf("%08x\n", u); }
  for (int i = 0; i < 4; i++) { unsigned long long u; memcpy(&u, &dall[i], 8); printf("%016llx\n", u); }
  { unsigned u; memcpy(&u, &h, 4); printf("%08x\n", u); }
  return 0;
}
"""
HEXF_RX = re.compile(r"\b0[xX][0-9a-fA-F]*\.?[0-9a-fA-F]*[pP][+-]?\d+[fFlL]?\b")
case("R28 positive (x86): float/double, suffix kept, signs, subnormals, extremes, macro body rewritten once, bits equal natively",
     R28_POS, "ok",
     lambda t, rw: (len(ev(rw, "R28")) == 13 and not HEXF_RX.search(code_only(t)) and "#define HALF 0.5f" in t and
                    "return 3.0f;" in t and "0.0f" in t and exec_equal(R28_POS, t)),
     pre=False)
case("R28 positive (neon profile): hexadecimal float literal", R28_POS, "ok",
     lambda t, rw: len(ev(rw, "R28")) == 13 and not HEXF_RX.search(code_only(t)), pre=False, isa="neon")
case("R28 positive (rvv profile): hexadecimal float literal", R28_POS, "ok",
     lambda t, rw: len(ev(rw, "R28")) == 13 and not HEXF_RX.search(code_only(t)), pre=False, isa="rvv")
case("R28 positive (hvx profile): hexadecimal float literal", R28_POS, "ok",
     lambda t, rw, js: len(ev(rw, "R28")) == 13 and not HEXF_RX.search(code_only(t)), pre=False, isa="hvx")
case("R28 positive: decimal literals are left alone", "float f(void) { return 0.5f + 1.0e-3f; }\ndouble g(void) { return 2.5; }\n",
     "ok", lambda t, rw: not ev(rw, "R28") and "0.5f + 1.0e-3f" in t, pre=False)

for _i, (_name, _body) in enumerate([
        ("float literal needing 25 mantissa bits (not exactly representable)", "float f(void) { return 0x1.000001p0f; }"),
        ("float literal below the subnormal grid (0x1p-150f)", "float f(void) { return 0x1p-150f; }"),
        ("float literal above the float range (0x1p128f)", "float f(void) { return 0x1p128f; }"),
        ("long double literal", "long double f(void) { return 0x1p0L; }"),
        ("double literal below the subnormal grid (0x1p-1075)", "double f(void) { return 0x1p-1075; }"),
        ("double literal needing 54 mantissa bits", "double f(void) { return 0x1.00000000000008p0; }"),
        ("double literal above the double range (0x1p1024)", "double f(void) { return 0x1p1024; }"),
        ("inexact literal inside a macro body that is used", "#define BAD 0x1.000001p0f\nfloat f(void) { return BAD; }")]):
    case(f"R28 rejected {_i:02d}: {_name}", _body + "\n", "reject:R28", pre=False)

# ---- R29 / R30 -------------------------------------------------------------
X86_HEAD = r"""#include <immintrin.h>
#include <stdio.h>
#include <string.h>
int gcount;
static float gbuf[8];
static inline __m256 pureh(__m256 a, __m256 b) { return _mm256_add_ps(a, b); }
static inline __m256 impureh(__m256 a, __m256 b) { gcount++; return _mm256_add_ps(a, b); }
static inline __m256 stor(float* p, __m256 v) { _mm256_storeu_ps(p, v); return v; }
static inline const float* ptrof(__m256 v) { (void)v; return gbuf; }
__m256 extv(__m256 a, __m256 b);
float* extp(float* p);
"""
X86_MAIN = r"""
static void show(const float* p, int n) { for (int i = 0; i < n; i++) { unsigned u; memcpy(&u, p + i, 4); printf("%08x ", u); } printf("\n"); }
int main(void) {
  float in[40], out[40];
  for (int i = 0; i < 40; i++) { in[i] = (float)(i * 3 - 20) * 0.37f; out[i] = 0; }
  k(in, out, 5);
  show(out, 40);
  return 0;
}
"""


def fx(body, main=True):
    return X86_HEAD + "void k(const float* in, float* out, int n) {\n  __m256 a = _mm256_loadu_ps(in);\n  __m256 b = _mm256_loadu_ps(in + 8);\n  __m256 r = a;\n" + \
        body + "\n}\n" + (X86_MAIN if main else "")


TEMP_DECL = re.compile(r"const (?:__m\d+\w*|int) (qcpv_h\d+) = ")


def one_call_per_line(t):
    return all(len(re.findall(r"\b(?:_mm\w*|pureh|stor|ptrof)\s*\(", l)) <= 1 for l in code_only(t).splitlines() if "k(" not in l and "static" not in l)


R29_POS = fx(r"""  r = _mm256_add_ps(_mm256_mul_ps(a, b), _mm256_sub_ps(a, b));
  _mm256_storeu_ps(out, _mm256_add_ps(r, _mm256_mul_ps(r, a)));
  r = pureh(_mm256_mul_ps(a, a), r);
  _mm256_storeu_ps(out + 8, r);
  __m256 m = _mm256_cmp_ps(_mm256_add_ps(a, b), a, _CMP_LT_OQ);
  _mm256_storeu_ps(out + 16, _mm256_blendv_ps(a, r, m));
  __m256 u = _mm256_max_ps(_mm256_min_ps(a, _mm256_set1_ps(0x1.8p+1f)), b);
  _mm256_storeu_ps(out + 24, u);
  _mm256_storeu_ps(out + 32, _mm256_mul_ps(_mm256_add_ps(a, b), _mm256_add_ps(a, b)));""")


def r29_pos_check(t, rw):
    temps = TEMP_DECL.findall(t)
    lines = code_only(t).splitlines()
    # depth-first left-to-right: in `add(mul(a, b), sub(a, b))` the mul temporary is declared before the sub one
    i_mul = next(i for i, l in enumerate(lines) if "_mm256_mul_ps(a, b)" in l and "qcpv_h" in l)
    i_sub = next(i for i, l in enumerate(lines) if "_mm256_sub_ps(a, b)" in l and "qcpv_h" in l)
    nested_chain = re.search(r"const __m256 (qcpv_h\d+) = _mm256_mul_ps\(r, a\)\s*;\s+const __m256 (qcpv_h\d+) = _mm256_add_ps\(r, \1\)\s*;\s+_mm256_storeu_ps\(out, \2\)", code_only(t))
    # a memory-writing call stays outermost: no temporary is made of a store
    no_store_temp = not re.search(r"qcpv_h\d+ = _mm\w*store", t)
    return (len(temps) == len(set(temps)) == 12 and i_mul < i_sub and nested_chain and no_store_temp and
            one_call_per_line(t) and "_mm256_set1_ps(1.5f)" not in t and "_mm256_set1_ps(3.0f)" in t and
            len([e for e in ev(rw, "R29") if e["original"] == ""]) == 7 and exec_equal_x86(R29_POS, t))


case("R29 positive (x86): nested pure intrinsics and a pure user function lifted depth-first, macro intrinsic (_mm256_cmp_ps) with a nested call, "
     "store stays outermost, R28 literal inside, native bits equal", R29_POS, "ok", r29_pos_check, pre=False)

R29_POS2 = X86_HEAD + r"""
static __m256 g(__m256 a, __m256 b) { return _mm256_add_ps(_mm256_mul_ps(a, b), a); }
static inline float sc(float x) { return x * 2.0f; }
void k(const float* in, float* out, int n) {
  __m256 a = _mm256_loadu_ps(in);
  __m256 b = _mm256_loadu_ps(in + 8);
  _mm256_storeu_ps(out, g(a, b));
  _mm256_storeu_ps(out + 8, _mm256_set1_ps(in[n]));
  __m128 lo = _mm_add_ps(_mm256_castps256_ps128(a), _mm256_extractf128_ps(b, 1));
  _mm_storeu_ps(out + 16, lo);
  __m256 r2 = _mm256_add_ps(a, _mm256_set1_ps(sc(in[n])));
  _mm256_storeu_ps(out + 24, r2);
}
""" + X86_MAIN
case("R29 positive (x86): return statement, user function result as argument, cast/extract/set1 results as arguments, a nested non-vector call (sc) is not lifted",
     R29_POS2, "ok",
     lambda t, rw: (len(TEMP_DECL.findall(t)) == 6 and not re.search(r"qcpv_h\d+ = sc", t) and re.search(r"return _mm256_add_ps\(qcpv_h\d+, a\)\s*;", code_only(t)) and
                    "_mm_add_ps(qcpv_h" in t and exec_equal_x86(R29_POS2, t)), pre=False)

R29_POS3 = fx(r"""  r = pureh(a, b);
  r = _mm256_add_ps(r, b);
  _mm256_storeu_ps(out, r);""")
case("R29 not applied: a statement without nested calls is untouched (only R30 annotations)", R29_POS3, "ok",
     lambda t, rw: not ev(rw, "R29") and not TEMP_DECL.findall(t) and len([e for e in ev(rw, "R30") if e["function"] == "k"]) == 3 and exec_equal_x86(R29_POS3, t), pre=False)

R29_NEG = [
    ("`?:` between the outer and the nested call", "r = _mm256_add_ps(n ? _mm256_mul_ps(a, b) : a, b);"),
    ("nested call under the true arm of `?:` (whole call in one arm)", "r = n ? _mm256_add_ps(_mm256_mul_ps(a, b), a) : a;"),
    ("nested call under `&&`", "int t = n && _mm256_testz_ps(_mm256_mul_ps(a, b), a);"),
    ("nested call under `||`", "int t = n || _mm256_testz_ps(_mm256_mul_ps(a, b), a);"),
    ("nested call under a comma", "r = _mm256_add_ps((n, _mm256_mul_ps(a, b)), a);"),
    ("nested call under sizeof", "int s = (int)sizeof(_mm256_add_ps(_mm256_mul_ps(a, b), a));"),
    ("nested callee is a user function that writes a global", "r = _mm256_add_ps(impureh(a, b), a);"),
    ("nested callee is an external function (unknown purity)", "r = _mm256_add_ps(extv(a, b), a);"),
    ("nested callee is a user function that stores to memory", "r = _mm256_add_ps(stor(out, a), b);"),
    ("assignment elsewhere in the statement", "r = _mm256_add_ps(_mm256_mul_ps(a, b), (b = a));"),
    ("increment elsewhere in the statement", "r = _mm256_add_ps(_mm256_mul_ps(a, b), _mm256_set1_ps(in[n++]));"),
    ("compound assignment elsewhere in the statement", "r = _mm256_add_ps(_mm256_mul_ps(a, b), _mm256_set1_ps(n += 1));"),
    ("a second impure call besides the outermost store", "_mm256_storeu_ps(extp(out), _mm256_add_ps(_mm256_mul_ps(a, b), a));"),
    ("an unknown call sibling of the nested call", "r = _mm256_add_ps(_mm256_mul_ps(a, b), _mm256_loadu_ps(extp(out)));"),
    ("nested call in an `if` condition", "if (_mm256_testz_ps(_mm256_mul_ps(a, b), a)) { }"),
    ("nested call in a `while` condition", "while (_mm256_testz_ps(_mm256_mul_ps(a, b), a)) { }"),
    ("nested call in a `for` header", "for (; _mm256_movemask_ps(_mm256_mul_ps(a, b)) > 0; ) { }"),
    ("nested call in an unbraced `if` body", "if (n) _mm256_storeu_ps(out, _mm256_mul_ps(a, b));"),
    ("nested call in a `switch` operand", "switch (_mm256_movemask_ps(_mm256_mul_ps(a, b))) { default: break; }"),
    ("declaration with two declarators", "__m256 q = _mm256_add_ps(_mm256_mul_ps(a, b), a), s = a;"),
    ("nested call whose result type is not a plain type name (pointer)", "_mm256_storeu_ps((float*)ptrof(a), b);"),
    ("statement expression in the arguments", "r = _mm256_add_ps(({ __m256 t = a; t; }), _mm256_mul_ps(a, b));"),
]
for _i, (_name, _stmt) in enumerate(R29_NEG):
    case(f"R29 rejected {_i:02d}: {_name}", fx("  " + _stmt, main=False), "reject:R29", pre=False)

# ---- R30 -------------------------------------------------------------------
R30_POS = fx(r"""  r = _mm256_add_ps(a, b);
  _mm256_storeu_ps(out, r);
  __m256 s = _mm256_mul_ps(r, r);
  int mm = _mm256_movemask_ps(s);
  _mm256_storeu_ps(out + 8, _mm256_set1_ps((float)mm));
  __m256 c = _mm256_cmp_ps(a, b, _CMP_LT_OQ);
  _mm256_storeu_ps(out + 16, c);
  __m256 d = _mm256_permute_ps(a, 0x1b);
  _mm256_storeu_ps(out + 24, d);""")


def r30_events(rw):
    return [e["rewritten"].strip() for e in ev(rw, "R30") if e["original"] == ""]


def r30_k(t):
    return t[t.index("void k("):t.index("static void show")]


case("R30 positive (x86): every call with by-value vector variables gets `where param=&var`, scalar arguments skipped, macro parameter names, "
     "token sequence unchanged, native bits equal", R30_POS, "ok",
     lambda t, rw: (len([e for e in ev(rw, "R30") if e["function"] == "k"]) == 9 and
                    re.search(r"\n  r = _mm256_add_ps\(a, b\)\n\s*/\*@ where __a=&a, __b=&b \*/;", r30_k(t)) and
                    re.search(r"_mm256_storeu_ps\(out, r\)\n\s*/\*@ where __a=&r \*/;", r30_k(t)) and
                    re.search(r"_mm256_mul_ps\(r, qcpv_dup1\)\n\s*/\*@ where __a=&r, __b=&qcpv_dup1 \*/;", r30_k(t)) and
                    re.search(r"_mm256_movemask_ps\(s\)\n\s*/\*@ where __a=&s \*/;", r30_k(t)) and
                    re.search(r"_mm256_set1_ps\(\(float\)mm\);\n", r30_k(t)) and
                    re.search(r"_mm256_cmp_ps\(a, b, _CMP_LT_OQ\)\n\s*/\*@ where a=&a, b=&b \*/;", t) and
                    re.search(r"_mm256_storeu_ps\(out \+ 16, c\)\n\s*/\*@ where __a=&c \*/;", t) and
                    re.search(r"_mm256_permute_ps\(a, 0x1b\)\n\s*/\*@ where A=&a \*/;", t) and
                    exec_equal_x86(R30_POS, t)), pre=False)

R30_SAME = X86_HEAD + r"""void k(const float* in, float* out, int n) {
  __m256 a = _mm256_loadu_ps(in);
  __m256 b = _mm256_loadu_ps(in + 8);
  __m256 r = _mm256_add_ps(a, b)
    /*@ where __a=&a, __b=&b */;
  _mm256_storeu_ps(out, r);
}
static void show(void) {}
"""
case("R30 positive: an equal existing `where` annotation is kept (no duplicate)", R30_SAME, "ok",
     lambda t, rw: r30_k(t).count("where __a=&a, __b=&b") == 1 and len([e for e in ev(rw, "R30") if e["function"] == "k"]) == 1, pre=False)
R30_DIFF = R30_SAME.replace("where __a=&a, __b=&b", "where __a=&b, __b=&a")
case("R30 rejected: a different `where` annotation already on the statement", R30_DIFF, "reject:R30", pre=False)

R30_NEG = [
    ("vector argument is a dereference, not a variable", "r = _mm256_add_ps(a, *(__m256*)out);"),
    ("vector argument is an array element", "__m256 arr[2] = {a, b}; r = _mm256_add_ps(a, arr[1]);"),
    ("two calls with vector arguments in one statement", "int t = _mm256_movemask_ps(a) + _mm256_movemask_ps(b);"),
    ("vector call in an `if` condition", "if (_mm256_movemask_ps(a)) n = 1;"),
    ("vector call in an unbraced `while` body", "while (n) _mm256_storeu_ps(out, a);"),
    ("declaration with two declarators", "__m256 q = _mm256_add_ps(a, b), s = a;"),
    ("a statement expression next to a vector call", "int t = _mm256_movemask_ps(a) + ({ int u = 1; u; });"),
    ("macro intrinsic nested in the arguments of another macro intrinsic (R29 sees no nested call it can lift; R30 rejects)", "r = _mm256_cmp_ps(_mm256_cmp_ps(a, b, _CMP_LT_OQ), a, _CMP_LT_OQ);"),
    ("function-like macro with a call-like body inside the arguments of a macro intrinsic (non-vector argument)", "#define PRED(x) ((x) + (int)(sizeof(int) - 4))\n  r = _mm256_cmp_ps(a, b, PRED(1));"),
]
for _i, (_name, _stmt) in enumerate(R30_NEG):
    case(f"R30 rejected {_i:02d}: {_name}", fx("  " + _stmt, main=False), "reject:R30", pre=False)

case("R30 not applied (neon profile): no `where` annotations for the other ISAs (R30 switched off, R22 unchanged)",
     "#include <arm_neon.h>\nvoid f(const float* p, float* q) { float32x4_t a = vld1q_f32(p); float32x4_t b = vaddq_f32(a, a); vst1q_f32(q, b); }\n",
     "ok", lambda t, rw: not ev(rw, "R29") and not ev(rw, "R30"), pre=False, isa="neon")

# ---- fixtures of earlier rules run with the later x86 stages switched off (x86 default since v1.10: X-C on, R30 off) ----
_legacy_dir = Path(tempfile.mkdtemp(prefix="r29legacy_"))
_cfg = json.loads((HERE / "config.json").read_text())
_cfg["isa"]["x86"]["enable_r29"] = False
_cfg["isa"]["x86"]["enable_r30"] = False
_cfg["isa"]["x86"]["enable_xc"] = False
LEGACY_CFG = _legacy_dir / "config.json"
LEGACY_CFG.write_text(json.dumps(_cfg, indent=1))
_cfg = json.loads((HERE / "config.json").read_text())
_cfg["isa"]["x86"]["enable_r30"] = True
_cfg["isa"]["x86"]["enable_xc"] = False
V19_CFG = _legacy_dir / "v19.json"
V19_CFG.write_text(json.dumps(_cfg, indent=1))
_old = CASES[:]
CASES.clear()
for _c in _old:
    if _c[5] == "x86" and (_c[0].startswith("R21 ") or _c[0].startswith("R22 ")) and not _c[0].startswith("R21 is off"):
        _c = (_c[0] + " [R29/R30/X-C off: v1.8 behaviour]",) + _c[1:6] + (_c[6] + ["--config", str(LEGACY_CFG)],)
    elif _c[5] == "x86" and (_c[0].startswith("R29 ") or _c[0].startswith("R30 ")):
        _c = (_c[0] + " [X-C off: v1.9 behaviour]",) + _c[1:6] + (_c[6] + ["--config", str(V19_CFG)],)
    CASES.append(_c)
