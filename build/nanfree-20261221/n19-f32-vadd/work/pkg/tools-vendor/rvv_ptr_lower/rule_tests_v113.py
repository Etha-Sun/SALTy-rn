# v1.13 fixtures: G1 (`assert` in a callee), R39 (`do { S } while (0)` -> `{ S }`, text and macro form), R40 (x86 / HVX allow-listed constant
# macros), R41 (builtin -> `_mm*` macro-intrinsic fold), R42 (multi-declarator vector declarations), R31 parenthesised assignment target,
# R34 (`*(uint32_t*)&x` of a literal constant). Exec'd by rule_tests.py after rule_tests_v1121.py; uses `case`, `code_only`, `re`, `Path`,
# `HERE`, `exec_equal`, `exec_equal_xc`, `xfx`.

# ---- G1: __assert_fail is not an impure callee ------------------------------------------------
G1_HEAD = "#include <immintrin.h>\n#include <assert.h>\n#include <stddef.h>\n"
G1_AB = ("static inline __m256 ab(__m256 a) {\n  return _mm256_andnot_ps(_mm256_set1_ps(-0.0f), a);\n}\n"
         "void k(const float* p, float* o, size_t %s) {\n  __m256 v = ab(ld(p, n));\n  _mm256_storeu_ps(o, v);\n}\n")
G1_POS = (G1_HEAD + "static inline __m256 ld(const float* p, size_t n) {\n  assert(n > 0);\n  return _mm256_loadu_ps(p);\n}\n" + G1_AB % "n")
G1_SIDE = (G1_HEAD + "extern int side(size_t n);\nstatic inline __m256 ld(const float* p, size_t n) {\n  assert(side(n) > 0);\n  return _mm256_loadu_ps(p);\n}\n" + G1_AB % "n")
G1_INC = (G1_HEAD + "static inline __m256 ld(const float* p, size_t* cnt) {\n  assert((*cnt)++ < 5);\n  return _mm256_loadu_ps(p);\n}\n" + G1_AB % "*n")
G1_NOASSERT = (G1_HEAD + "static inline __m256 ld(const float* p, size_t n) {\n  return _mm256_loadu_ps(p);\n}\n" + G1_AB % "n")

case("G1 positive (x86 X-C): a callee with `assert(n > 0)` (expands to a conditional call of __assert_fail) is a pure callee, so the nested call "
     "`ab(ld(p, n))` is lifted (R29) and the assert is kept verbatim",
     G1_POS, "ok", lambda t, rw, js: ("assert(n > 0);" in t and "qcpo__mm256_loadu_ps(qcp_r, p);" in t and
                                      any(e["rule"] == "R29" for e in rw)), pre=False)
case("G1 control (x86 X-C): the same kernel without the assert gives the same lifted shape",
     G1_NOASSERT, "ok", lambda t, rw, js: "assert(" not in t and any(e["rule"] == "R29" for e in rw), pre=False)
case("G1 negative: the assert condition calls an extern function (`assert(side(n) > 0)`): the callee stays impure, R29 rejects",
     G1_SIDE, "reject:R29", pre=False)
case("G1 negative: the assert condition has a side effect on memory (`assert((*cnt)++ < 5)`): R29 rejects",
     G1_INC, "reject:R29", pre=False)

# ---- R39 -------------------------------------------------------------------------------------
R39_POS = r"""#include <stdio.h>
#define SWAP(a, b) do { int t_ = (a); (a) = (b); (b) = t_; } while (0)
#define ADDTO(s, v) do { (s) += (v); (s) *= 2; } while (0)
int f_plain(int n) { int s = 0; do { s += n; s *= 3; } while (0); return s; }
int f_paren(int n) { int s = 1; do { s += n; } while ((0)); return s; }
int f_decl(int n) { int s = 0; do { int s2 = n + 1; s += s2; } while (0); return s; }
int f_shadow(int n) { int s = 0; do { int n = 100; s += n; } while (0); return s + n; }
int f_inner(int n) { int s = 0; do { for (int i = 0; i < n; i++) { if (i == 2) break; if (i == 0) continue; s += 7; } switch (n) { case 3: s += 1; break; default: s += 2; } } while (0); return s; }
int f_nested(int n) { int s = 0; do { do { s += n; } while (0); s += 1; } while (0); return s; }
int f_ifelse(int n) { int s = 0; if (n > 2) do { s += 1; } while (0); else s += 5; return s; }
int f_swap(int a, int b) { SWAP(a, b); return a * 10 + b; }
int f_swap_if(int a, int b) { if (a < b) SWAP(a, b); else b += 100; return a * 10 + b; }
int f_add(int s, int v) { ADDTO(s, v); ADDTO(s, 1); return s; }
int f_ret(int n) { do { if (n) return 1; } while (0); return 2; }
int f_dowhile1(int n) { int s = 0; do { s += n; n -= 1; } while (n > 0); return s; }
int main(void) {
  printf("%d %d %d %d %d %d %d %d %d %d %d %d %d\n", f_plain(4), f_paren(4), f_decl(4), f_shadow(4), f_inner(5), f_nested(4), f_ifelse(1) * 100 + f_ifelse(3),
         f_swap(1, 2), f_swap_if(1, 2) + f_swap_if(3, 2), f_add(1, 2), f_ret(0) + f_ret(1), f_dowhile1(4), 0);
  return 0;
}
"""


def nodir(t):
    return "\n".join(l for l in code_only(t).splitlines() if not l.lstrip().startswith("#"))


def r39_chk(t, rw):
    c = nodir(t)
    r = [e for e in rw if e["rule"] == "R39"]
    txt = [e for e in r if "macro" not in e]
    return (not re.search(r"while\s*\(\s*\(*\s*0\s*\)*\s*\)", c) and "do { int t_" not in c and
            len(txt) == 2 * 9 and len([e for e in r if e.get("macro")]) == 4 and
            "while (n > 0)" in c and c.count("do {") == 1 and
            re.search(r"int f_plain\(int n\) \{ int s = 0; \{ s \+= n; s \*= 3; \} return s; \}", c) and
            re.search(r"if \(n > 2\) \{ s \+= 1; \} else s \+= 5;", c) and
            exec_equal(R39_POS, t))


case("R39 positive (x86, plain source): `do { S } while (0);` -> `{ S }` for text bodies (paren zero, local declarations, shadowing, inner "
     "break/continue/switch, nested, `if ... do {} while (0); else`, `return` inside) and for macro invocations (SWAP/ADDTO, also under `if ... else`); "
     "a real `while (n > 0)` do-loop is untouched; host gcc equal", R39_POS, "ok", r39_chk, pre=False)
case("R39 positive (rvv profile): same scalar fixture", R39_POS, "ok", lambda t, rw: exec_equal(R39_POS, t) and not re.search(r"while\s*\(\s*\(*\s*0\s*\)*\s*\)", nodir(t)),
     pre=False, isa="rvv")
case("R39 positive (neon profile): same scalar fixture", R39_POS, "ok", lambda t, rw: exec_equal(R39_POS, t) and not re.search(r"while\s*\(\s*\(*\s*0\s*\)*\s*\)", nodir(t)),
     pre=False, isa="neon")
case("R39 positive (hvx profile): same scalar fixture", R39_POS, "ok", lambda t, rw: exec_equal(R39_POS, t) and not re.search(r"while\s*\(\s*\(*\s*0\s*\)*\s*\)", nodir(t)),
     pre=False, isa="hvx")

for _i, (_nm, _src) in enumerate([
    ("break that binds to the loop", "int f(int n) { int s = 0; do { if (n) break; s += 1; } while (0); return s; }\n"),
    ("continue that binds to the loop", "int f(int n) { int s = 0; do { if (n) continue; s += 1; } while (0); return s; }\n"),
    ("break nested in an if-block of the body", "int f(int n) { int s = 0; do { if (n) { { break; } } s += 1; } while (0); return s; }\n"),
    ("continue in a switch (binds to the do-while, break would bind to the switch)", "int f(int n) { int s = 0; do { switch (n) { case 1: continue; default: s += 1; } } while (0); return s; }\n"),
    ("body is not a block", "int f(int n) { int s = 0; do s += n; while (0); return s; }\n"),
    ("comment between `do` and the body", "int f(int n) { int s = 0; do /* c */ { s += 1; } while (0); return s; }\n"),
    ("comment inside the `while (0)` condition", "int f(int n) { int s = 0; do { s += 1; } while (0 /* c */); return s; }\n"),
    ("macro whose body has a break that binds to the loop", "#define STOP(n) do { if (n) break; } while (0)\nint f(int n) { int s = 0; STOP(n); return s; }\n"),
]):
    case(f"R39 rejected {_i:02d}: {_nm}", _src, "reject:R39", pre=False)

case("R39 negative control: a do-while whose condition is not zero (`while (1)` with a break, `while (n)`, `while (0 + n)`) is not touched by R39",
     "int f(int n) { int s = 0; do { s += 1; if (s > 3) break; } while (1); do { s += 1; n -= 1; } while (n); do { s += 1; } while (0 + n - n); return s; }\n",
     "ok", lambda t, rw: not [e for e in rw if e["rule"] == "R39"] and "while (1)" in t, pre=False)

R39_OBJ = r"""#include <stdio.h>
#define XU do { __builtin_unreachable(); } while (0)
int f(int n) { int s = 0; if (n > 100) { XU; } do { s += n; } while (0); return s; }
int main(void) { printf("%d\n", f(3)); return 0; }
"""
case("R39 negative: a do-while(0) that is only reachable through an object-like macro expansion (the XNN_UNREACHABLE shape) is left alone, no rejection",
     R39_OBJ, "ok", lambda t, rw: len([e for e in rw if e["rule"] == "R39"]) == 2 and nodir(t).count("XU;") == 1 and exec_equal(R39_OBJ, t), pre=False)

# ---- R40 (x86 / hvx) ---------------------------------------------------------------------------
R40_X86 = r"""#include <immintrin.h>
#define XNN_SIMD_CONST_F32(var, val) const __m256 var = _mm256_set1_ps(val);
#define XNN_SIMD_CONST_F32_FROM_INT32(var, val) const __m256 var = _mm256_castsi256_ps(_mm256_set1_epi32(val));
void k(const float* in, float* out, int n) {
  XNN_SIMD_CONST_F32(vc, 1.5f);
  XNN_SIMD_CONST_F32_FROM_INT32(vm, 0x7fffffff)
  __m256 a = _mm256_loadu_ps(in);
  a = _mm256_mul_ps(a, vc);
  a = _mm256_and_ps(a, vm);
  _mm256_storeu_ps(out, a);
}
"""
case("R40 positive (x86): the allow-listed macros XNN_SIMD_CONST_F32 / _FROM_INT32 (a whole `const T v = e;` declaration each) are expanded in the source; "
     "the `;` after the invocation is absorbed", R40_X86, "ok",
     lambda t, rw, js: (len([e for e in rw if e["rule"] == "R40"]) == 2 and "XNN_SIMD_CONST_F32(vc" not in t.split("void k(")[1] and
                        "qcpo__mm256_set1_ps(&vc, 1.5f);" in t and not re.search(r";\s*;", code_only(t).split("void k(")[1])), pre=False)
case("R40 negative: a macro with the allow-listed name whose expansion is not a `const T v = e;` declaration is rejected",
     "#include <immintrin.h>\n#define XNN_SIMD_CONST_F32(var, val) __m256 var; var = _mm256_set1_ps(val);\n"
     "void k(const float* in, float* out) { XNN_SIMD_CONST_F32(vc, 1.5f); _mm256_storeu_ps(out, vc); }\n", "reject:R40", pre=False)
case("R40 negative control: a macro with the same body but a name that is not on the allow-list is not expanded by R40 (the tool fails closed in R31)",
     "#include <immintrin.h>\n#define MY_CONST(var, val) const __m256 var = _mm256_set1_ps(val);\n"
     "void k(const float* in, float* out) { MY_CONST(vc, 1.5f); _mm256_storeu_ps(out, vc); }\n",
     "reject:R31", pre=False)

R40_HVX = r"""#include <stdint.h>
#include <hexagon_types.h>
#include <hvx_hexagon_protos.h>
#include <hexagon_protos.h>
#define XNN_SIMD_CONST_F32_VARNAME(prefix, name) prefix##name
#define XNN_SIMD_CONST_F32(var, val) \
  const float XNN_SIMD_CONST_F32_VARNAME(var, _scalar) = val; \
  const HVX_Vector var = Q6_V_vsplat_R(*(uint32_t*) &XNN_SIMD_CONST_F32_VARNAME(var, _scalar));
#define XNN_SIMD_CONST_F32_FROM_INT32(var, val) const HVX_Vector var = Q6_V_vsplat_R(val);
void k(uint8_t* out) {
  XNN_SIMD_CONST_F32(vs, -0.0f);
  XNN_SIMD_CONST_F32(vh, -0.5f);
  XNN_SIMD_CONST_F32_FROM_INT32(vm, 0x7fffffff);
  HVX_Vector r = Q6_V_vand_VV(Q6_V_vor_VV(vs, vh), Q6_V_vxor_VV(vh, vm));
  *((HVX_UVector*) out) = r;
}
"""
case("R40 + R34 positive (hvx): XNN_SIMD_CONST_F32 (two declarations, VARNAME helper) is expanded, then the pun `*(uint32_t*)&x_scalar` of the literal "
     "becomes the binary32 bit pattern (-0.0f -> 0x80000000u, -0.5f -> 0xbf000000u)", R40_HVX, "ok",
     lambda t, rw: (len([e for e in rw if e["rule"] == "R40"]) == 3 and len([e for e in rw if e["rule"] == "R34"]) == 2 and
                    "(uint32_t)0x80000000u" in t and "(uint32_t)0xbf000000u" in t and "*(uint32_t*)" not in t[t.index("void k("):].replace(" ", "")),
     pre=False, isa="hvx")

# ---- R34 -----------------------------------------------------------------------------------------
R34_POS = r"""#include <stdint.h>
#include <stdio.h>
unsigned f_one(void) { const float x = 1.5f; return *(uint32_t*) &x; }
unsigned f_negzero(void) { const float x = -0.0f; return *(uint32_t*)&x; }
unsigned f_neg(void) { const float x = -2.5f; return *(unsigned int*)&x; }
unsigned f_sci(void) { const float x = 0x1p-3f; return *(uint32_t*)&x; }
unsigned f_exp(void) { const float x = 1.25e2f; return *(uint32_t*)&x; }
unsigned f_twice(void) { const float x = 3.0f; return *(uint32_t*)&x + *(uint32_t*)&x; }
unsigned f_arg(void) { const float x = 8.0f; unsigned t[2] = { 1, 2 }; return t[0] + *(uint32_t*)&x + t[1]; }
int main(void) { printf("%08x %08x %08x %08x %08x %08x %08x\n", f_one(), f_negzero(), f_neg(), f_sci(), f_exp(), f_twice(), f_arg()); return 0; }
"""


def r34_chk(t, rw):
    c = code_only(t)
    r = [e for e in rw if e["rule"] == "R34"]
    return (len(r) == 8 and "*(uint32_t*)" not in c.replace(" ", "") and "*(unsigned int*)" not in c.replace(" ", "") and
            "(uint32_t)0x3fc00000u" in c and "(uint32_t)0x80000000u" in c and "(unsigned int)0xc0200000u" in c and
            "(uint32_t)0x3e000000u" in c and exec_equal(R34_POS, t))


case("R34 positive (x86 profile, scalar): `*(uint32_t*)&x` / `*(unsigned int*)&x` of a block-scope `const float x = <literal>;` whose address is only "
     "used by such puns becomes the binary32 bit-pattern literal (signs, hex float, exponent, repeated pun); host gcc equal", R34_POS, "ok", r34_chk, pre=False)
case("R34 positive (hvx profile): same scalar fixture", R34_POS, "ok", r34_chk, pre=False, isa="hvx")

R34_NEG_HEAD = "#include <stdint.h>\n#include <stdio.h>\n"
for _i, (_nm, _body) in enumerate([
    ("literal not exactly a binary32 value (0.1f)", "unsigned f(void) { const float x = 0.1f; return *(uint32_t*)&x; }"),
    ("non-const variable", "unsigned f(void) { float x = 1.5f; return *(uint32_t*)&x; }"),
    ("initialiser is an expression, not a literal", "unsigned f(void) { const float x = 1.5f + 1.0f; return *(uint32_t*)&x; }"),
    ("initialiser is a variable", "unsigned f(float y) { const float x = y; return *(uint32_t*)&x; }"),
    ("address also taken for another use", "unsigned f(void) { const float x = 1.5f; const float *q = &x; return *(uint32_t*)&x + (unsigned)*q; }"),
    ("pun to a signed type (not in the allow-list)", "int f(void) { const float x = 1.5f; return *(int32_t*)&x; }"),
    ("pun of a double variable", "unsigned f(void) { const double x = 1.5; return *(uint32_t*)&x; }"),
    ("pun of a global (not block scope)", "static const float g = 1.5f;\nunsigned f(void) { return *(uint32_t*)&g; }"),
    ("literal exact in binary64 but not in binary32 (16777217.0f)", "unsigned f(void) { const float x = 16777217.0f; return *(uint32_t*)&x; }"),
]):
    case(f"R34 negative {_i:02d}: {_nm} -> the site is left alone", R34_NEG_HEAD + _body + "\n", "ok",
         lambda t, rw: not [e for e in rw if e["rule"] == "R34"] and re.search(r"\*\(u?int(?:32_t)?\*\)&", t.replace(" ", "")), pre=False)

# ---- R41 --------------------------------------------------------------------------------------
R41_POS = r"""typedef float __v8sf __attribute__((__vector_size__(32)));
typedef float __m256 __attribute__((__vector_size__(32), __aligned__(32)));
typedef float __v4sf __attribute__((__vector_size__(16)));
typedef float __m128 __attribute__((__vector_size__(16), __aligned__(16)));
extern __m256 _mm256_loadu_ps(const float *);
extern void _mm256_storeu_ps(float *, __m256);
extern __m256 _mm256_add_ps(__m256, __m256);
extern void _mm_storeu_ps(float *, __m128);
void k(float *o, const float *p, const float *q) {
  __m256 a = _mm256_loadu_ps(p);
  __m256 b = _mm256_loadu_ps(q);
  __m256 c = ((__m256)__builtin_ia32_blendps256((__v8sf)(__m256)(a), (__v8sf)(__m256)(b), (int)(0x5a)));
  __m256 d = ((__m256)__builtin_ia32_vpermilps256((__v8sf)(__m256)(((__m256)__builtin_ia32_blendps256((__v8sf)(__m256)(c), (__v8sf)(__m256)(_mm256_add_ps(a, c)), (int)(0x33)))), (int)(0x1b)));
  __m128 e = ((__m128)__builtin_ia32_vextractf128_ps256((__v8sf)(__m256)(d), (int)(1)));
  _mm256_storeu_ps(o, d);
  _mm_storeu_ps(o + 8, e);
}
"""
case("R41 positive (x86, preprocessed): header-macro builtin calls `((__m256)__builtin_ia32_blendps256((__v8sf)(__m256)(a), ...))` fold back to the macro "
     "intrinsic `_mm256_blend_ps(a, b, 0x5a)` (table from the target's own `-dM`), also a nested site (`permute(blend(c, add(a, c)))`, folded in a second pass); "
     "the result goes through X-C like any `_mm*` call", R41_POS, "ok",
     lambda t, rw: (len([e for e in rw if e["rule"] == "R41"]) >= 4 and "__builtin_ia32_" not in t and
                    "qcpo__mm256_blend_ps(&c, &a, &b, 0x5a);" in t and re.search(r"qcpo__mm256_blend_ps\(&qcpv_h\d+, &c, &qcpv_h\d+, 0x33\);", t) and
                    re.search(r"qcpo__mm256_permute_ps\(&d, &qcpv_h\d+, 0x1b\);", t) and
                    "qcpo__mm256_extractf128_ps(&e, &d, 1);" in t),
     pre=False, extra=["--preprocessed"])
case("R41 negative: the builtin call lacks the header macro's inner `(__m256)` cast layer, so it does not match and is left alone (fails closed in R31)",
     R41_POS.replace("(__v8sf)(__m256)(b), (int)(0x5a)", "(__v8sf)(b), (int)(0x5a)"), "reject:R31", pre=False, extra=["--preprocessed"])
R41_NEG2 = r"""typedef float __v8sf __attribute__((__vector_size__(32)));
typedef float __m256 __attribute__((__vector_size__(32), __aligned__(32)));
typedef long long __m256i __attribute__((__vector_size__(32), __aligned__(32)));
extern __m256 _mm256_loadu_ps(const float *);
extern void _mm256_storeu_si256(__m256i *, __m256i);
void k(__m256i *o, const float *p) {
  __m256 a = _mm256_loadu_ps(p);
  __m256i c = ((__m256i)__builtin_ia32_blendps256((__v8sf)(__m256)(a), (__v8sf)(__m256)(a), (int)(0x5a)));
  _mm256_storeu_si256(o, c);
}
"""
case("R41 negative: the result cast type (`__m256i`) differs from the macro's (`__m256`) -> not folded, fails closed",
     R41_NEG2, "reject:R31", pre=False, extra=["--preprocessed"])

# ---- R42 / R31 parenthesised assignment target -----------------------------------------------
R42_POS = xfx(r"""  __m256 x = a, y = _mm256_add_ps(x, b), z;
  const __m256 w = b, u = _mm256_mul_ps(w, y);
  z = _mm256_mul_ps(x, y);
  (r) = _mm256_add_ps(z, u);
  (x) = r;
  r = _mm256_sub_ps(x, w);
  _mm256_storeu_ps(out + 16, r);
  _mm256_storeu_ps(out + 24, z);""")


def r42_chk(t, rw, js):
    c = code_only(t)
    return (len([e for e in rw if e["rule"] == "R42"]) == 2 and "x = a, y" not in c and "w = b, u" not in c and
            re.search(r"__m256 x;\s*qcp_copy___m256\(&x, &a\);", c) and re.search(r"__m256 z;", c) and
            exec_equal_xc(R42_POS, t, js))


case("R42 + R31 paren target positive (x86 X-C): `T x = a, y = e, z;` (and a `const` pair) is split into one declaration per variable in order "
     "(later initialisers see earlier ones); an assignment target in redundant parentheses `(r) = e;` is accepted; host gcc equal",
     R42_POS, "ok", r42_chk, pre=False)
case("R31 paren target negative: `(x) += y` on a vector (GCC vector operator, not a call or plain assignment) is still rejected",
     xfx("  __m256 x = a;\n  (x) += b;\n  _mm256_storeu_ps(out, x);", main=False), "reject:R31", pre=False)
case("R42 negative: a mixed declaration `__m256 x = a, *px = &x;` (pointer declarator) is not split and is rejected by R31",
     xfx("  __m256 x = a, *px = &x;\n  _mm256_storeu_ps(out, *px);", main=False), "reject:R31", pre=False)
case("R42 negative control: single-declarator vector declarations and scalar multi-declarations are not touched",
     xfx("  __m256 x = a;\n  float s = 1.0f, t = 2.0f;\n  x = _mm256_add_ps(x, b);\n  _mm256_storeu_ps(out, x);\n  out[8] = s + t;", main=False), "ok",
     lambda t, rw, js: not [e for e in rw if e["rule"] == "R42"] and "float s = 1.0f, t = 2.0f;" in t, pre=False)
