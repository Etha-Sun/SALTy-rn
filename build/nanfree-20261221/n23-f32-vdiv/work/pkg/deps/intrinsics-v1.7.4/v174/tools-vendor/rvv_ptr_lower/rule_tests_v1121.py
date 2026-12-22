# v1.12.1 fixtures: G-R24w (written by-value vector parameters, all X-C ISAs), R35 (comma increment of `for`), R36 (bare loop condition
# -> `!= 0`). Exec'd by rule_tests.py after rule_tests_v112.py; uses `case`, `ev`, `code_only`, `Path`, `re`, `json`, `subprocess`,
# `tempfile`, `HERE`, `L`, `exec_equal`, `exec_equal_xc`, `xfx`, `k_text`, `nxfx`, `nx_exec_equal`, `NX`.

# ---- R35 / R36 -------------------------------------------------------------------------------
R3536_POS = r"""#include <stdio.h>
#include <stddef.h>
static const int buf[16] = {1, -2, 3, -4, 5, -6, 7, -8, 9, -10, 11, -12, 13, -14, 15, -16};
int f_comma2(const int* p, size_t n) { int s = 0; size_t a; for (a = n; a; a -= 1, p += 2) { s += *p; } return s * 10 + (int)(p - buf); }
int f_comma3(const int* p, int n) { int s = 0, k = 0; int i; for (i = n; i != 0; i -= 1, p += 1, k ^= 1) { s += *p * (k + 1); } return s * 10 + k; }
int f_shadow(int n) { int q = 1, s = 0; for (int a = n; a; a -= 1, q += 1) { int q2 = q * 3; { int q = 100; s += q + q2; } } return s * 10 + q; }
int f_break(const int* p, int n) { int s = 0; for (; n; n -= 1, p += 1) { if (*p == 5) break; s += *p; } return s * 100 + n; }
int f_innercont(int n, int m) { int s = 0; int x; for (x = n; x; x -= 1, s += 2) { for (int y = 0; y < m; y++) { if (y == 1) continue; s += y; } } return s; }
int f_switch(int n) { int s = 0; int x; for (x = n; x; x -= 1, s += 1) { switch (x & 3) { case 0: s += 5; break; case 1: s += 7; break; default: s += 1; } } return s; }
int f_whileptr(const int* p, int n) { int s = 0; const int* e = p + n; while (e - p) { s += *p; p += 1; } return s; }
int f_whilederef(const char* t) { int s = 0; while (*t) { s += *t; t++; } return s; }
int f_andmask(unsigned a, unsigned m) { int c = 0; for (; a & m; ) { a >>= 1; c++; } return c; }
int f_do(int n) { int s = 0; do { s += n; n -= 1; } while (n); return s; }
int f_dopre(int n) { int s = 0; do { s += n; } while (--n); return s; }
int f_ptrfor(const int* p) { int s = 0; const int* q = p; for (; q; ) { s += *q; q = 0; } return s; }
int f_same(unsigned a, int b) { int c = 0; while (a < 3u) { a++; c++; } while (a && b) { a--; b--; c += 2; } while (!a) { a = 1; c += 5; } while (b != 0) { b--; c += 7; } for (;;) { if (c) break; } while (1) { break; } return c; }
int main(void) {
  printf("%d %d %d %d %d %d %d %d %d %d %d %d %d\n", f_comma2(buf, 3), f_comma3(buf, 4), f_shadow(4), f_break(buf, 9), f_innercont(3, 3), f_switch(6),
         f_whileptr(buf, 5), f_whilederef("hello"), f_andmask(0xf0u, 0x30u), f_do(5), f_dopre(5), f_ptrfor(buf), f_same(1u, 4));
  return 0;
}
"""


def r3536_chk(t, rw):
    c = code_only(t)
    r35 = [e for e in rw if e["rule"] == "R35"]
    r36 = [e for e in rw if e["rule"] == "R36"]
    return (not re.search(r"\bfor\s*\([^;{}]*;[^;{}]*;[^){}]*,", c) and
            re.search(r"for \(a = n; a != 0; \) \{\s*\{ s \+= \*p; \}\s*a -= 1;\s*p \+= 2;\s*\}", c) and
            re.search(r"for \(i = n; i != 0; \) \{\s*\{[^{}]*\}\s*i -= 1;\s*p \+= 1;\s*k \^= 1;\s*\}", c) and
            re.search(r"for \(int a = n; a != 0; \) \{\s*\{\s*int q2 = q \* 3;.*?\}\s*\}\s*a -= 1;\s*q \+= 1;\s*\}", c, re.S) and
            re.search(r"for \(; n != 0; \) \{\s*\{ if \(\*p == 5\) break; s \+= \*p; \}\s*n -= 1;\s*p \+= 1;\s*\}", c) and
            "while (e - p) " not in c and "while ((e - p) != 0) {" in c and
            "while ((*t) != 0) {" in c and "for (; (a & m) != 0; ) {" in c and
            c.count("} while (n != 0);") == 2 and "for (; q != 0; ) {" in c and
            "while (a < 3u)" in c and "while (a && b)" in c and "while (!a)" in c and "while (b != 0)" in c and
            "for (;;)" in c and "while (1)" in c and
            len([e for e in r35 if e["original"] == ""]) == 2 * 6 and len(r36) == 9 + 1 and
            exec_equal(R3536_POS, t))


case("R35 + R36 positive (x86): comma increments of two and three expressions moved to the end of a braced body (scope kept by the extra block; break, "
     "inner-loop continue and switch in the body), bare while/for/do conditions (identifier, pointer difference, dereference, mask, pointer) -> `!= 0`, "
     "R15 `--n` condition -> `n != 0`; comparisons, `&&`, `!`, `1`, empty conditions untouched; host gcc equal", R3536_POS, "ok", r3536_chk, pre=False)
case("R35 + R36 positive (rvv profile): same scalar fixture", R3536_POS, "ok", r3536_chk, pre=False, isa="rvv")
case("R35 + R36 positive (neon profile): same scalar fixture", R3536_POS, "ok", r3536_chk, pre=False, isa="neon")
case("R35 + R36 positive (hvx profile): same scalar fixture", R3536_POS, "ok", r3536_chk, pre=False, isa="hvx")

for _i, (_nm, _src, _rule) in enumerate([
    ("body contains continue", "int f(int n) { int s = 0; int a; for (a = n; a != 0; a -= 1, s += 1) { if (a == 2) continue; s += 3; } return s; }\n", "R35"),
    ("continue inside a switch in the body", "int f(int n) { int s = 0; int a; for (a = n; a != 0; a -= 1, s += 1) { switch (a) { case 2: continue; default: s += 3; } } return s; }\n", "R35"),
    ("continue in a nested block of the body", "int f(int n) { int s = 0; int a; for (a = n; a != 0; a -= 1, s += 1) { if (a) { { continue; } } s += 3; } return s; }\n", "R35"),
    ("body is not a block", "int f(int n) { int s = 0; int a; for (a = n; a != 0; a -= 1, s += 1) s += 3; return s; }\n", "R35"),
    ("increment inside a macro", "#define INC a -= 1, s += 1\nint f(int n) { int s = 0; int a; for (a = n; a != 0; INC) { s += 3; } return s; }\n", "MACRO"),
]):
    case(f"R35 rejected {_i:02d}: {_nm}", _src, "reject:" + _rule, pre=False)

for _i, (_nm, _src) in enumerate([
    ("bare condition inside a macro", "#define NZ(x) (x)\nint f(int n) { int s = 0; while (NZ(n)) { n -= 1; s += 1; } return s; }\n"),
]):
    case(f"R36 rejected {_i:02d}: {_nm}", _src, "reject:MACRO", pre=False)

case("R35 negative control: a nested loop's own continue does not block the outer comma increment (rewritten), the inner loop is left as is",
     "int f(int n, int m) { int s = 0; int x; for (x = n; x != 0; x -= 1, s += 2) { for (int y = 0; y != m; y++) { if (y == 1) continue; s += y; } } return s; }\n",
     "ok", lambda t, rw: len([e for e in rw if e["rule"] == "R35" and e["original"] == ""]) == 2 and "continue" in t, pre=False)
case("R35 negative control: a plain single-expression increment is not touched",
     "int f(int n) { int s = 0; for (int a = n; a != 0; a -= 1) { s += 1; } return s; }\n", "ok",
     lambda t, rw: not [e for e in rw if e["rule"] in ("R35", "R36")], pre=False)

# ---- G-R24w ------------------------------------------------------------------------------------
G24_DEFS = r"""
static __m256 bump(__m256 x, __m256 y) {
  x = _mm256_add_ps(x, y);
  x = _mm256_mul_ps(x, y);
  return x;
}
static void twice(float* p, __m256 v, __m256 w) {
  v = _mm256_add_ps(v, w);
  _mm256_storeu_ps(p, v);
  v = w;
  _mm256_storeu_ps(p + 8, v);
}
static __m256 chain(__m256 x, __m256 y) {
  for (int i = 0; i < 3; i++) { x = bump(x, y); }
  return x;
}
"""
G24 = xfx(r"""  r = bump(a, b);
  twice(out, r, b);
  r = chain(r, b);
  _mm256_storeu_ps(out + 16, r);
  twice(out + 24, a, b);""", defs=G24_DEFS)


def g24_chk(t, rw, js):
    c = code_only(t)
    fns = {f["function"]: f for f in js["xc"]["converted_functions"]}
    return (re.search(r"static void bump\(__m256 \*qcp_r, const __m256 \*qcpp_x, const __m256 \*qcpp_y\) \{\s*__m256 x;\s*qcp_copy___m256\(&x, qcpp_x\);\s*"
                      r"\{\s*__m256 qcpv_t\d+;\s*qcpo__mm256_add_ps\(&qcpv_t\d+, &x, qcpp_y\);\s*qcp_copy___m256\(&x, &qcpv_t\d+\);", c) and
            re.search(r"static void twice\(float\* p, const __m256 \*qcpp_v, const __m256 \*qcpp_w\) \{\s*__m256 v;\s*qcp_copy___m256\(&v, qcpp_v\);", c) and
            "qcp_copy___m256(&v, qcpp_w);" in c and
            re.search(r"qcpo__mm256_storeu_ps\(p \+ 8, &v\);", c) and
            re.search(r"static void chain\(__m256 \*qcp_r, const __m256 \*qcpp_x, const __m256 \*qcpp_y\) \{\s*__m256 x;\s*qcp_copy___m256\(&x, qcpp_x\);", c) and
            [p["role"] for p in fns["bump"]["params"]] == ["const-ptr-copy-in", "const-ptr"] and
            [p["role"] for p in fns["twice"]["params"]] == ["unchanged", "const-ptr-copy-in", "const-ptr"] and
            "(*qcpp_x)" not in c and "(*qcpp_v)" not in c and
            len([e for e in rw if e["rule"] == "R24" and e["original"] == "" and "qcpp_" in e["rewritten"]]) == 3 and
            no_byvalue(t) and exec_equal_xc(G24, t, js))


case("G-R24w positive (x86): a by-value vector parameter that the body assigns (from an intrinsic result, from another parameter, in a loop, "
     "passed on to another helper) becomes `const T *qcpp_x` plus the local copy `T x; qcp_copy_T(&x, qcpp_x);`; unwritten parameters stay read-only "
     "pointers; host gcc equal", G24, "ok", g24_chk, pre=False)

G24_NEON_DEFS = r"""static inline xnn_simd_f32_t bumpn(xnn_simd_f32_t x, xnn_simd_f32_t y) { x = vaddq_f32(x, y); x = vmulq_f32(x, y); return x; }
"""
G24_NEON = nxfx("  r = bumpn(a, b);\n  qcp_vst1q_f32(out, &r);", defs=G24_NEON_DEFS)
case("G-R24w positive (neon X-C, shim-style unit): written parameter of a static inline helper gets the local copy; host gcc equal", G24_NEON, "ok",
     lambda t, rw, js: (re.search(r"void bumpn\(xnn_simd_f32_t \*qcp_r, const xnn_simd_f32_t \*qcpp_x, const xnn_simd_f32_t \*qcpp_y\) \{\s*xnn_simd_f32_t x;\s*"
                                  r"qcp_copy_float32x4_t\(&x, qcpp_x\);", code_only(t)) and nx_exec_equal(G24_NEON, t)),
     isa="neon", extra=NX)

for _i, (_nm, _defs, _rule) in enumerate([
    ("written parameter with a GCC vector operator (`v += w`, not a call or plain assignment)",
     "static void wr(float* p, __m256 v, __m256 w) { v += w; _mm256_storeu_ps(p, v); }\n", "R31"),
    ("address of a written parameter taken into a pointer",
     "static void wa(float* p, __m256 v) { v = _mm256_set1_ps(1.0f); __m256 *q = &v; _mm256_storeu_ps(p, *q); }\n", "R31"),
]):
    case(f"G-R24w rejected {_i:02d}: {_nm}", xfx("  r = a;", defs=_defs, main=False), "reject:" + _rule, pre=False)
