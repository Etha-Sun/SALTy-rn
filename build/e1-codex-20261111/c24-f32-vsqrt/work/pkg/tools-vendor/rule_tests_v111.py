# v1.11 fixtures: R23b (several `*p++`-like sites per statement; call arguments; both sides of an
# assignment; multi-declarator declarations), R33 (x86 --preprocessed: in-unit intrinsic wrapper
# definitions are removed after the redirect), NEON R29 enabled. Loaded by rule_tests.py (exec).

# ---- R23b ---------------------------------------------------------------------------------------
R23B_POS = """#include <stdint.h>
#include <stdio.h>
static int8_t buf[16] = {1, -2, 3, -4, 5, -6, 7, -8, 9, -10, 11, -12, 13, -14, 15, -16};
static int h(int a, int b) { return a * 3 + b; }
int f_callarg(const int8_t* p) { int x = h(*p++, 2); return x * 100 + p[0]; }
int f_callarg_assign(const int8_t* p) { int x; x = h(*p++, 5); return x * 100 + p[0]; }
int f_two(const int8_t* p, const int8_t* q) { int x = *p++ + *q++; return x * 1000 + p[0] * 10 + q[0]; }
int f_twocall(const int8_t* p, const int8_t* q) { int x; x = h(*p++, *q++); return x * 1000 + p[0] * 10 + q[0]; }
int f_copy(int8_t* a, const int8_t* b) { *a++ = *b++; return a[-1] * 100 + a[0] * 10 + b[0]; }
int f_lhs(int8_t* a, int8_t v) { *a++ = v; return a[-1] * 100 + a[0]; }
int f_lhs_pre(int8_t* a, int8_t v) { *++a = v; return a[-1] * 100 + a[0]; }
int f_multi(const int8_t* p, const int8_t* q, const int8_t* r) {
  int x = *p++, y = *q++, z = *r--;
  return x * 10000 + y * 100 + z + p[0] + q[0] + r[0];
}
int f_multi_pre(const int8_t* p, const int8_t* q) { int x = *++p, y = *q++; return x * 1000 + y * 10 + p[0] + q[0]; }
int f_multi_dep(const int8_t* p, const int8_t* q) { int x = *p++, y = x + *q++; return x * 1000 + y * 10 + p[0] + q[0]; }
int f_nested(const int8_t* p, const int8_t* q) { int x = h(h(*p++, 1), *q++); return x * 1000 + p[0] + q[0]; }
int f_call_pre(const int8_t* p) { int x = h(*++p, 4); return x * 100 + p[0]; }
int f_loop(int8_t* a, const int8_t* b, int n) { do { *a++ = *b++; n--; } while (n != 0); return a[-1] * 100 + b[0]; }
int main(void) {
  int8_t d[8] = {0, 0, 0, 0, 0, 0, 0, 0};
  const int8_t* b = buf;
  printf("%d %d %d %d\\n", f_callarg(b), f_callarg_assign(b), f_two(b, b + 3), f_twocall(b, b + 5));
  printf("%d %d %d\\n", f_copy(d, b + 2), f_lhs(d + 1, 7), f_lhs_pre(d + 2, 9));
  printf("%d %d %d %d\\n", f_multi(b, b + 4, b + 9), f_multi_pre(b, b + 6), f_multi_dep(b + 1, b + 7), f_nested(b + 2, b + 8));
  printf("%d %d\\n", f_call_pre(b + 3), f_loop(d, b + 1, 4));
  for (int i = 0; i < 8; i++) printf("%d ", d[i]);
  printf("\\n");
  return 0;
}
"""


def r23b_pos_check(orig):
    def chk(t, rw):
        r = [e for e in rw if e["rule"] == "R23"]
        ins = [e for e in r if e["original"] == ""]
        ops = [e for e in r if e["original"] != ""]
        # 22 sites; one inserted group per statement and side: 11 post groups + 3 pre groups
        return (len(ops) == 22 and len(ins) == 14 and not R23_LEFT.search(t) and not R23_LEFT2.search(t) and
                "int x = h(*p, 2); p += 1;" in t and
                "int x = *p + *q; p += 1; q += 1;" in t and
                "*a = *b; a += 1; b += 1;" in t and
                "int x = *p, y = *q, z = *r; p += 1; q += 1; r -= 1;" in t and
                "p += 1; int x = *p, y = *q; q += 1;" in t and
                "int x = *p, y = x + *q; p += 1; q += 1;" in t and
                "p += 1; int x = h(*p, 4);" in t and
                "a += 1; *a = v;" in t and
                exec_equal(orig, t))
    return chk


case("R23b positive (x86): call arguments, several sites, both sides of an assignment, multi-declarator declarations, prefix/postfix",
     R23B_POS, "ok", r23b_pos_check(R23B_POS), pre=False)
case("R23b positive (neon profile): same fixture", R23B_POS, "ok", r23b_pos_check(R23B_POS), pre=False, isa="neon")
case("R23b positive (hvx profile): same fixture", R23B_POS, "ok", r23b_pos_check(R23B_POS), pre=False, isa="hvx")

R23B_NEG_HEAD = ("#include <stdint.h>\nextern const int8_t gbuf[4];\nconst int8_t* gp;\n"
                 "int h(int a, int b); int h1(int a);\n")
for _name, _body in [
    ("same pointer twice in one expression", "int f(const int8_t* p) { int x = *p++ + *p++; return x; }"),
    ("same pointer in two declarators", "int f(const int8_t* p) { int x = *p++, y = *p++; return x + y; }"),
    ("a later declarator reads the pointer an earlier one advances",
     "int f(const int8_t* p, const int8_t* q) { int x = *p++, y = *q++ + p[1]; return x + y; }"),
    ("both arms of a conditional operator", "int f(const int8_t* p, const int8_t* q, int n) { int x = n ? *p++ : *q++; return x; }"),
    ("call argument inside a conditional arm", "int f(const int8_t* p, int n) { int x = n ? h1(*p++) : 0; return x; }"),
    ("call argument as right operand of &&", "int f(const int8_t* p, int n) { int x = n && h1(*p++); return x; }"),
    ("site under the comma operator", "int f(const int8_t* p, int n) { int x = (n, *p++); return x; }"),
    ("callee position of a call", "int f(int (**fp)(int)) { int x = (*fp++)(3); return x; }"),
    ("operand of sizeof (not evaluated)", "int f(const int8_t* p) { int x = (int)sizeof(*p++); return x; }"),
    ("one of two sites in a conditional arm", "int f(const int8_t* p, const int8_t* q, int n) { int x = *p++ + (n ? *q++ : 0); return x; }"),
    ("address of the second pointer taken",
     "int f(const int8_t* p, const int8_t* q) { const int8_t** qq = &q; int x = *p++ + *q++; return x + **qq; }"),
    ("second pointer volatile", "int f(const int8_t* p, const int8_t* volatile q) { int x = *p++ + *q++; return x; }"),
    ("second pointer global", "int f(const int8_t* p) { int x = *p++ + *gp++; return x; }"),
    ("second pointer function-local static",
     "int f(const int8_t* p) { static const int8_t* sq = gbuf; int x = *p++ + *sq++; return x; }"),
    ("left-hand side is a subscript holding the site", "void f(int8_t* a, const int* i, int8_t v) { a[*i++] = v; }"),
    ("right-hand side reads the pointer advanced on the left", "void f(int8_t* a) { *a++ = a[1]; }"),
    ("compound assignment with the site on the left", "void f(int8_t* a, int8_t v) { *a++ += v; }"),
    ("bare call statement", "void f(const int8_t* p) { h1(*p++); }"),
    ("call argument in a while condition", "int f(const int8_t* p) { int x = 0; while (h1(*p++)) { x++; } return x; }"),
    ("call argument in a for initialiser", "int f(const int8_t* p) { int x = 0; for (int y = h1(*p++); y < 3; y++) { x++; } return x; }"),
    ("declarator without a site after one with", "int f(const int8_t* p) { int y = 5, x = *p++; return x + y; }"),
    ("pointer declared in the same declaration (declarator without a site)",
     "int f(const int8_t* q) { const int8_t* p = q, x = *p++; return x; }"),
    ("two sites in one declarator of a multi-declarator declaration",
     "int f(const int8_t* p, const int8_t* q, const int8_t* r) { int x = *p++ + *q++, y = *r++; return x + y; }"),
    ("sites inside a macro expansion", "#define TWO(a, b) (*a++ + *b++)\nint f(const int8_t* p, const int8_t* q) { int x = TWO(p, q); return x; }"),
]:
    case("R23b rejected: " + _name, R23B_NEG_HEAD + _body + "\n", "reject:R23", pre=False)
case("R23b rejected (hvx profile): second pointer global", R23B_NEG_HEAD + "int f(const int8_t* p) { int x = *p++ + *gp++; return x; }\n",
     "reject:R23", pre=False, isa="hvx")
