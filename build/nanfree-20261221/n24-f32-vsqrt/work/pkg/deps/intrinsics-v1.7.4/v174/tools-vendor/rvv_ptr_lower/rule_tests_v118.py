# v1.18 fixtures: R51 (__builtin_expect / __builtin_expect_with_probability). Exec'd by rule_tests.py after rule_tests_v117.py.
# Scalar C; every ok-fixture runs the original and the rewritten program on the host (gcc -O0 / -O2) and compares stdout.

R51_HEAD = """typedef unsigned long size_t;
int printf(const char *fmt, ...);
enum { HINT_ONE = 1 };
"""
R51_POS = R51_HEAD + """#define LIKELY(x) __builtin_expect(!!(x), 1)
static int cnt;
static int bump(void) { return ++cnt; }
static int f(size_t nc, int k, const int *p, double d, unsigned long long big, _Bool b, signed char sc) {
  int r = 0;
  while (__builtin_expect(nc >= 16, 1) != 0) { nc -= 16; r++; }
  while (__builtin_expect(nc > 3, HINT_ONE)) { nc -= 3; r += 2; }
  if (__builtin_expect(k, 0)) r += 10;
  if (__builtin_expect(p != 0, 1 + 0) && __builtin_expect(*p > 1, (int) sizeof(int) - 4)) r += 100;
  for (int i = 0; __builtin_expect_with_probability(i < 3, 1, 0.5); i++) r += 1000;
  do { r += 1; } while (__builtin_expect(nc > 7, 0));
  r += (__builtin_expect(k > 2, 1) ? 7 : 8);
  r += !__builtin_expect(big, 0) ? 11 : 12;
  r += __builtin_expect(b, 1) == 1 ? 13 : 14;
  r += (__builtin_expect(sc, 0) != 0) + (0 == __builtin_expect(k & 1, 1));
  r += (__builtin_expect(bump() < 3, 1) != 0);
  r += (__builtin_expect(cnt, 0) != 0) * 3;
  r += (d > 0.5 ? 1 : 0) + (LIKELY(k) ? 5 : 6);
  return r;
}
int main(void) {
  int arr[2] = {2, 3};
  for (int k = 0; k < 4; k++)
    printf("%d\\n", f((size_t) (k * 9 + 2), k, k & 1 ? arr : 0, k * 0.4, (unsigned long long) k * 77, (_Bool) (k & 2), (signed char) (k - 2)));
  return 0;
}
"""


def r51_run(text, opt):
    with tempfile.TemporaryDirectory(prefix="r51exec_") as tmp:
        c = Path(tmp) / "p.c"
        c.write_text(text)
        b = Path(tmp) / "p.exe"
        r = subprocess.run(["gcc", opt, "-w", "-o", str(b), str(c)], capture_output=True, text=True)
        if r.returncode:
            return None
        q = subprocess.run([str(b)], capture_output=True, text=True, timeout=60)
        return q.returncode, q.stdout


def r51_exec_ok(orig, new):
    for opt in ("-O0", "-O2"):
        a, b = r51_run(orig, opt), r51_run(new, opt)
        if a is None or b is None or a != b or a[0] != 0 or len(a[1].split()) != 4:
            return False
    return True


def r51_pos_check(t, rw):
    c = code_only(t)
    return (len(ev(rw, "R51")) == 14 and
            "while ((nc >= 16) != 0) {" in c and "while ((nc > 3)) {" in c and "if ((k)) r += 10;" in c and
            "if ((p != 0) && (*p > 1)) r += 100;" in c and "for (int i = 0; (i < 3); i++)" in c and "while ((nc > 7));" in c and
            "r += ((k > 2) ? 7 : 8);" in c and "r += !(big) ? 11 : 12;" in c and "r += (b) == 1 ? 13 : 14;" in c and
            "((sc) != 0) + (0 == (k & 1))" in c and "((bump() < 3) != 0)" in c and "((cnt) != 0) * 3" in c and
            "#define LIKELY(x) __builtin_expect(!!(x), 1)" in c and c.count("__builtin_expect") == 1 and
            r51_exec_ok(R51_POS, t))


for _isa in ("neon", "x86", "rvv"):
    case(f"R51 positive ({_isa}): `__builtin_expect(e, c)` / `__builtin_expect_with_probability(e, c, p)` become `(e)` in conditions (if/while/do/for, `?:`, `!`, `&&`, "
         "`== 0/1`, `!= 0`), for integer, bool, char, unsigned long long and pointer e, constant hints of several shapes; `e` evaluated once (bump); a macro-spelled call is left alone; "
         "same output as the original", R51_POS, "ok", r51_pos_check, isa=_isa, pre=(_isa != "rvv"))

_c51 = json.loads((HERE / "config.json").read_text())
_c51["isa"]["neon"]["enable_r51"] = False
R51_OFF_CFG = _xc_dir / "neon-r51-off.json"
R51_OFF_CFG.write_text(json.dumps(_c51, indent=1))
case("R51 control (neon): with enable_r51 = false the calls stay and no R51 event is logged", R51_POS, "ok",
     lambda t, rw: not ev(rw, "R51") and code_only(t).count("__builtin_expect") == 15, isa="neon", extra=["--config", str(R51_OFF_CFG)])


def r51_fx(stmt, head=""):
    return R51_HEAD + head + "static long fn(long);\nint k(int x, int y, double d, int *p) {\n  int r = 0;\n  " + stmt + "\n  return r;\n}\n"


R51_NEG = [
    ("the program declares the function itself (a user declaration, not the implicit builtin declaration)", r51_fx("if (__builtin_expect(x, 1)) r++;", head="long __builtin_expect(long, long);\n")),
    ("the hint is not a constant", r51_fx("if (__builtin_expect(x, y)) r++;")),
    ("the value is used in arithmetic (the call has type long)", r51_fx("r += __builtin_expect(x, 1);")),
    ("the value is a function argument", r51_fx("r += (int) fn(__builtin_expect(x, 1));")),
    ("the value is returned", "long k(int x) { return __builtin_expect(x, 1); }\n"),
    ("e is a double (the call converts it to long)", r51_fx("if (__builtin_expect(d, 1)) r++;")),
    ("a call nested in the first argument", r51_fx("if (__builtin_expect(__builtin_expect(x, 1), 1)) r++;")),
    ("compared with a non-literal", r51_fx("if (__builtin_expect(x, 1) == y) r++;")),
    ("the hint of with_probability is not a constant", r51_fx("if (__builtin_expect_with_probability(x, y, 0.5)) r++;")),
    ("compared with a literal but through an addition", r51_fx("if (__builtin_expect(x, 1) + 1 == 2) r++;")),
]
for _i, (_n, _s) in enumerate(R51_NEG):
    case(f"R51 rejected {_i:02d} (neon): {_n}", _s, "reject:R51", isa="neon")

case("R51 not applied (neon): other builtins (`__builtin_unreachable`, `__builtin_popcount`), a function named like a hint and a macro-spelled call are untouched, no R51 event",
     R51_HEAD + "#define LIKELY(x) __builtin_expect(!!(x), 1)\nint my_expect(int a, int b);\nint k(int x) {\n  if (LIKELY(x)) return __builtin_popcount(x) + my_expect(x, 1);\n  __builtin_unreachable();\n}\n",
     "ok", lambda t, rw: not ev(rw, "R51") and "__builtin_popcount(x)" in t and "my_expect(x, 1)" in t and "LIKELY(x)" in t, isa="neon")
