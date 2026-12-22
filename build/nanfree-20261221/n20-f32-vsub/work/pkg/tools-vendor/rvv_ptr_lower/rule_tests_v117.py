# v1.17 fixtures: R49 (restrict in the type name of an explicit cast). Exec'd by rule_tests.py after rule_tests_v116.py.
# Scalar C only; every ok-fixture runs the original and the rewritten program on the host (gcc -O0 / -O2) and compares stdout.

R49_HEAD = """typedef unsigned long size_t;
int printf(const char *fmt, ...);
"""
R49_POS = R49_HEAD + """#define TOC(x) ((const int *restrict) (x))
static int g[8] = {1, 2, 3, 4, 5, 6, 7, 8};
static int *const gq = (int *restrict) 0;
static int use(const int *restrict p, const int *restrict q) { return p[0] * 10 + q[1]; }
static void callee(void (*fp)(int *restrict)) { (void) fp; }
static void target(int *restrict z) { (void) z; }
static int gnu(int *__restrict w, int *__restrict__ w2) { return w[0] + w2[0]; }
int main(void) {
  const int *tab[3] = { &g[0], &g[2], &g[4] };
  const int **a = (const int**restrict) tab;
  const int *const * b = (const int * restrict * restrict) tab;
  int *c = (int *restrict) &g[3];
  int *d = (int *const restrict) &g[4];
  int *e = (int * restrict volatile) &g[5];
  int (*arr)[4] = (int (*restrict)[4]) g;
  char *ch = (char *restrict) (void *restrict) &g[1];
  int s = use((const int *restrict) &g[0], TOC(&g[1])) + TOC(&g[2])[0] + TOC(&g[3])[1];
  int t = 0;
  for (const int *restrict p = (const int *restrict) g; p < (const int *restrict) (g + 4); p++) t += *p;
  int cm = (int) *(int * /* restrict */ restrict) &g[6];
  callee((void (*)(int *restrict)) target);
  int *u1 = (int *__restrict) &g[2];
  int *const *u2 = (int *__restrict__ const * __restrict) &u1;
  printf("%d %d\\n", *u1, **u2 + gnu(&g[0], &g[1]));
  printf("%d %d %d %d %d %d %d %d %d %d\\n", **a, **b, *c, *d, *e, (*arr)[2], (int) *ch, s, t, cm);
  return gq == 0 ? 0 : 1;
}
"""


def r49_run(text, opt):
    with tempfile.TemporaryDirectory(prefix="r49exec_") as tmp:
        c = Path(tmp) / "p.c"
        c.write_text(text)
        b = Path(tmp) / "p.exe"
        r = subprocess.run(["gcc", opt, "-w", "-o", str(b), str(c)], capture_output=True, text=True)
        if r.returncode:
            return None
        q = subprocess.run([str(b)], capture_output=True, text=True, timeout=60)
        return q.returncode, q.stdout


def r49_exec_ok(orig, new):
    for opt in ("-O0", "-O2"):
        a, b = r49_run(orig, opt), r49_run(new, opt)
        if a is None or b is None or a != b or a[0] != 0 or not a[1].strip():
            return False
    return True


def r49_pos_check(t, rw):
    c = code_only(t)
    ev49 = ev(rw, "R49")
    return (len(ev49) == 17 and
            "#define TOC(x) ((const int *) (x))" in c and
            "static int *const gq = (int *) 0;" in c and
            "const int **a = (const int**) tab;" in c and
            "const int *const * b = (const int * *) tab;" in c and
            "int *c = (int *) &g[3];" in c and
            "int *d = (int *const) &g[4];" in c and
            "int *e = (int * volatile) &g[5];" in c and
            "int (*arr)[4] = (int (*)[4]) g;" in c and
            "char *ch = (char *) (void *) &g[1];" in c and
            "int s = use((const int *) &g[0], TOC(&g[1])) + TOC(&g[2])[0] + TOC(&g[3])[1];" in c and
            "for (const int *restrict p = (const int *) g; p < (const int *) (g + 4); p++) t += *p;" in c and
            "int cm = (int) *(int * /* restrict */) &g[6];" in t and
            "callee((void (*)(int *)) target);" in c and
            "int *u1 = (int *) &g[2];" in c and "int *const *u2 = (int * const *) &u1;" in c and
            "static int gnu(int *restrict w, int *restrict w2)" in c and      # the declarations keep the qualifier (R19 spells it `restrict`)
            "static int use(const int *restrict p, const int *restrict q)" in c and
            "static void callee(void (*fp)(int *restrict))" in c and "static void target(int *restrict z)" in c and
            c.count("restrict") == 7 and
            r49_exec_ok(R49_POS, t))


for _isa in ("neon", "x86", "rvv"):
    case(f"R49 positive ({_isa}): `restrict` deleted from the type names of explicit casts (tight and spaced spellings, both levels, with const/volatile, "
         "pointer to array, nested casts, function-pointer type with a restrict parameter, loop header, file-scope initialiser, macro body once, comment kept); "
         "parameters and locals keep theirs; same output as the original",
         R49_POS, "ok", r49_pos_check, isa=_isa, pre=(_isa != "rvv"))

R49_KEEP = R49_HEAD + """typedef int *restrict rp;
struct S { int *restrict m; };
static int g[4] = {1, 2, 3, 4};
int *restrict gr;
static int f1(int *restrict a, const int *restrict b);
static int f1(int *restrict a, const int *restrict b) { return a[0] + b[1]; }
static int f2(int a[restrict], int n) { return a[n]; }
int main(void) {
  int *restrict loc = &g[0];
  rp q = &g[1];
  struct S st;
  st.m = &g[2];
  int restricted = 3;
  const char *msg = "(int *restrict) p";   /* (int *restrict) in a comment */
  int sz = (int) sizeof(int *restrict);
  int *restrict cl = (int *restrict) { &g[3] };
  int v = (int) restricted + (int) *(rp) &g[1];
  gr = &g[0];
  printf("%d %d %d %d %d %d %d %s\\n", *loc, *q, *st.m, v, sz > 0, f1(loc, q) + f2(g, 2), (int) (*cl != 0), msg);
  return 0;
}
"""


def r49_keep_check(t, rw):
    c = code_only(t)
    return (not ev(rw, "R49") and "typedef int *restrict rp;" in c and "struct S { int *restrict m; };" in c and "int *restrict gr;" in c and
            "static int f1(int *restrict a, const int *restrict b);" in c and "int f2(int a[restrict], int n)" in c and
            "int *restrict loc = &g[0];" in c and "sizeof(int *restrict)" in c and "(int *restrict) { &g[3] }" in c and
            "(rp) &g[1]" in c and '"(int *restrict) p"' in t and "/* (int *restrict) in a comment */" in t and "int restricted = 3;" in c and
            r49_exec_ok(R49_KEEP, t))


case("R49 not applied (neon): `restrict` in typedefs, struct members, parameters (also `a[restrict]`), locals, file-scope declarations, sizeof, a compound literal, "
     "a typedef'd restrict used in a cast, strings, comments and an identifier `restricted` is kept; no R49 event",
     R49_KEEP, "ok", r49_keep_check, isa="neon")

_c49 = json.loads((HERE / "config.json").read_text())
_c49["isa"]["neon"]["enable_r49"] = False
R49_OFF_CFG = _xc_dir / "neon-r49-off.json"
R49_OFF_CFG.write_text(json.dumps(_c49, indent=1))
case("R49 control (neon): with enable_r49 = false the casts keep their `restrict` and no R49 event is logged", R49_POS, "ok",
     lambda t, rw: not ev(rw, "R49") and "(const int**restrict) tab" in t and "(const int * restrict * restrict) tab" in t,
     isa="neon", extra=["--config", str(R49_OFF_CFG)])
case("R49 positive (neon): a cast without restrict is untouched and a cast between two unqualified pointer types in the same statement is still rewritten once",
     R49_HEAD + "int main(void) { int x = 1; int *p = &x; char *q = (char *) p; int *r = (int *restrict) q; printf(\"%d\\n\", *r + (int) (long) (void *) 0); return 0; }\n",
     "ok", lambda t, rw: len(ev(rw, "R49")) == 1 and "char *q = (char *) p;" in t and "int *r = (int *) q;" in t and "(void *) 0" in t, isa="neon")
