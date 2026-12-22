# v1.16 fixtures: R48 (conditional dereference-increment initialiser). Exec'd by rule_tests.py after rule_tests_v115.py.
# Scalar C only: every fixture runs on the host with gcc (the rewritten and the original program must print the same, for the first
# program also the literal expected text); the table of pointers of the first program ends right before a PROT_NONE page, so a read of
# the entry that the false branch must not read crashes.

R48_HEAD = """typedef unsigned long size_t;
int printf(const char *fmt, ...);
void *mmap(void *addr, size_t len, int prot, int flags, int fd, long off);
int mprotect(void *addr, size_t len, int prot);
int g_cursor_out;
"""
R48_WORK = R48_HEAD + """static int work(const int **tab, int k) {
  const int **i = tab;
  const int *i0 = *i++;
  const int *i1 = 1 < k ? *i++ : i0;
  const int *i2 = 2 < k ? *i++ : i0;
  g_cursor_out = (int) (i - tab);
  return i0[0] + 10 * i1[0] + 100 * i2[0];
}
static int val[4] = {1, 2, 3, 4};
int main(void) {
  char *pg = mmap(0, 8192, 3, 0x22, -1, 0);
  mprotect(pg + 4096, 4096, 0);
  for (int k = 1; k <= 4; k++) {
    int n = k == 1 ? 1 : k == 2 ? 2 : 3;
    const int **tab = (const int **) (pg + 4096 - n * sizeof(const int *));
    for (int j = 0; j < n; j++) tab[j] = &val[j];
    int r = work(tab, k);
    printf("%d %d %d\\n", k, r, g_cursor_out);
  }
  return 0;
}
"""
R48_WORK_EXPECT = "1 111 1\n2 121 2\n3 321 3\n4 321 3\n"
R48_LOOP = R48_HEAD + """static int work2(int **tab, int n, int flag, int *zp) {
  int **cur = tab;
  int acc = 0;
  for (int r = 0; r < n; r++) {
    /* plain spacing variants */
    int *p = r == 0 && flag ? *cur++ : zp;
    {
      int *q=(r > 1 || !flag)?*cur++:p;
      int * const * unusedp = 0;
      acc = acc * 7 + p[0] + 3 * q[0];
    }
  }
  g_cursor_out = (int) (cur - tab);
  return acc;
}
static int val[8] = {5, 6, 7, 8, 9, 10, 11, 12};
int main(void) {
  int *tab[10];
  for (int j = 0; j < 10; j++) tab[j] = &val[j % 8];
  int zero = 100;
  for (int n = 0; n <= 4; n++)
    for (int flag = 0; flag <= 1; flag++) {
      int r = work2(tab, n, flag, &zero);
      printf("%d %d %d %d\\n", n, flag, r, g_cursor_out);
    }
  return 0;
}
"""


def r48_run(text, opt):
    with tempfile.TemporaryDirectory(prefix="r48exec_") as tmp:
        c = Path(tmp) / "p.c"
        c.write_text(text)
        b = Path(tmp) / "p.exe"
        r = subprocess.run(["gcc", opt, "-w", "-o", str(b), str(c)], capture_output=True, text=True)
        if r.returncode:
            return None
        q = subprocess.run([str(b)], capture_output=True, text=True, timeout=60)
        return q.returncode, q.stdout


def r48_exec_ok(orig, new, expect=None):
    for opt in ("-O0", "-O2"):
        a, b = r48_run(orig, opt), r48_run(new, opt)
        if a is None or b is None or a != b or a[0] != 0 or (expect is not None and a[1] != expect) or not a[1].strip():
            return False
    return True


def r48_work_check(t, rw):
    c = code_only(t)
    return (len(ev(rw, "R48")) == 2 and len(ev(rw, "R23")) == 2 and
            "const int *i1;\n  if (1 < k) { i1 = *i; i += 1; } else { i1 = i0; }" in c and
            "const int *i2;\n  if (2 < k) { i2 = *i; i += 1; } else { i2 = i0; }" in c and
            "const int *i0 = *i; i += 1;" in c and "?" not in c.split("static int work(")[1].split("int main")[0] and
            r48_exec_ok(R48_WORK, t, R48_WORK_EXPECT))


for _isa in ("neon", "x86", "rvv"):
    case(f"R48 positive ({_isa}): `const int *i1 = 1 < k ? *i++ : i0;` becomes a declaration and `if (cond) {{ r = *cur; cur += 1; }} else {{ r = fb; }}`; "
         "cursor value and the entries read are those of the original (the table ends at a guard page, so a read in the false branch would crash)",
         R48_WORK, "ok", r48_work_check, isa=_isa, pre=(_isa != "rvv"))

R48_LOOP_CFG_KEYS = None


def r48_loop_check(t, rw):
    c = code_only(t)
    return (len(ev(rw, "R48")) == 2 and "int *p;\n    if (r == 0 && flag) { p = *cur; cur += 1; } else { p = zp; }" in c and
            "int *q;\n      if ((r > 1 || !flag)) { q = *cur; cur += 1; } else { q = p; }" in c and
            r48_exec_ok(R48_LOOP, t))


case("R48 positive (neon): conditions with && / || / !, a fallback that is another local, nested block and loop body, tight spacing (`(c)?*cur++:p`), "
     "non-const pointer target; the program prints the same values as the original for 0..4 iterations and both flag values",
     R48_LOOP, "ok", r48_loop_check, isa="neon")

_c48 = json.loads((HERE / "config.json").read_text())
_c48["isa"]["neon"]["enable_r48"] = False
R48_OFF_CFG = _xc_dir / "neon-r48-off.json"
R48_OFF_CFG.write_text(json.dumps(_c48, indent=1))
case("R48 control (neon): with enable_r48 = false the same program is rejected by R23 as in v1.15 (no R48 event)", R48_WORK, "reject:R23", isa="neon",
     extra=["--config", str(R48_OFF_CFG)])


def r48_fx(stmt, params="const int **tab, int n, volatile int vf, int *out", pre_stmt="", head=""):
    return head + "int hf(int);\nint hv;\nvoid k(" + params + ") {\n  const int **i = tab;\n  const int *i0 = *tab;\n  " + pre_stmt + stmt + "\n  out[0] = 1;\n}\n"


R48_NEG = [
    ("the cursor is volatile", "void k(const int *volatile *tab, int n, int *out) {\n  const int *volatile *i = tab;\n  const int *i0 = *i;\n  const int *a = n > 1 ? *i++ : i0;\n  out[0] = a[0];\n}\n"),
    ("the address of the cursor is taken", r48_fx("const int *a = n > 1 ? *i++ : i0;\n  const int ***pp = &i;\n  out[1] = (int) (**pp == a);")),
    ("the cursor occurs again (false branch)", r48_fx("const int *a = n > 1 ? *i++ : i[0];")),
    ("the cursor occurs again (condition)", r48_fx("const int *a = i != tab ? *i++ : i0;")),
    ("the condition has a side effect", r48_fx("int m = n; const int *a = m++ < 2 ? *i++ : i0;")),
    ("the condition calls a function through a pointer", r48_fx("const int *a = fp(n) ? *i++ : i0;", params="const int **tab, int n, int (*fp)(int), int *out")),
    ("the true branch comes from a macro", "#define NEXT(p) (*p++)\n" + r48_fx("const int *a = n > 1 ? NEXT(i) : i0;")),
    ("a multi-declarator declaration", r48_fx("const int *a = n > 1 ? *i++ : i0, *b = i0;")),
    ("the target has a top-level const", r48_fx("const int *const a = n > 1 ? *i++ : i0;")),
    ("the target has a top-level restrict", r48_fx("const int *restrict a = n > 1 ? *i++ : i0;")),
    ("the target has a storage class", r48_fx("register const int *a = n > 1 ? *i++ : i0;")),
    ("the increment is in the false branch", r48_fx("const int *a = n > 1 ? i0 : *i++;")),
    ("a nested conditional", r48_fx("const int *a = n > 1 ? (n > 2 ? *i++ : i0) : i0;")),
    ("the increment is a prefix increment (`*++i`)", r48_fx("const int *a = n > 1 ? *++i : i0;")),
    ("the cursor is a parameter", "void k(const int **i, int n, int *out) {\n  const int *i0 = *i;\n  const int *a = n > 1 ? *i++ : i0;\n  out[0] = a[0];\n}\n"),
    ("the cursor is static", "void k(const int **tab, int n, int *out) {\n  static const int **i;\n  const int *i0 = *tab;\n  i = tab;\n  const int *a = n > 1 ? *i++ : i0;\n  out[0] = a[0];\n}\n"),
    ("the cursor is a global", "const int **gi;\nvoid k(const int **tab, int n, int *out) {\n  const int *i0 = *tab;\n  gi = tab;\n  const int *a = n > 1 ? *gi++ : i0;\n  out[0] = a[0];\n}\n"),
    ("the declaration is the initialiser of a for statement",
     "void k(const int **tab, int n, int *out) {\n  const int **i = tab;\n  const int *i0 = *tab;\n  for (const int *a = n > 1 ? *i++ : i0; a != 0; a = 0) out[0] = 1;\n}\n"),
    ("the false branch mentions the target", r48_fx("const int *a = n > 1 ? *i++ : a;")),
    ("the condition mentions a function", r48_fx("const int *a = hf != 0 ? *i++ : i0;")),
    ("the condition mentions a volatile variable", r48_fx("const int *a = vf ? *i++ : i0;")),
    ("a comment between the branches", r48_fx("const int *a = n > 1 ? /* take */ *i++ : i0;")),
    ("a comment in the declaration head", r48_fx("const /* t */ int *a = n > 1 ? *i++ : i0;")),
    ("the condition is an assignment", r48_fx("int m = n; const int *a = (m = n) ? *i++ : i0;")),
    ("the update is a decrement (`*i--`)", r48_fx("const int *a = n > 1 ? *i-- : i0;")),
    ("the cursor is a member, not a plain variable (`*c.p++`)",
     "struct S { const int **p; };\nvoid k(const int **tab, int n, int *out) {\n  struct S c;\n  const int *i0 = *tab;\n  c.p = tab;\n  const int *a = n > 1 ? *c.p++ : i0;\n  out[0] = a[0];\n}\n"),
]
for _i, (_n, _s) in enumerate(R48_NEG):
    case(f"R48 rejected {_i:02d} (neon): {_n}", R48_HEAD + _s, "reject:R48", isa="neon")

case("R48 not applied (neon): a conditional without `*p++` (declaration) and the assignment form `a = c ? *i++ : i0;` (left to R23, which rejects it as before)",
     R48_HEAD + "void k(const int **tab, int n, int *out) {\n  const int **i = tab;\n  const int *i0 = *tab;\n  const int *a = n > 1 ? i0 : tab[1];\n  out[0] = a[0];\n}\n",
     "ok", lambda t, rw: not ev(rw, "R48") and "const int *a = n > 1 ? i0 : tab[1];" in t, isa="neon")
case("R48 not applied (neon): the assignment form `a = c ? *i++ : i0;` is not an R48 shape; R23 rejects it with its own reason, not R48",
     R48_HEAD + "void k(const int **tab, int n, int *out) {\n  const int **i = tab;\n  const int *i0 = *tab;\n  const int *a;\n  a = n > 1 ? *i++ : i0;\n  out[0] = a[0];\n}\n",
     "reject:R23", isa="neon")
case("R48 not applied (neon): a declaration with an attribute is not recognised as a candidate (its last child is the attribute); R23 rejects it as in v1.15",
     R48_HEAD + r48_fx("const int *a __attribute__((unused)) = n > 1 ? *i++ : i0;"), "reject:R23", isa="neon")
case("R48 not applied (neon): a non-pointer target (`int v = c ? *p++ : 0;`) is not an R48 candidate; R23 rejects it with its own reason, as in v1.15",
     R48_HEAD + "void k(int *src, int n, int *out) {\n  int *p = src;\n  int v = n > 1 ? *p++ : 0;\n  out[0] = v;\n}\n", "reject:R23", isa="neon")
