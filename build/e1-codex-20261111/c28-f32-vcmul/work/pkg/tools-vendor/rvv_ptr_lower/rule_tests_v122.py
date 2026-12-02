# v1.22 fixtures: R54 (HVX vector load/store through uint32_t / int / float pointers), R55 (self-assignment through an identity macro),
# R56 (alias macros of the main file), R57 (R29 for a store `*E = rhs;`). Exec'd by rule_tests.py after rule_tests_v121.py; uses
# `case`, `ev`, `code_only`, `re`, `json`, `HERE`, `L`, `exec_equal`, `exec_equal_xc`, `HVX_HEAD`, `_xc_dir`.


def _code122(t):
    """Text without comments and without preprocessor lines."""
    return "\n".join(x for x in code_only(t).splitlines() if not x.lstrip().startswith("#"))


_OFF122 = {}
for _flag in ("enable_r55", "enable_r56", "enable_r57"):
    _cfg = json.loads((HERE / "config.json").read_text())
    _cfg[_flag] = False
    _OFF122[_flag] = _xc_dir / (_flag + "-off.json")
    _OFF122[_flag].write_text(json.dumps(_cfg))

# ---- R54: HVX element-typed vector loads/stores --------------------------------------------------------------------------
R54_POS = HVX_HEAD + """void f(const uint32_t* in, uint32_t* out, const float* fin, float* fout, const int32_t* iin, int* iout) {
  HVX_Vector a = *((const HVX_UVector*) in);
  *((HVX_UVector*) out) = Q6_Vw_vadd_VwVw(a, a);
  HVX_Vector b = *((const HVX_Vector*) fin);
  *((HVX_Vector*) fout) = b;
  HVX_Vector c = *((const HVX_UVector*) iin);
  *((HVX_UVector*) iout) = c;
  *((HVX_UVector*) (out + 32)) = *((const HVX_UVector*) (in + 32));
}
"""


def r54_check(t, rw, js):
    ops = {r["ptr_op"]: r for r in js["ptr_ops"] if r.get("kind") in ("load", "store")}
    sub = dict(ops)
    hdr = L.gen_header(sub, [], "hvx")
    proto = L.gen_prototypes(sub, [], "hvx")
    c = code_only(t)
    return (sorted(ops) == ["qcp_p_load_HVX_UVector_int32_t", "qcp_p_load_HVX_UVector_uint32_t", "qcp_p_load_HVX_Vector_float",
                            "qcp_p_store_HVX_UVector_int", "qcp_p_store_HVX_UVector_uint32_t", "qcp_p_store_HVX_Vector_float"] and
            "#define qcp_p_store_HVX_UVector_uint32_t(qcp_a0, qcp_a1) (*((HVX_UVector *)(qcp_a0)) = *(qcp_a1))" in hdr and
            "#define qcp_p_load_HVX_Vector_float(qcp_r, qcp_a0) (*(qcp_r) = *((HVX_Vector *)(qcp_a0)))" in hdr and
            "void qcp_p_store_HVX_UVector_uint32_t(unsigned int * qcp_a0, const HVX_Vector *qcp_a1);" in proto and
            "void qcp_p_store_HVX_Vector_float(float * qcp_a0, const HVX_Vector *qcp_a1);" in proto and
            "void qcp_p_store_HVX_UVector_int(int * qcp_a0, const HVX_Vector *qcp_a1);" in proto and
            "void qcp_p_load_HVX_UVector_uint32_t(HVX_Vector *qcp_r, const unsigned int * qcp_a0);" in proto and
            "void qcp_p_load_HVX_Vector_float(HVX_Vector *qcp_r, const float * qcp_a0);" in proto and
            "void qcp_p_load_HVX_UVector_int32_t(HVX_Vector *qcp_r, const int * qcp_a0);" in proto and
            "qcp_p_store_HVX_UVector_uint32_t(out, &" in c and "qcp_p_store_HVX_Vector_float(fout, &b);" in c and
            "qcp_p_store_HVX_UVector_int(iout, &c);" in c and
            re.search(r"qcp_p_load_HVX_UVector_uint32_t\(&(qcpv_t\d+), \(?in \+ 32\)?\);\s*qcp_p_store_HVX_UVector_uint32_t\(\(?out \+ 32\)?, &\1\);", c) and
            not re.search(r"\*\s*\(\s*\(?(?:const )?HVX_\w*Vector\s*\*\)", c))


case("R54 positive (hvx): vector loads and stores through uint32_t*, int32_t*/int*, float* pointers get element-typed library names "
     "(`qcp_p_{load,store}_<VT>_<spelled elem>`) and prototypes over unsigned int / int / float", R54_POS, "ok", r54_check, pre=False, isa="hvx")

R54_NEG = [
    ("load through an int16 pointer", "const int16_t* ip = (const int16_t*) in;\n  HVX_Vector c = *((const HVX_UVector*) ip);\n  *((HVX_UVector*) out) = c;", "VECEXPR"),
    ("store through an int16 pointer", "int16_t* ip = (int16_t*) out;\n  *((HVX_UVector*) ip) = b;", "VECEXPR"),
    ("load through a uint64 pointer", "const uint64_t* ip = (const uint64_t*) in;\n  HVX_Vector c = *((const HVX_UVector*) ip);\n  *((HVX_UVector*) out) = c;", "VECEXPR"),
    ("load through a double pointer", "const double* ip = (const double*) in;\n  HVX_Vector c = *((const HVX_UVector*) ip);\n  *((HVX_UVector*) out) = c;", "VECEXPR"),
    ("load through a pointer to pointer", "const uint32_t** ip = (const uint32_t**) &in;\n  HVX_Vector c = *((const HVX_UVector*) ip);\n  *((HVX_UVector*) out) = c;", "VECEXPR"),
    ("load through `unsigned int *` (the spelling has a space, so no library name; as for `unsigned char *`)", "const unsigned int* ip = in;\n  HVX_Vector c = *((const HVX_UVector*) ip);\n  *((HVX_UVector*) out) = c;", "VECEXPR"),
    ("store through a pointer to const uint32_t", "const uint32_t* cp = out;\n  *((HVX_UVector*) cp) = b;", "VECEXPR"),
    ("side effect in the address of a uint32_t store", "*((HVX_UVector*) out++) = b;", "VECEXPR"),
]
for _i, (_name, _stmt, _rule) in enumerate(R54_NEG):
    case(f"R54 rejected (hvx) {_i:02d}: {_name}",
         HVX_HEAD + "void f(const uint32_t* in, uint32_t* out) {\n  HVX_Vector a = *((const HVX_UVector*) in);\n  HVX_Vector b = Q6_Vw_vadd_VwVw(a, a);\n  " + _stmt + "\n}\n",
         "reject:" + _rule, pre=False, isa="hvx")

# ---- R56: alias macros --------------------------------------------------------------------------------------------------
R56_POS = r"""#include <stdio.h>
static int add3(int a, int b, int c) { return a + 10 * b + 100 * c; }
static int neg(int a) { return -a; }
#define ADD3(x, y, z) add3(x, y, z)
#define NEG(v) neg( v )
#define TWICE(x) NEG(NEG(x))
int main(void) {
  int a = 1;
  /* NEG(a) in a comment stays */
  printf("%d %d %d %s\n", ADD3(a, 2, 3), NEG(NEG(a + 4)), ADD3(NEG(1), ADD3(1, 2, 3), TWICE(7)), "NEG(a)");
  return 0;
}
"""


def r56_pos_check(t, rw, js):
    e = ev(rw, "R56")
    c = _code122(t)
    return (len(e) == 6 and sorted(x["rewritten"] for x in e) == ["add3"] * 3 + ["neg"] * 3 and
            "ADD3(" not in c and c.count("NEG(") == 1 and "TWICE(7)" in c and "/* NEG(a) in a comment stays */" in t and '"NEG(a)"' in t and
            "#define NEG(v) neg( v )" in t and "neg(neg(a + 4))" in c and "add3(neg(1), add3(1, 2, 3), TWICE(7))" in c and
            exec_equal(R56_POS, t))


case("R56 positive (x86): alias macros `A(x..) F(x..)` (one with odd spacing, one nested through another macro) are replaced by the function name at "
     "every code-level use; comments, strings and other macros' bodies stay; host gcc equal", R56_POS, "ok", r56_pos_check, pre=False)
case("R56 positive (neon profile): same fixture", R56_POS, "ok", r56_pos_check, pre=False, isa="neon")
case("R56 positive (rvv profile): same fixture", R56_POS, "ok", r56_pos_check, pre=False, isa="rvv")
case("R56 switched off (`enable_r56` false): the same fixture is unchanged", R56_POS, "ok",
     lambda t, rw: not ev(rw, "R56") and "NEG(NEG(a + 4))" in t, pre=False, extra=["--config", str(_OFF122["enable_r56"])])

R56_BASE = """#include <stdio.h>
static int add2(int a, int b) { return a + 10 * b; }
static int neg(int a) { return -a; }
int (*fp)(int) = neg;
"""
R56_NEG = [
    ("the target is itself a macro", "#define INNER(x) neg(x)\n#define OUTER(x) INNER(x)", "OUTER(3)"),
    ("parameters swapped", "#define SW(a, b) add2(b, a)", "SW(1, 2)"),
    ("a parameter used twice", "#define DUP(a) add2(a, a)", "DUP(4)"),
    ("a constant argument", "#define INC(a) add2(a, 1)", "INC(4)"),
    ("a cast in the body", "#define CST(a) neg((int) a)", "CST(4)"),
    ("the target is a function-pointer variable", "#define VIA(a) fp(a)", "VIA(4)"),
    ("two definitions with an #undef in between", "#define TWO(a) neg(a)\n#undef TWO\n#define TWO(a) neg(a)", "TWO(4)"),
    ("redefined in a conditional block", "#define COND(a) neg(a)\n#if 1\n#undef COND\n#define COND(a) add2(a, 0)\n#endif", "COND(4)"),
    ("variadic macro", "#define VAR(...) neg(__VA_ARGS__)", "VAR(4)"),
    ("the target is `sizeof`", "#define SZ(a) sizeof(a)", "(int) SZ(4)"),
    ("the macro name is also used as a plain identifier", "#define BARE(a) neg(a)\nint BARE = 2;", "BARE(4) + BARE"),
    ("the macro name occurs before its definition", "int PRE = 3;\n#define PRE(a) neg(a)", "PRE(4) + 1"),
    ("a function with the macro's name is defined before the macro", "static int PRF(int a) { return a + 100; }\n#define PRF(a) neg(a)", "PRF(4) + 1"),
    ("the target is a declared function that is also a (self-referential) macro", "static int negm(int a) { return -a; }\n#define negm(a) negm(a)\n#define VIAM(a) negm(a)", "VIAM(4)"),
    ("a use with the wrong number of arguments in a skipped `#if 0` region", "#define ARY(a) neg(a)\n#if 0\nint dead = ARY(1, 2);\n#endif", "ARY(4)"),
    ("the target is not declared as a function", "#define UND(a) undeclared_fn(a)", "0"),
]
for _i, (_name, _defs, _use) in enumerate(R56_NEG):
    _src = R56_BASE + _defs + "\nint main(void) {\n  printf(\"%d\\n\", " + _use + ");\n  return 0;\n}\n"
    if "undeclared_fn" in _defs:
        case(f"R56 no change {_i:02d}: {_name}", _src, "ok", lambda t, rw: not ev(rw, "R56"), pre=False, extra=[])
    else:
        case(f"R56 no change {_i:02d}: {_name}", _src, "ok", (lambda s: lambda t, rw: not ev(rw, "R56") and exec_equal(s, t))(_src), pre=False)

# ---- R55: self-assignment through an identity macro -----------------------------------------------------------------
R55_POS = r"""#include <stdio.h>
#define ID(x) x
#define PAR(x) ( x )
int g = 7;
int f(int p) {
  p = ID(p);
  return p + 1;
}
int main(void) {
  int v = 5; float w = 1.5f; int *q = &v;
  v = ID(v);
  w = PAR(w);
  if (v > 3) v = ID(v); else v = ID(v);
  while (v > 100) v = ID(v);
  for (int i = 0; i < 0; i++) v = ID(v);
  do v = ID(v); while (v < 0);
  q = ID(q);
  g = ID(g);
  printf("%d %g %d %d %d\n", v, w, *q, g, f(3));
  return 0;
}
"""


def r55_pos_check(t, rw, js):
    e = ev(rw, "R55")
    c = _code122(t)
    return (len(e) == 10 and "ID(" not in c and "PAR(" not in c and "if (v > 3) ;" in c and re.search(r"else\s*;", c) and
            re.search(r"while \(v > 100\) ;", c) and re.search(r"i\+\+\) ;", c) and re.search(r"do ;\s*while \(v < 0\);", c) and
            all(x["rewritten"].startswith("; /* R55 removed: ") for x in e) and exec_equal(R55_POS, t))


case("R55 positive (x86): `v = M(v);` with the identity macros `M(x) x` / `M(x) ( x )` is replaced by an empty statement (parameter, local int/float/pointer, "
     "global, unbraced `if`/`else`/`while`/`for`/`do` bodies); host gcc equal", R55_POS, "ok", r55_pos_check, pre=False)
case("R55 positive (neon profile): same fixture", R55_POS, "ok", r55_pos_check, pre=False, isa="neon")
case("R55 positive (rvv profile): same fixture", R55_POS, "ok", r55_pos_check, pre=False, isa="rvv")
case("R55 switched off (`enable_r55` false): the same fixture is unchanged", R55_POS, "ok",
     lambda t, rw: not ev(rw, "R55") and "v = ID(v);" in t, pre=False, extra=["--config", str(_OFF122["enable_r55"])])

R55_BASE = "#include <stdio.h>\n#define ID(x) x\nstruct S { int a; };\n"
R55_NEG = [
    ("a different variable on the right", "", "int v = 5, u = 6;\n  v = ID(u);", "v + u"),
    ("the operand is an expression", "", "int v = 5;\n  v = ID(v + 0);", "v"),
    ("a volatile variable", "", "volatile int v = 5;\n  v = ID(v);", "v"),
    ("an aggregate variable", "", "struct S v = {5};\n  v = ID(v);", "v.a"),
    ("the macro body is not the identity", "#define PLUS0(x) ((x) + 0)\n", "int v = 5;\n  v = PLUS0(v);", "v"),
    ("a plain self-assignment without a macro", "", "int v = 5;\n  v = v;", "v"),
    ("the statement comes from another macro", "#define SELF(a) a = ID(a)\n", "int v = 5;\n  SELF(v);", "v"),
    ("two definitions of the macro", "#define ID2(x) x\n#undef ID2\n#define ID2(x) (x)\n", "int v = 5;\n  v = ID2(v);", "v"),
    ("an extra pair of parentheses around the argument", "", "int v = 5;\n  v = ID((v));", "v"),
]
for _i, (_name, _defs, _stmt, _use) in enumerate(R55_NEG):
    _src = R55_BASE + _defs + "int main(void) {\n  " + _stmt + "\n  printf(\"%d\\n\", " + _use + ");\n  return 0;\n}\n"
    case(f"R55 no change {_i:02d}: {_name}", _src, "ok", (lambda s: lambda t, rw: not ev(rw, "R55") and exec_equal(s, t))(_src), pre=False)

# R55 / R56 under the HVX profile (calls through a macro alias were rejected as "not a trivial HVX forwarding macro")
R5556_HVX = HVX_HEAD + """#define LDU(p) ldu(p)
#define PRE(x) x
HVX_Vector ldu(const uint32_t* p);
void f(const uint32_t* in, uint32_t* out) {
  HVX_Vector a = LDU(in);
  a = PRE(a);
  *((HVX_UVector*) out) = a;
}
"""
case("R55 + R56 (hvx): the alias macro LDU and the identity assignment `a = PRE(a);` of a vector variable are removed before the HVX lowering",
     R5556_HVX, "ok",
     lambda t, rw: (len(ev(rw, "R56")) == 1 and len(ev(rw, "R55")) == 1 and "qcp_p_ldu(&a, in);" in t and "qcp_p_store_HVX_UVector_uint32_t(out, &a);" in t and
                    "LDU(in)" not in _code122(t)), pre=False, isa="hvx")
case("R56 off (hvx): the macro alias is rejected as before",
     R5556_HVX, "reject:MACRO", pre=False, isa="hvx", extra=["--config", str(_OFF122["enable_r56"])])

# ---- R57: R29 for a store through an effect-free dereference ---------------------------------------------------------------
R57_HEAD = "#include <stdio.h>\n#include <stdint.h>\n#include <emmintrin.h>\n"
R57_MAIN = """int main(void) {
  uint8_t in[16], out[4] = {0, 0, 0, 0};
  uint16_t o16 = 0xffff;
  for (int i = 0; i < 16; i++) in[i] = (uint8_t) (i * 17 + 3);
  k(in, out, &o16);
  printf("%d %d %d %d %d\\n", out[0], out[1], out[2], out[3], o16);
  return 0;
}
"""
R57_POS = R57_HEAD + """void k(const uint8_t* in, uint8_t* out, uint16_t* out16) {
  __m128i v = _mm_loadu_si128((const __m128i*) in);
  *((uint8_t*) out) = (uint8_t) _mm_cvtsi128_si32(_mm_srli_si128(v, 2));
  *out16 = _mm_cvtsi128_si32(_mm_srli_si128(v, 4));
  *(out + 2) = (uint8_t) _mm_cvtsi128_si32(_mm_add_epi32(_mm_srli_si128(v, 1), v));
  *(out + 3) = (uint8_t) _mm_cvtsi128_si32(v);
}
""" + R57_MAIN


def r57_check(t, rw, js):
    c = code_only(t)
    return (len(ev(rw, "R29")) >= 6 and
            re.search(r"qcpo__mm_srli_si128\(&(qcpv_h\d+), &v, 2\);\s*\*\(\(uint8_t\*\) out\) = \(uint8_t\) qcpo__mm_cvtsi128_si32\(&\1\);", c) and
            re.search(r"qcpo__mm_srli_si128\(&(qcpv_h\d+), &v, 4\);\s*\*out16 = qcpo__mm_cvtsi128_si32\(&\1\);", c) and
            re.search(r"\*\(out \+ 2\) = \(uint8_t\) qcpo__mm_cvtsi128_si32\(&qcpv_h\d+\);", c) and
            "*(out + 3) = (uint8_t) qcpo__mm_cvtsi128_si32(&v);" in c and
            exec_equal_xc(R57_POS, t, js))


case("R57 positive (x86 X-C): a store `*E = (T) f(g(v));` through an effect-free dereference (cast pointer, plain pointer, `out + 2`): the nested pure calls are "
     "lifted before the statement; host gcc (lowered program with the generated header) equal", R57_POS, "ok", r57_check, pre=False)
case("R57 switched off (`enable_r57` false): the same fixture is rejected by R29 as before", R57_POS, "reject:R29", pre=False,
     extra=["--config", str(_OFF122["enable_r57"])])

R57_NEG = [
    ("a call in the address", "*(out + _mm_cvtsi128_si32(v)) = (uint8_t) _mm_cvtsi128_si32(_mm_srli_si128(v, 2));"),
    ("an increment in the address (not the `*p++` form that R23 handles)", "*(out + (*out16)++) = (uint8_t) _mm_cvtsi128_si32(_mm_srli_si128(v, 2));"),
    ("an assignment in the address", "*(out = out + 1) = (uint8_t) _mm_cvtsi128_si32(_mm_srli_si128(v, 2));"),
    ("a volatile pointer variable", "uint8_t* volatile vo = out;\n  *vo = (uint8_t) _mm_cvtsi128_si32(_mm_srli_si128(v, 2));"),
    ("a subscript target (not a dereference)", "out[1] = (uint8_t) _mm_cvtsi128_si32(_mm_srli_si128(v, 2));"),
    ("a compound assignment", "*out += (uint8_t) _mm_cvtsi128_si32(_mm_srli_si128(v, 2));"),
    ("the lifted call is under ?:", "*out = (uint8_t) (*out16 ? _mm_cvtsi128_si32(_mm_srli_si128(v, 2)) : 0);"),
    ("a chained assignment", "*out = *(out + 1) = (uint8_t) _mm_cvtsi128_si32(_mm_srli_si128(v, 2));"),
    ("the nested call is not known to be pure", "*out = (uint8_t) _mm_cvtsi128_si32(side(v));"),
]
for _i, (_name, _stmt) in enumerate(R57_NEG):
    case(f"R57 rejected {_i:02d}: {_name}",
         R57_HEAD + "__m128i side(__m128i a);\nvoid k(const uint8_t* in, uint8_t* out, uint16_t* out16) {\n  __m128i v = _mm_loadu_si128((const __m128i*) in);\n  " + _stmt + "\n}\n",
         "reject:R29", pre=False)

R57_POSTINC = R57_HEAD + """void k(const uint8_t* in, uint8_t* out, uint16_t* out16) {
  __m128i v = _mm_loadu_si128((const __m128i*) in);
  *(out++) = (uint8_t) _mm_cvtsi128_si32(_mm_srli_si128(v, 2));
  *(out++) = (uint8_t) _mm_cvtsi128_si32(v);
}
""" + R57_MAIN
case("R57 positive after R23 (x86 X-C): `*(out++) = (T) f(g(v));` is first split by R23 (`*out = ...; out += 1;`), then handled as a plain dereference store; "
     "host gcc equal", R57_POSTINC, "ok",
     lambda t, rw, js: (len(ev(rw, "R23")) >= 2 and "out += 1;" in t and len(ev(rw, "R29")) >= 2 and exec_equal_xc(R57_POSTINC, t, js)), pre=False)

# ---- R58 (opt-in): do { S } while (C);  ->  while (1) { S if (!(C)) break; } --------------------------------------------
R58_FLAG = ["--do-while-normalise"]
R58_POS = r"""#include <stdio.h>
static int g(int x) { return x * 3 + 1; }
int main(void) {
  int n = 5, s = 0, k = 3, i = 0;
  do { s += g(n); n -= 1; } while (n != 0);
  do { s += n; k--; } while (k > 0);
  do { int t = s; s = t + 1; if (s > 1000) break; } while (g(s) < 5000);
  do {
    for (int j = 0; j < 3; j++) { if (j == 1) continue; s += j; }
    i++;
  } while (i < 2);
  n = 0;
  do { do { s++; } while (s % 7 != 0); n++; } while (n < 4);
  printf("%d %d %d %d\n", s, n, k, i);
  return 0;
}
"""


def r58_check(src):
    def chk(t, rw, js):
        e = ev(rw, "R58")
        c = _code122(t)
        return (len(e) >= 6 and not re.search(r"\bdo\b", c) and c.count("while (1)") == 6 and
                "if (!(n != 0)) break;" in c and "if (!(k > 0)) break;" in c and "if (!(i < 2)) break;" in c and
                "if (!(g(s) < 5000)) break;" in c and exec_equal(src, t))
    return chk


case("R58 positive (x86, opt-in): plain, R15/R16-normalised, break inside, condition with a call, continue bound to an inner for, nested do-while: "
     "each becomes `while (1) { S if (!(C)) break; }`; host gcc equal", R58_POS, "ok", r58_check(R58_POS), pre=False, extra=R58_FLAG)
case("R58 positive (neon profile)", R58_POS, "ok", r58_check(R58_POS), pre=False, isa="neon", extra=R58_FLAG)
case("R58 positive (rvv profile)", R58_POS, "ok", r58_check(R58_POS), pre=False, isa="rvv", extra=R58_FLAG)
case("R58 positive (hvx profile)", R58_POS, "ok", r58_check(R58_POS), pre=False, isa="hvx", extra=R58_FLAG)
case("R58 off by default (no flag): the same fixture keeps all its do-while loops and has no R58 event", R58_POS, "ok",
     lambda t, rw: not ev(rw, "R58") and len(re.findall(r"\bdo\b", _code122(t))) == 6, pre=False)

R58_BASE = "#include <stdio.h>\nint main(void) {\n  int n = 3, k = 0, i = 7;\n  "
R58_NEG = [
    ("a continue bound to the loop", "do { if (n == 2) { n--; continue; } n--; } while (n > 0);", "R58"),
    ("a continue inside a switch binds to the loop", "do { switch (n) { case 1: continue; default: break; } n--; } while (n > 0);", "R58"),
    ("the body is not a block", "do n--; while (n > 0);", "R58"),
    ("the condition assigns (outside the R15/R16 patterns; normalisation rejects it first)", "do { n--; } while ((k = n) > 0);", "NORMCOND"),
    ("the condition mentions a name the body declares at its top level", "do { int i = 0; i++; n--; } while (i < 10 && n > 0);", "R58"),
    ("a line comment inside the condition", "do { n--; } while (n > 0 // keep going\n  );", "R58"),
    ("a comment between `do` and the body", "do /* c */ { n--; } while (n > 0);", "R58"),
    ("the loop comes from a macro", "\n#define LOOP do { n--; } while (n > 0)\n  LOOP;", "MACRO"),
]
for _i, (_name, _stmt, _rule) in enumerate(R58_NEG):
    case(f"R58 rejected {_i:02d}: {_name}", R58_BASE + _stmt + "\n  printf(\"%d %d\\n\", n, k);\n  return 0;\n}\n", "reject:" + _rule, pre=False, extra=R58_FLAG)

# ---- R58 (v1.23.10): macros inside the body, and macro-made `do { } while (0)` wrappers ----------------------------------
# w36 T18: XNN_UNREACHABLE expands to `do { __builtin_unreachable(); } while (0)`; the tool used to reject the whole file
# (MACRO) at that macro-made DoStmt although the loop that needs the rewrite is plain text.
R58_MAC = r"""#include <stdio.h>
#include <assert.h>
#define UNREACHABLE do { __builtin_unreachable(); } while (0)
#define UNPRED(c) (c)
#define FT __attribute__((fallthrough))
int main(void) {
  int n = 5, s = 0;
  assert(n > 0);
  do {
    switch (n % 3) {
      case 0: s += 1; FT;
      case 1: s += 2; break;
      case 2: s += 3; break;
      default: UNREACHABLE;
    }
    if (UNPRED(s > 1000)) s = 0;
    n--;
  } while (n != 0);
  printf("%d %d\n", s, n);
  return 0;
}
"""


def r58_mac_check(src):
    def chk(t, rw):
        c = code_only(t)
        return (len(ev(rw, "R58")) == 3 and "while (1) {" in c and "if (!(n != 0)) break;" in c and "default: UNREACHABLE;" in c and
                "#define UNREACHABLE do { __builtin_unreachable(); } while (0)" in t and c.count("while (0)") == 1 and
                len(re.findall(r"\bdo\b", c)) == 1 and exec_equal(src, t))
    return chk


for _isa in ("hvx", "x86", "neon", "rvv"):
    case(f"R58 positive ({_isa}): macros inside the body (a macro-made do-while(0) wrapper, function-like and attribute macros, assert); "
         "only the plain-text loop is rewritten, the macro wrapper is left untouched", R58_MAC, "ok", r58_mac_check(R58_MAC), pre=False, isa=_isa, extra=R58_FLAG)
case("R58 off by default with the same macro source (hvx): no R58 event, both loops unchanged", R58_MAC, "ok",
     lambda t, rw: not ev(rw, "R58") and len(re.findall(r"\bdo\b", code_only(t))) == 2, pre=False, isa="hvx")

R58_WRAP = r"""#include <stdio.h>
#define ONCE_BRK do { n = n * 2 + 1; } while (0)
int main(void) {
  int n = 1, k = 0;
  ONCE_BRK;
  do { n += 2; k++; } while (k < 2);
  ONCE_BRK;
  printf("%d %d\n", n, k);
  return 0;
}
"""
_wrap_ok = lambda t, rw: (len(ev(rw, "R58")) == 3 and "  ONCE_BRK;" in t and code_only(t).count("while (0)") == 1 and
                          "if (!(k < 2)) break;" in code_only(t) and exec_equal(R58_WRAP, t))
case("R58: an object-like macro-made `do { } while (0)` (R39 expands function-like wrappers only) never iterates and is left "
     "untouched, the plain-text loop next to it is rewritten", R58_WRAP, "ok", _wrap_ok, pre=False, extra=R58_FLAG)
case("R58: the same, hvx profile", R58_WRAP, "ok", _wrap_ok, pre=False, isa="hvx", extra=R58_FLAG)

R58_MNEG = [
    ("macro-made do-while whose condition is a macro argument that is not 0 (hvx)", "\n#define LOOP(c) do { n--; } while (c)\n  LOOP(n > 0);", "hvx"),
    ("macro-made do-while with the constant condition 1 (hvx)", "\n#define SPIN do { if (n-- < 0) break; } while (1)\n  SPIN;", "hvx"),
    ("macro-made do-while whose condition is a macro-body expression, not a literal (x86)", "\n#define LOOP do { n--; } while (n > 0)\n  LOOP;", "x86"),
    ("macro-made do-while with the condition `(1 - 1)`: not the literal 0 (hvx)", "\n#define ZED do { n--; } while (1 - 1)\n  ZED;", "hvx"),
]
for _i, (_name, _stmt, _isa) in enumerate(R58_MNEG):
    case(f"R58 rejected (macro) {_i:02d}: {_name}", R58_BASE + _stmt + "\n  printf(\"%d %d\\n\", n, k);\n  return 0;\n}\n", "reject:MACRO", pre=False, isa=_isa, extra=R58_FLAG)

# ---- R59 (v1.23, opt-in): alpha-renaming of shadowing locals --------------------------------------------------------------
R59_FLAG = ["--alpha-rename-shadowed"]
R59_POS = r"""#include <stdio.h>
int g = 100;
int i__s2 = 5;
static int f(int n, int x) {
  int i = 1, s = 0;
  s += i + i__s2;
  {
    s += i;
    int i = 10;
    s += i * x;
    for (int i = 0; i < n; i++) {
      s += i;
      int x = 3;
      s += x;
      { int i = 7; s += i; }
    }
    s += i;
  }
  { int i = 20; s += i; }
  { int i = 30; s += i; }
  int g = 1;
  s += g;
  s += i + x;
  return s;
}
int main(void) { printf("%d %d\n", f(4, 5), g); return 0; }
"""


case("R59 positive (x86, opt-in): a block-scope local that shadows a local or parameter (nested block, for-init, three levels, sibling blocks, "
     "shadowing `x`) is renamed with all its uses to <name>__s<depth> (made unique: `i__s2` is taken); uses of the outer variable before the inner "
     "declaration and the local `g` over the global `g` are untouched; host gcc equal", R59_POS, "ok",
     lambda t, rw, js: (len(ev(rw, "R59")) > 0 and "int i__s2_ = 10;" in t and "for (int i__s3 = 0; i__s3 < n; i__s3++)" in t and
                        "int x__s4 = 3;" in t and "{ int i__s5 = 7; s += i__s5; }" in t and "{ int i__s2__ = 20; s += i__s2__; }" in t and "{ int i__s2___ = 30; s += i__s2___; }" in t and
                        "int i__s2 = 5;" in t and "int g = 1;" in t and "s += i + x;" in t and "s += i;\n    int i__s2_ = 10;" in t and
                        exec_equal(R59_POS, t)), pre=False, extra=R59_FLAG)
case("R59 positive (neon profile)", R59_POS, "ok", lambda t, rw, js: len(ev(rw, "R59")) > 0 and "int i__s2_ = 10;" in t and exec_equal(R59_POS, t),
     pre=False, isa="neon", extra=R59_FLAG)
case("R59 positive (rvv profile)", R59_POS, "ok", lambda t, rw, js: len(ev(rw, "R59")) > 0 and "int i__s2_ = 10;" in t and exec_equal(R59_POS, t),
     pre=False, isa="rvv", extra=R59_FLAG)
case("R59 positive (hvx profile)", R59_POS, "ok", lambda t, rw, js: len(ev(rw, "R59")) > 0 and "int i__s2_ = 10;" in t and exec_equal(R59_POS, t),
     pre=False, isa="hvx", extra=R59_FLAG)
case("R59 positive (preprocessed unit)", R59_POS.replace("#include <stdio.h>\n", "int printf(const char *, ...);\n"), "ok",
     lambda t, rw, js: len(ev(rw, "R59")) > 0 and "int i__s2_ = 10;" in t, pre=True, extra=R59_FLAG)
case("R59 off by default (no flag): the same fixture keeps its shadowing declarations and has no R59 event", R59_POS, "ok",
     lambda t, rw: not ev(rw, "R59") and "int i = 10;" in t, pre=False)
R59_NOSHADOW = r"""#include <stdio.h>
int g = 100;
static int f(int n) {
  int s = g;
  { int a = 1; s += a; }
  { int a = 2; s += a; }
  for (int j = 0; j < n; j++) { int b = j; s += b; }
  for (int j = 0; j < n; j++) { int b = j * 2; s += b; }
  { int g = 5; s += g; }
  return s;
}
int main(void) { printf("%d\n", f(3)); return 0; }
"""
case("R59 no change: same names only in sibling scopes, and a local over a global, do not shadow a local: nothing is renamed", R59_NOSHADOW, "ok",
     lambda t, rw, js: not ev(rw, "R59") and "__s" not in t and exec_equal(R59_NOSHADOW, t), pre=False, extra=R59_FLAG)

R59_HEAD = "#include <stdio.h>\nstruct S { int i; };\nint main(void) {\n  struct S st = {4};\n  int i = 1, s = 0;\n  "
R59_NEG = [
    ("a use through a macro argument", "#define USE(x) ((x) + 1)\n", "{ int i = 10; s += USE(i); }", "R59"),
    ("a use inside a macro body", "#define BUMP s += i\n", "{ int i = 10; BUMP; }", "R59"),
    ("the shadowing declaration comes from a macro", "#define DECL int i = 5;\n", "{ DECL s += i; }", "R59"),
    ("a static local that shadows", "", "{ static int i = 3; s += i; }", "R59"),
    ("a static local that is shadowed", "", "{ static int k = 3; { int k = 4; s += k; } s += k; }", "R59"),
    ("the address of the renamed variable is taken", "", "{ int i = 10; int *p = &i; s += *p; }", "R59"),
    ("an array-typed shadowing variable", "", "{ int i[2] = {3, 4}; s += i[1]; }", "R59"),
    ("a member name equal to the renamed variable inside its scope", "", "{ int i = 10; s += st.i + i; }", "R59"),
    ("a `typeof` operand mentions the renamed variable", "", "{ int i = 10; __typeof__(i) q = 2; s += i + q; }", "R59"),
    ("the function has a label", "", "{ int i = 10; s += i; goto out; } out: s += 1;", "R59"),
]
for _i, (_name, _defs, _stmt, _rule) in enumerate(R59_NEG):
    case(f"R59 rejected {_i:02d}: {_name}", "#include <stdio.h>\nstruct S { int i; };\n" + _defs + "int main(void) {\n  struct S st = {4};\n  int i = 1, s = 0;\n  " +
         _stmt + "\n  printf(\"%d %d\\n\", s, st.i);\n  return 0;\n}\n", "reject:" + _rule, pre=False, extra=R59_FLAG)

# a body-local name that the condition does NOT mention is fine (the moved condition stays in the right scope)
R58_SCOPE = r"""#include <stdio.h>
int main(void) {
  int n = 3, i = 7, s = 0;
  do { int t = n * 2; s += t; n--; } while (n > 0 && i == 7);
  printf("%d %d\n", s, n);
  return 0;
}
"""
case("R58 positive: a body-local `t` that the condition does not mention", R58_SCOPE, "ok",
     lambda t, rw, js: len(ev(rw, "R58")) == 3 and "if (!(n > 0 && i == 7)) break;" in t and exec_equal(R58_SCOPE, t), pre=False, extra=R58_FLAG)

# ---- v1.23.1 T7: R59 with anonymous record types (the signature must not depend on the parsed file's path or on columns) -----------
R59_ANON_SRC = r"""#include <stdio.h>
struct params { struct { int min; int max; } scalar; union { int u; float f; } pun; };
static int f(const struct params* p, unsigned n) {
  int x = p->scalar.min;
  for (unsigned k = 0; k < n; k += 1) {
    int x = p->scalar.max + (int) k; struct { int a; int b; } w = {x, 2}; n += (unsigned) w.b - 2; x += w.a;
    { int x = 7; struct { char c; } z = {1}; x += z.c; n += (unsigned) x - 8; }
  }
  return x + p->pun.u;
}
int main(void) { struct params p = {{3, 5}, {9}}; printf("%d\n", f(&p, 3)); return 0; }
"""
case("R59 positive (x86): anonymous struct/union types in the program (member types, locals declared after a renamed name on the same line): "
     "the binding signature is independent of the parsed path and of columns; host gcc equal", R59_ANON_SRC, "ok",
     lambda t, rw, js: len(ev(rw, "R59")) > 0 and "int x__s3 = " in t and "int x__s4 = 7;" in t and "struct { int a; int b; } w" in t and exec_equal(R59_ANON_SRC, t),
     pre=False, extra=R59_FLAG)
case("R59 positive (preprocessed unit): the same, as in w35's `t7.c`", """typedef unsigned long long size_t;
struct params { struct { int min; int max; } scalar; };
int f(const struct params* p, size_t n)
{
  int x = p->scalar.min;
  for (size_t k = 0; k < n; k += 1) {
    int x = p->scalar.max + (int) k;
    n += (size_t) x;
  }
  return x;
}
""", "ok", lambda t, rw, js: len(ev(rw, "R59")) > 0 and "int x__s3 = " in t and "n += (size_t) x__s3;" in t, pre=True, extra=R59_FLAG)

# ---- v1.23.1 T8: R60 (opt-in): the expression statement after a case/default label gets braces ---------------------------------
R60_FLAG = ["--brace-case-body"]
R60_POS = r"""#include <stdio.h>
#include <string.h>
static int g(const signed char* input, unsigned long n, signed char* out) {
  signed char padded[8];
  signed char* d = &padded[0];
  memset(padded, 0, sizeof padded);
  switch (n) {
    case 3:
      *d++ = *input++;
      __attribute__((fallthrough));
    case 2:
      *d++ = *input++;
      __attribute__((fallthrough));
    case 1:
      *d++ = *input++;
      break;
    case 5: case 6:
      *d++ = (signed char) (n * 2);
      { *d++ = 9; }
      break;
    case 7:
      break;
    default:
      *d++ = 77;
  }
  for (int i = 0; i < 8; i++) out[i] = padded[i];
  return (int) (d - padded);
}
int main(void) {
  signed char in[4] = {1, 2, 3, 4}, out[8];
  for (unsigned long n = 0; n < 9; n++) {
    int k = g(in, n, out);
    printf("%lu %d:", n, k);
    for (int i = 0; i < 8; i++) printf(" %d", out[i]);
    printf("\n");
  }
  return 0;
}
"""


def r60_check(t, rw, js):
    c = _code122(t)
    return (len(ev(rw, "R60")) >= 8 and "case 3:\n      { *d = *input; d += 1; input += 1; }" in c and "case 1:\n      { *d = *input; d += 1; input += 1; }" in c and
            re.search(r"case 5: case 6:\s*\{ \*d = \(signed char\) \(n \* 2\); d \+= 1; \}", c) and "{ *d = 9; d += 1; }" in c and
            re.search(r"default:\s*\{ \*d = 77; d \+= 1; \}", c) and "case 7:\n      break;" in c and "__attribute__((fallthrough));" in c and
            exec_equal(R60_POS, t))


case("R60 positive (x86, opt-in): the expression statement after `case N:`/`default:` (also after stacked labels) is wrapped in braces, so R23 can split `*d++ = *input++;`; "
     "fall-through, `break`, an already braced body stay; host gcc equal", R60_POS, "ok", r60_check, pre=False, extra=R60_FLAG)
case("R60 positive (neon profile)", R60_POS, "ok", r60_check, pre=False, isa="neon", extra=R60_FLAG)
case("R60 positive (rvv profile)", R60_POS, "ok", r60_check, pre=False, isa="rvv", extra=R60_FLAG)
case("R60 positive (hvx profile)", R60_POS, "ok", r60_check, pre=False, isa="hvx", extra=R60_FLAG)
case("R60 positive (preprocessed unit): w35's `t8.c`", """typedef unsigned long long size_t;
typedef signed char int8_t;
int8_t g(const int8_t* input, size_t n)
{
  int8_t padded[4];
  int8_t* d = &padded[0];
  switch (n) {
    case 3:
      *d++ = *input++;
      __attribute__((fallthrough));
    case 2:
      *d++ = *input++;
      __attribute__((fallthrough));
    case 1:
      *d++ = *input++;
      __attribute__((fallthrough));
    default:
      break;
  }
  return padded[0];
}
""", "ok", lambda t, rw, js: len(ev(rw, "R60")) == 6 and len(ev(rw, "R23")) > 0 and "*d++" not in t and "fallthrough" in t, pre=True, extra=R60_FLAG)
case("R60 off by default: R23 still rejects the unbraced body after the label, as before", R60_POS, "reject:R23", pre=False)
case("R60 control: with the flag but on a switch whose bodies are already braced or are not expression statements nothing changes",
     "#include <stdio.h>\nint main(void) {\n  int n = 2, s = 0;\n  switch (n) {\n    case 1: { s += 1; break; }\n    case 2: if (n) s += 2; break;\n    case 3: for (;;) { break; }\n    default: return 1;\n  }\n  printf(\"%d\\n\", s);\n  return 0;\n}\n",
     "ok", lambda t, rw, js: not ev(rw, "R60") and exec_equal("#include <stdio.h>\nint main(void) {\n  int n = 2, s = 0;\n  switch (n) {\n    case 1: { s += 1; break; }\n    case 2: if (n) s += 2; break;\n    case 3: for (;;) { break; }\n    default: return 1;\n  }\n  printf(\"%d\\n\", s);\n  return 0;\n}\n", t),
     pre=False, extra=R60_FLAG)
R60_NEG_HEAD = "#include <stdio.h>\nint main(void) {\n  int n = 1, s = 0, a[2] = {0, 0};\n  int *d = a;\n"
R60_NEG = [
    ("the substatement comes from a macro", "#define COPY *d++ = 5\n", "switch (n) { case 1: COPY; break; }", "MACRO"),
    ("a declaration directly after the label", "", "switch (n) { case 1: int y = 2; s += y; break; }", "R60"),
]
for _i, (_name, _defs, _stmt, _rule) in enumerate(R60_NEG):
    case(f"R60 rejected {_i:02d}: {_name}", "#include <stdio.h>\n" + _defs + "int main(void) {\n  int n = 1, s = 0, a[2] = {0, 0};\n  int *d = a;\n  " + _stmt +
         "\n  printf(\"%d %d\\n\", s, a[0]);\n  return 0;\n}\n", "reject:" + _rule, pre=False, extra=R60_FLAG)

# ---- v1.23.2 T10: R61 (opt-in): `v = v;` of an unqualified local vector variable is deleted --------------------------------------
R61_FLAG = ["--drop-vector-self-assign"]
R61_HEAD = "#include <stdio.h>\n#include <emmintrin.h>\n"
R61_POS = R61_HEAD + r"""static int k(__m128i v0, int n) {
  __m128i v = v0;
  __m128i w = _mm_set1_epi32(5);
  v = v;
  w = (w);
  if (n > 1) v = v; else w = w;
  while (n > 100) v = v;
  for (int i = 0; i < 2; i++) w = w;
  do v = v; while (n < 0);
  v = _mm_add_epi32(v, w);
  v = v;
  int r[4];
  _mm_storeu_si128((__m128i*) r, _mm_add_epi32(v, w));
  return r[0] + r[3];
}
int main(void) { __m128i a = _mm_set1_epi32(3); int x = k(a, 2); printf("%d\n", x); return 0; }
"""


def r61_pos(t, rw, js):
    c = _code122(t)
    return (len(ev(rw, "R61")) == 8 and "v = v" not in c and "w = w" not in c and "w = (w)" not in c and re.search(r"if \(n > 1\) ;\s+else ;", c) and
            exec_equal_xc(R61_POS, t, js))


case("R61 positive (x86 X-C, opt-in): `v = v;` / `w = (w);` of unqualified local vector variables (block statements, unbraced if/else/while/for/do bodies) is deleted; "
     "host gcc (lowered program with the generated header) equal", R61_POS, "ok", r61_pos, pre=False, extra=R61_FLAG)
_R61_NOXC = _xc_dir / "x86-noxc-r61.json"
_c = json.loads((HERE / "config.json").read_text())
_c["isa"]["x86"]["enable_xc"] = False
_R61_NOXC.write_text(json.dumps(_c))
case("R61 positive (preprocessed unit, X-C off): the shape that remains after an identity macro, `vacc = vacc;`", """/* END-TYPES */
static void f(__m128 a, __m128 b) {
  __m128 vacc = op(a, b);
  vacc = vacc;
  vacc = op(vacc, b);
  vacc = vacc;
}
""", "ok", lambda t, rw, js: len(ev(rw, "R61")) == 2 and "vacc = vacc" not in code_only(t), pre=True, extra=R61_FLAG + ["--config", str(_R61_NOXC)])
case("R61 off by default (no flag): the same self-assignment is rejected by R32 as before", R61_POS, "reject:R32", pre=False)

R61_NEG = [
    ("a volatile vector variable", "", "volatile __m128i v = _mm_set1_epi32(1);\n  v = v;", "R31"),
    ("the statement comes from a macro", "#define SELF(a) a = a\n", "__m128i v = _mm_set1_epi32(1);\n  SELF(v);", "SHAPE"),
]
for _i, (_name, _defs, _stmt, _rule) in enumerate(R61_NEG):
    case(f"R61 not applied {_i:02d}: {_name} (the statement stays; a later rule rejects it)", R61_HEAD + _defs + "int main(void) {\n  " + _stmt +
         "\n  printf(\"%d\\n\", _mm_cvtsi128_si32(v));\n  return 0;\n}\n", "reject:" + _rule, pre=False, extra=R61_FLAG)
R61_CTRL = R61_HEAD + r"""int main(void) {
  __m128i v = _mm_set1_epi32(1), w = _mm_set1_epi32(2);
  int n = 4;
  n = n;
  v = w;
  int r[4];
  _mm_storeu_si128((__m128i*) r, _mm_add_epi32(v, w));
  printf("%d %d\n", n, r[0]);
  return 0;
}
"""
case("R61 control: a scalar `n = n;` and a copy `v = w;` between two different vectors are not touched (the copy is R32's)", R61_CTRL, "ok",
     lambda t, rw, js: not ev(rw, "R61") and "n = n;" in t and len(ev(rw, "R32")) >= 1 and exec_equal_xc(R61_CTRL, t, js), pre=False, extra=R61_FLAG)

case("R61 not applied (preprocessed unit, X-C off): a volatile vector variable keeps its self-assignment (the read is observable)", """/* END-TYPES */
static void f(void) {
  volatile __m128 v;
  v = v;
}
""", "ok", lambda t, rw, js: not ev(rw, "R61") and "v = v;" in code_only(t), pre=True, extra=R61_FLAG + ["--config", str(_R61_NOXC)])
case("R61 not applied (neon profile): a vector tuple (struct) keeps its self-assignment", """#include <arm_neon.h>
void f(const float* p, float* o) {
  float32x4x2_t t = vld2q_f32(p);
  t = t;
  vst2q_f32(o, t);
}
""", "ok", lambda t, rw, js: not ev(rw, "R61") and "t = t;" in t, pre=False, isa="neon", extra=R61_FLAG)

# ---- v1.23.3 T11: R62 / R63 / R64 (opt-in): GNU attributes that QCP cannot parse ----------------------------------------------------
R62_FLAG, R63_FLAG, R64_FLAG = ["--drop-always-inline"], ["--drop-fallthrough-attr"], ["--local-aligned-sidefile"]
R62_POS = r"""#include <stdio.h>
static inline __attribute__((__always_inline__)) int add(int a, int b) { return a + b; }
inline __attribute__((always_inline)) static int sub(int a, int b) { return a - b; }
__attribute__ ( ( __always_inline__ ) ) static inline int mul(int a, int b) { return a * b; }
static __attribute__((__unused__)) int keep(int a) { return a + 1; }
static inline __attribute__((__unused__)) __attribute__((__always_inline__)) int both(int a) { return a + 2; }
int main(void) { printf("%d %d %d %d %d\n", add(1, 2), sub(5, 3), mul(3, 4), keep(7), both(1)); return 0; }
"""


def r62_pos(t, rw, js):
    c = code_only(t)
    return (len(ev(rw, "R62")) == 4 and "always_inline" not in c and "static inline int add(" in c and "inline static int sub(" in c and
            "static inline int mul(" in c and "static __attribute__((__unused__)) int keep(" in c and
            "__attribute__((__unused__)) int both(" in c and exec_equal(R62_POS, t))


case("R62 positive (x86, opt-in): `__attribute__((__always_inline__))`/`always_inline` (any spacing, any position, also after another attribute) on function definitions is deleted; "
     "other attributes stay; host gcc equal", R62_POS, "ok", r62_pos, pre=False, extra=R62_FLAG)
case("R62 positive (neon profile)", R62_POS, "ok", r62_pos, pre=False, isa="neon", extra=R62_FLAG)
case("R62 positive (hvx profile)", R62_POS, "ok", r62_pos, pre=False, isa="hvx", extra=R62_FLAG)
case("R62 off by default (no flag): the attributes stay", R62_POS, "ok", lambda t, rw: not ev(rw, "R62") and t.count("always_inline") >= 3 and "__always_inline__" in t, pre=False)
R62_NEG = [
    ("the attribute shares its list with another", "static inline __attribute__((__always_inline__, __unused__)) int f(int a) { return a; }\nint main(void) { return f(0); }\n"),
    ("the attribute comes from a macro", "#define XI __attribute__((__always_inline__))\nstatic inline XI int f(int a) { return a; }\nint main(void) { return f(0); }\n"),
]
for _i, (_name, _src) in enumerate(R62_NEG):
    case(f"R62 rejected {_i:02d}: {_name}", "#include <stdio.h>\n" + _src, "reject:R62", pre=False, extra=R62_FLAG)
case("R62 no change: a definition that only inherits the attribute from an earlier prototype keeps its text (the prototype is not a definition)",
     "#include <stdio.h>\nstatic inline __attribute__((always_inline)) int g(int);\nstatic inline int g(int x) { return x + 1; }\nint main(void) { printf(\"%d\\n\", g(1)); return 0; }\n",
     "ok", lambda t, rw: not ev(rw, "R62") and "always_inline" in t, pre=False, extra=R62_FLAG)

R63_POS = r"""#include <stdio.h>
static int f(int n) {
  int s = 0;
  switch (n) {
    case 3:
      s += 3;
      __attribute__((fallthrough));
    case 2:
      s += 2;
      __attribute__ ((__fallthrough__)) ;
    case 1:
      s += 1;
      [[fallthrough]];
    default:
      s += 10;
  }
  return s;
}
int main(void) { for (int n = 0; n < 5; n++) printf("%d ", f(n)); printf("\n"); return 0; }
"""


def r63_pos(t, rw, js):
    c = _code122(t)
    return len(ev(rw, "R63")) == 3 and "fallthrough" not in c and len(re.findall(r"^\s*;\s*$", c, re.M)) == 3 and exec_equal(R63_POS, t)


case("R63 positive (x86, opt-in): the statements `__attribute__((fallthrough));`, `__attribute__ ((__fallthrough__)) ;`, `[[fallthrough]];` become `;`; the fall-through itself is "
     "unchanged; host gcc equal", R63_POS, "ok", r63_pos, pre=False, extra=R63_FLAG)
case("R63 positive (rvv profile)", R63_POS, "ok", r63_pos, pre=False, isa="rvv", extra=R63_FLAG)
case("R63 off by default (no flag): the attribute statements stay", R63_POS, "ok", lambda t, rw: not ev(rw, "R63") and t.count("fallthrough") == 3, pre=False)
case("R63 rejected 00: the fallthrough statement comes from a macro",
     "#include <stdio.h>\n#define FT __attribute__((fallthrough))\nint main(void) {\n  int s = 0, n = 1;\n  switch (n) {\n    case 1: s += 1; FT;\n    default: s += 2;\n  }\n  printf(\"%d\\n\", s);\n  return 0;\n}\n",
     "reject:R63", pre=False, extra=R63_FLAG)

R64_POS = r"""#include <stdio.h>
__attribute__((aligned(32))) static int gl[4] = {1, 2, 3, 4};
static int f(int n) {
  __attribute__((__aligned__(16))) signed char padded[16];
  signed char buf[4] __attribute__((aligned(8)));
  for (int i = 0; i < 16; i++) padded[i] = (signed char) (i + n);
  for (int i = 0; i < 4; i++) buf[i] = (signed char) (2 * i);
  return padded[3] + buf[2] + gl[1];
}
static int g(int n) {
  __attribute__((aligned(64))) int words[8];
  for (int i = 0; i < 8; i++) words[i] = i * n;
  return words[5];
}
int main(void) { printf("%d %d\n", f(1), g(2)); return 0; }
"""


def r64_pos(t, rw, js, out):
    c = code_only(t)
    side = json.loads((out / "t.alignments.json").read_text())
    recs = [(x["function"], x["variable"], x["alignment"]) for x in side["alignments"]]
    return (len(ev(rw, "R64")) == 3 and recs == [("f", "padded", 16), ("f", "buf", 8), ("g", "words", 64)] and
            "aligned(32)" in c and c.count("aligned") == 1 and t.count("R64: aligned(") == 3 and side["input"] == "t.c" and exec_equal(R64_POS, t))


case("R64 positive (x86, opt-in): `aligned(N)` on local arrays (before the type, after the declarator, in two functions) is deleted and recorded, in order, in `t.alignments.json` "
     "(function, variable, type, N, line); an alignment attribute on a global is not touched; host gcc equal", R64_POS, "ok", r64_pos, pre=False, extra=R64_FLAG)
case("R64 off by default (no flag): the attributes stay and no side file is written", R64_POS, "ok",
     lambda t, rw, js, out: not ev(rw, "R64") and t.count("aligned") == 4 and not (out / "t.alignments.json").exists(), pre=False)
case("R64 positive (no local aligned array): the side file is written with an empty list", "#include <stdio.h>\nint main(void) { printf(\"1\\n\"); return 0; }\n", "ok",
     lambda t, rw, js, out: json.loads((out / "t.alignments.json").read_text())["alignments"] == [], pre=False, extra=R64_FLAG)
R64_NEG = [
    ("a non-array local", "int x __attribute__((aligned(16))) = 3;\n  printf(\"%d\\n\", x);"),
    ("a static local array", "static int a[4] __attribute__((aligned(16))) = {1, 2, 3, 4};\n  printf(\"%d\\n\", a[1]);"),
    ("`_Alignas`", "_Alignas(16) char a[16] = {1};\n  printf(\"%d\\n\", a[0]);"),
    ("the attribute shares its list with another", "int a[4] __attribute__((aligned(16), __unused__)) = {1, 2, 3, 4};\n  printf(\"%d\\n\", a[1]);"),
    ("the attribute comes from a macro", "int a[4] AL = {1, 2, 3, 4};\n  printf(\"%d\\n\", a[1]);"),
]
for _i, (_name, _stmt) in enumerate(R64_NEG):
    case(f"R64 rejected {_i:02d}: {_name}", "#include <stdio.h>\n#define AL __attribute__((aligned(16)))\nint main(void) {\n  " + _stmt + "\n  return 0;\n}\n", "reject:R64",
         pre=False, extra=R64_FLAG)

# the three rules together on the preprocessed shape of w35's `xnn_load_tail_safe_*` (inline wrappers, fall-through switch, aligned local buffer)
R6264_PRE = """/* END-TYPES */
static inline __attribute__((__always_inline__)) int xnn_pick(int n) {
  __attribute__((__aligned__(16))) signed char padded[16];
  signed char* d = &padded[0];
  switch (n) {
    case 2:
      *d = 2;
      __attribute__((fallthrough));
    case 1:
      *d = 1;
      __attribute__((fallthrough));
    default:
      break;
  }
  return padded[0];
}
"""
case("R62 + R63 + R64 together (preprocessed unit, X-C off): wrapper attribute, fallthrough statements and the aligned local buffer are removed; the alignment is recorded",
     R6264_PRE, "ok",
     lambda t, rw, js, out: (len(ev(rw, "R62")) == 1 and len(ev(rw, "R63")) == 2 and len(ev(rw, "R64")) == 1 and "__attribute__" not in t and
                             json.loads((out / "t.alignments.json").read_text())["alignments"][0]["variable"] == "padded"),
     pre=True, extra=R62_FLAG + R63_FLAG + R64_FLAG + ["--config", str(_R61_NOXC)])

# ---- v1.23.4 (w37 T1): R65 (opt-in): `(intptr_t) p + e` with e unsigned and as wide as intptr_t -> `(uintptr_t) p + e` -------------------------
R65_FLAG = ["--unsigned-intptr-arith"]
R65_POS = r"""#include <stdio.h>
#include <stdint.h>
#include <stddef.h>
static const signed char* adv(const signed char* w, size_t nc, size_t kc) {
  w = (const signed char*)((intptr_t) w + nc * kc);
  return w;
}
int main(void) {
  signed char buf[64];
  for (int i = 0; i < 64; i++) buf[i] = (signed char) (i * 3);
  const signed char* p = adv(buf, 3, 4);
  const signed char* q = (const signed char*) (8u * sizeof(signed char) + (intptr_t) p);
  unsigned long long u = 5;
  const signed char* r = (const signed char*) ((intptr_t) q - 2ull * u);
  const signed char* s = (const signed char*) ((intptr_t) r + (size_t) 3 - 1);
  printf("%d %d %d %d\n", p[0], q[0], r[0], s[0]);
  return 0;
}
"""


def r65_pos(t, rw, js):
    c = _code122(t)
    return (len(ev(rw, "R65")) == 4 and "(intptr_t)" not in c and c.count("(uintptr_t)") == 4 and "(uintptr_t) w + nc * kc" in c and
            "8u * sizeof(signed char) + (uintptr_t) p" in c and exec_equal(R65_POS, t))


case("R65 positive (x86, opt-in): `(intptr_t) p + e` / `e + (intptr_t) p` / `(intptr_t) p - e` with an unsigned 64-bit operand `e` (size_t, unsigned long long, expressions): the cast becomes "
     "`(uintptr_t)`; the sum is still computed in unsigned 64-bit arithmetic; host gcc equal", R65_POS, "ok", r65_pos, pre=False, extra=R65_FLAG)
case("R65 positive (neon profile)", R65_POS, "ok", r65_pos, pre=False, isa="neon", extra=R65_FLAG)
case("R65 positive (rvv profile)", R65_POS, "ok", r65_pos, pre=False, isa="rvv", extra=R65_FLAG)
case("R65 off by default (no flag): the text is unchanged", R65_POS, "ok", lambda t, rw: not ev(rw, "R65") and t.count("(intptr_t)") == 4, pre=False)
R65_KEEP = r"""#include <stdio.h>
#include <stdint.h>
#include <stddef.h>
int main(void) {
  signed char buf[16] = {1, 2, 3, 4, 5, 6, 7, 8};
  const signed char* p = buf;
  ptrdiff_t d = 2;
  unsigned int ui = 3;
  int i = 4;
  intptr_t a = (intptr_t) p + 5;
  intptr_t b = (intptr_t) p + d;
  intptr_t c = (intptr_t) p + ui;
  intptr_t e = (intptr_t) i;
  long long ll = 3;
  size_t nn = 2;
  intptr_t g = (intptr_t) p + ll;
  intptr_t h = (intptr_t) i + (intptr_t) nn;
  intptr_t k2 = (intptr_t) i + nn;
  int same = (intptr_t) p == (intptr_t) buf;
  printf("%d %d %d %d %d %d %d %d\n", *(signed char*) a, *(signed char*) b, *(signed char*) c, (int) e, same, *(signed char*) g, (int) h, (int) k2);
  return 0;
}
"""
case("R65 no change: the sum stays signed (int, ptrdiff_t, unsigned int, long long), the operand is an integer, or the cast is in a comparison: nothing is rewritten",
     R65_KEEP, "ok", lambda t, rw: not ev(rw, "R65") and "(uintptr_t)" not in t and exec_equal(R65_KEEP, t), pre=False, extra=R65_FLAG)
case("R65 (hvx profile, ILP32 target): a 32-bit unsigned operand (size_t) is rewritten, a 64-bit one (unsigned long long) is not: converting the 32-bit signed value to the wider type "
     "sign-extends, `(uintptr_t) p` would zero-extend",
     "#include <stdint.h>\n#include <stddef.h>\nconst signed char* f(const signed char* w, size_t n, unsigned long long m) {\n"
     "  const signed char* a = (const signed char*)((intptr_t) w + n);\n  const signed char* b = (const signed char*)((intptr_t) w + m);\n  return a < b ? a : b;\n}\n",
     "ok", lambda t, rw, js: len(ev(rw, "R65")) == 1 and "(uintptr_t) w + n" in t and "(intptr_t) w + m" in t, pre=False, isa="hvx", extra=R65_FLAG)
case("R65 rejected 00: uintptr_t is not declared (preprocessed unit)", """/* END-TYPES */
typedef long intptr_t;
typedef unsigned long size_t;
const signed char* f(const signed char* w, size_t n) { return (const signed char*)((intptr_t) w + n); }
""", "reject:R65", pre=True, extra=R65_FLAG)
case("R65 rejected 01: uintptr_t has another width than intptr_t (preprocessed unit)", """/* END-TYPES */
typedef long intptr_t;
typedef unsigned int uintptr_t;
typedef unsigned long size_t;
const signed char* f(const signed char* w, size_t n) { return (const signed char*)((intptr_t) w + n); }
""", "reject:R65", pre=True, extra=R65_FLAG)
case("R65 rejected 02: the (intptr_t) cast comes from a macro",
     "#include <stdint.h>\n#include <stddef.h>\n#define IP(p) ((intptr_t) (p))\nconst signed char* f(const signed char* w, size_t n) { return (const signed char*)(IP(w) + n); }\n",
     "reject:R65", pre=False, extra=R65_FLAG)
case("R65 positive (preprocessed unit, `long long` typedefs as in w37's shim)", """/* END-TYPES */
typedef long long intptr_t;
typedef unsigned long long uintptr_t;
typedef unsigned long long size_t;
const signed char* f(const signed char* w, size_t nc, size_t kc) { return (const signed char*)((intptr_t) w + nc * kc); }
""", "ok", lambda t, rw, js: len(ev(rw, "R65")) == 1 and "(uintptr_t) w + nc * kc" in t, pre=True, extra=R65_FLAG)

# ---- v1.23.5 (w35 T12): R66 (opt-in): `(ptrdiff_t|long long|int64_t) E`, E 64-bit unsigned -> `qcp_conv_u64_s64(E)` --------------------------------
R66_FLAG = ["--u64-conv-provider"]
# host definition of the provider (the contract is in the library; two's complement written without a cast, so the comparison is not trivial)
R66_DEF = ("static long long qcp_conv_u64_s64(unsigned long long x) "
           "{ return x < 9223372036854775808ull ? (long long) x : -(long long) (18446744073709551615ull - x) - 1; }\n")
R66_POS = r"""#include <stdio.h>
#include <stdint.h>
#include <stddef.h>
typedef long long my_s64;
static long long g(size_t n, uint64_t u, unsigned long long w, unsigned int ui, int64_t s) {
  long long t = 0;
  t += (my_s64) u;
  int guard = 0;
  for (ptrdiff_t k = (ptrdiff_t) n - 9; k > 0 && guard < 50; k -= 9, guard++) { t += k; }
  t += (long long) u + (int64_t) (w * 2) + (long long) ui + (long long) s + (intmax_t) u;
  ptrdiff_t m = n;
  t += m + (ptrdiff_t) n / 2 + (long) u;
  t += (int) u + (long long) (unsigned long long) ui + (long long) (s + 1);
  t += (long long) ((unsigned long long) u >> 1);
  return t;
}
int main(void) {
  const size_t ns[] = {0, 5, 9, 40, (size_t) 1 << 62, ((size_t) 1 << 63) + 7, (size_t) -1};
  for (unsigned i = 0; i < sizeof ns / sizeof ns[0]; i++)
    printf("%lld\n", g(ns[i], ns[i] * 3 + 1, ns[(i + 3) % 7], (unsigned) ns[i], (int64_t) ns[i] - 4));
  return 0;
}
"""


def r66_pos(t, rw, js):
    c = _code122(t)
    return (len(ev(rw, "R66")) == 18 and "qcp_conv_u64_s64(n) - 9" in c and "qcp_conv_u64_s64((w * 2))" in c and "qcp_conv_u64_s64(u)" in c and
            "qcp_conv_u64_s64(n) / 2" in c and c.count("qcp_conv_u64_s64(") == 9 and "(long long) ui" in c and "(my_s64) u" in c and "(int) u" in c and "ptrdiff_t m = n;" in c and
            "long long qcp_conv_u64_s64" not in c and exec_equal(R66_DEF_PROG, R66_DEF + t))


R66_DEF_PROG = R66_POS
case("R66 positive (x86, opt-in): explicit `(ptrdiff_t|long long|int64_t|intmax_t|long) E` of a 64-bit unsigned E (size_t, uint64_t, unsigned long long, expressions) becomes "
     "`qcp_conv_u64_s64(E)`, no declaration is emitted; unsigned int sources, narrower targets, unsigned targets, already-signed sources and implicit conversions stay; "
     "host gcc with a two's-complement definition of the provider equal (values around 2^63 and 2^64-1)", R66_POS, "ok", r66_pos, pre=False, extra=R66_FLAG)
case("R66 positive (neon profile)", R66_POS, "ok", r66_pos, pre=False, isa="neon", extra=R66_FLAG)
case("R66 positive (rvv profile)", R66_POS, "ok", r66_pos, pre=False, isa="rvv", extra=R66_FLAG)
case("R66 off by default (no flag): the casts stay", R66_POS, "ok", lambda t, rw: not ev(rw, "R66") and "qcp_conv_u64_s64" not in t, pre=False)
case("R66 (hvx profile, ILP32 target): only the 64-bit target `long long` is rewritten; `ptrdiff_t`, `long` and `intmax_t`... that are 32-bit or whose source is 32-bit stay",
     "#include <stdint.h>\n#include <stddef.h>\nlong long f(size_t n, uint64_t u) {\n  return (long long) u + (ptrdiff_t) n + (long) u;\n}\n", "ok",
     lambda t, rw, js: len(ev(rw, "R66")) == 2 and "qcp_conv_u64_s64(u) + (ptrdiff_t) n + (long) u" in t, pre=False, isa="hvx", extra=R66_FLAG)
case("R66 positive (preprocessed unit, `long long` typedefs): the maxpool shape", """/* END-TYPES */
typedef unsigned long long size_t;
typedef long long ptrdiff_t;
long long f(size_t kernel_elements) {
  long long t = 0;
  for (ptrdiff_t k = (ptrdiff_t) kernel_elements - 9; k > 0; k -= 9) t += k;
  return t;
}
""", "ok", lambda t, rw, js: len(ev(rw, "R66")) == 2 and "ptrdiff_t k = qcp_conv_u64_s64(kernel_elements) - 9;" in t and "long long qcp_conv" not in t, pre=True, extra=R66_FLAG)
case("R66 rejected 00: the conversion comes from a macro",
     "#include <stddef.h>\n#define SIGNED(x) ((long long) (x))\nlong long f(size_t n) { return SIGNED(n); }\n", "reject:R66", pre=False, extra=R66_FLAG)
case("R66 rejected 01: the program already mentions the provider's name",
     "#include <stddef.h>\nlong long qcp_conv_u64_s64(unsigned long long x) { return (long long) x; }\nlong long f(size_t n) { return (long long) n; }\n", "reject:R66", pre=False, extra=R66_FLAG)

# ---- v1.23.6 (w37 T13): R66 also rewrites a cast written by hand as an argument of a macro invocation ------------------------------------------
R66_ARG = r"""#include <stdio.h>
#include <stdint.h>
#include <stddef.h>
#define USE(x) ((x) + 1)
#define OUT(x) USE(x)
#define PAIR(a, b) ((a) - (b))
static long long g(size_t n, uint64_t u) {
  long long a = USE((long long) n);
  long long b = OUT(USE((int64_t) u * 2));
  long long c = USE(USE((ptrdiff_t) (n + 1)));
  long long d = PAIR((long long) u, (int64_t) (n >> 1));
  long long e = USE((long long) (unsigned) n);
  return a + b + c + d + e;
}
int main(void) {
  const size_t ns[] = {0, 5, 40, (size_t) 1 << 62, ((size_t) 1 << 63) + 7, (size_t) -1};
  for (unsigned i = 0; i < sizeof ns / sizeof ns[0]; i++) printf("%lld\n", g(ns[i], ns[(i + 2) % 6] * 3 + 1));
  return 0;
}
"""


def r66_arg(t, rw, js):
    c = _code122(t)
    return (len(ev(rw, "R66")) == 10 and "USE(qcp_conv_u64_s64(n))" in c and "OUT(USE(qcp_conv_u64_s64(u) * 2))" in c and
            "USE(USE(qcp_conv_u64_s64((n + 1))))" in c and "PAIR(qcp_conv_u64_s64(u), qcp_conv_u64_s64((n >> 1)))" in c and
            "USE((long long) (unsigned) n)" in c and "long long qcp_conv_u64_s64" not in c and exec_equal(R66_ARG, R66_DEF + t))


case("R66 positive (x86, opt-in): casts written by hand as arguments of macro invocations (also nested macros, several arguments) are rewritten in place; an unsigned-int source in "
     "an argument stays; host gcc equal", R66_ARG, "ok", r66_arg, pre=False, extra=R66_FLAG)
case("R66 positive (preprocessed-style unit, function-like macro in the source): the argument cast is rewritten", """/* END-TYPES */
typedef unsigned long long size_t;
typedef long long ptrdiff_t;
#define USE(x) ((x) + 1)
long long f(size_t n) { return USE((ptrdiff_t) n); }
""", "ok", lambda t, rw, js: len(ev(rw, "R66")) == 2 and "USE(qcp_conv_u64_s64(n))" in t, pre=True, extra=R66_FLAG)
R66_MNEG = [
    ("the cast is in the body of a function-like macro", "#define SIGNED(x) ((long long) (x))\nlong long f(size_t n) { return SIGNED(n); }\n"),
    ("the cast type comes from an object-like macro", "#define LL (long long)\nlong long f(size_t n) { return LL n; }\n"),
    ("the cast is split across a macro boundary: the operand ends in a macro body", "#define MAC2(x) ((x) + 1u)\nunsigned long long f(size_t n) { return (long long) MAC2(n); }\n"),
    ("the operand is a macro invocation that expands to its own argument (the cast ends inside another invocation)", "#define IDM(x) x\nlong long f(size_t n) { return (long long) IDM(n); }\n"),
    ("type and operand are macro arguments of a macro that builds the cast", "#define CASTOF(t, x) ((t) (x))\nlong long f(size_t n) { return CASTOF(long long, n); }\n"),
]
for _i, (_name, _src) in enumerate(R66_MNEG):
    case(f"R66 rejected {_i + 2:02d}: {_name}", "#include <stddef.h>\n" + _src, "reject:R66", pre=False, extra=R66_FLAG)
case("R66 rejected 06: an argument cast whose macro also stringifies the argument (the structure check catches the changed string)",
     "#include <stddef.h>\n#include <stdio.h>\n#define SHOW(x) (puts(#x), (x))\nlong long f(size_t n) { return SHOW((long long) n); }\n", "reject:INTERNAL", pre=False, extra=R66_FLAG)
R66_XC = r"""#include <stdio.h>
#include <stdint.h>
#include <emmintrin.h>
static int k(const int* in, uint64_t u) {
  __m128i v = _mm_loadu_si128((const __m128i*) in);
  v = _mm_add_epi64(v, _mm_set1_epi64x((int64_t) u));
  int r[4];
  _mm_storeu_si128((__m128i*) r, v);
  return r[0] + r[1] + r[2] + r[3];
}
int main(void) { int in[4] = {1, 2, 3, 4}; printf("%d\n", k(in, 5)); printf("%d\n", k(in, 18446744073709551615ull)); return 0; }
"""
case("R66 + X-C (x86): the provider is known to be pure, so R29 can lift `qcp_conv_u64_s64(u)` out of the nested vector call `_mm_add_epi64(v, _mm_set1_epi64x((int64_t) u))`; "
     "host gcc (lowered program, generated header, provider defined on the host) equal", R66_XC, "ok",
     lambda t, rw, js: len(ev(rw, "R66")) == 2 and len(ev(rw, "R29")) >= 1 and "qcp_conv_u64_s64(u)" in t and exec_equal_xc(R66_XC, R66_DEF + t, js), pre=False, extra=R66_FLAG)

# ---- v1.23.7 (w36 T14): R17b (opt-in): R17 under --preprocessed accepts a body-less `_mm*` callee that the system intrinsic headers declare -----
R17B_FLAG = ["--trust-intrinsic-vocabulary"]
R17B_CFG = ["--config", str(_R61_NOXC)]


def _r17b_unit(decl, call="_mm256_loadu_si256((const __m256i*) tbl)", body=None):
    use = body if body is not None else "  __m256i v = " + call + ";\n  *out = v;\n"
    return ("/* END-TYPES */\ntypedef struct { long long a, b, c, d; } __m256i;\n" + decl + "\nstatic void f(__m256i *out) {\n"
            "  static const int tbl[8] = {1, 2, 3, 4, 5, 6, 7, 8};\n" + use + "}\n")


R17B_POS = _r17b_unit("__m256i _mm256_loadu_si256(const __m256i *p);")
case("R17b positive (x86 preprocessed, opt-in): the table is passed to a prototype-only `_mm256_loadu_si256` that the system headers declare with a pointer-to-const: R17 turns it into "
     "an automatic array; the accepted callee is recorded in the result JSON", R17B_POS, "ok",
     lambda t, rw, js: (len([e for e in rw if e["rule"] == "R17"]) == 1 and "static const float tbl" not in t and
                        js["r17b_vocabulary_accepted"] == [{"callee": "_mm256_loadu_si256", "argument_positions": [0], "header_signature": "__m256i (const __m256i_u *)"}]),
     pre=True, extra=R17B_FLAG + R17B_CFG)
case("R17b off by default (no flag): the same unit is rejected by R17 as before", R17B_POS, "reject:STATIC", pre=True, extra=R17B_CFG)
case("R17b positive (x86 preprocessed): the table at an offset, `&tbl[2]`, with a cast to the header's pointer type",
     _r17b_unit("__m256i _mm256_loadu_si256(const __m256i *p);", "_mm256_loadu_si256((const __m256i*) &tbl[2])"), "ok",
     lambda t, rw, js: len([e for e in rw if e["rule"] == "R17"]) == 1 and len(js["r17b_vocabulary_accepted"]) == 1, pre=True, extra=R17B_FLAG + R17B_CFG)
R17B_NEG = [
    ("the same name has a body in the unit", _r17b_unit("__m256i _mm256_loadu_si256(const __m256i *p) { __m256i r; return r; }")),
    ("a name that the system headers do not declare (it matches the pure regex, so only the header table refuses it)", _r17b_unit("__m256i _mm256_my_ext(const __m256i *p);", "_mm256_my_ext((const __m256i*) tbl)")),
    ("a non-const parameter in the unit's declaration", _r17b_unit("__m256i _mm256_loadu_si256(__m256i *p);", "_mm256_loadu_si256((__m256i*) tbl)")),
    ("the unit's declaration has another arity than the header's", _r17b_unit("__m256i _mm256_loadu_si256(const __m256i *p, int extra);", "_mm256_loadu_si256((const __m256i*) tbl, 1)")),
    ("a store intrinsic receives the table (outside the reads-only vocabulary)", _r17b_unit("void _mm256_storeu_si256(__m256i *p, __m256i a);", body="  __m256i v = {0};\n  _mm256_storeu_si256((__m256i*) tbl, v);\n  *out = v;\n")),
    ("a header function outside the reads-only regex (`_mm_stream_load_si128`) is not trusted even with a pointer-to-const",
     _r17b_unit("typedef struct { long long a, b; } __m128i;\n__m128i _mm_stream_load_si128(const __m128i *p);",
                body="  __m128i w = _mm_stream_load_si128((const __m128i*) tbl);\n  (void) w;\n")),
    ("a callee that is not an `_mm*` function at all", _r17b_unit("__m256i other_load(const __m256i *p);", "other_load((const __m256i*) tbl)")),
]
for _i, (_name, _src) in enumerate(R17B_NEG):
    case(f"R17b rejected {_i:02d}: {_name}", _src, "reject:STATIC", pre=True, extra=R17B_FLAG + R17B_CFG)

# ---- v1.23.8 (w35 T15): --lp64-view (hvx only): R66 judges widths by QCP's LP64 view of the HVX unit ([VEKTO-M-ilp32]) ----------------------------------
LP64_FLAGS = ["--u64-conv-provider", "--lp64-view"]
LP64_POS = r"""#include <stdio.h>
#include <stdint.h>
#include <stddef.h>
static long long g(size_t n, uintptr_t p, uint64_t u, unsigned int ui, uint32_t u32, unsigned long long w) {
  long long t = 0;
  int guard = 0;
  for (ptrdiff_t k = (ptrdiff_t) n - 9; k > 0 && guard < 50; k -= 9, guard++) { t += k; }
  t += (intptr_t) p + (int64_t) u + (long long) w;
  t += (ptrdiff_t) ui + (int64_t) u32;
  t += (long) n;
  return t;
}
int main(void) {
  const size_t ns[] = {0, 5, 40, 1u << 20, (size_t) 1 << 40, (size_t) 1 << 62};
  for (unsigned i = 0; i < sizeof ns / sizeof ns[0]; i++)
    printf("%lld\n", g(ns[i], ns[(i + 1) % 6], ns[(i + 2) % 6] * 3, (unsigned) ns[i], (uint32_t) (ns[i] >> 3), ns[(i + 3) % 6]));
  return 0;
}
"""


def lp64_pos(t, rw, js):
    c = _code122(t)
    return (len(ev(rw, "R66")) == 8 and "qcp_conv_u64_s64(n) - 9" in c and "qcp_conv_u64_s64(p) + qcp_conv_u64_s64(u) + qcp_conv_u64_s64(w)" in c and
            "(ptrdiff_t) ui + (int64_t) u32" in c and "(long) n" in c and "long long qcp_conv_u64_s64" not in c and
            js["lp64_view"]["enabled"] and js["lp64_view"]["condition"] == "VEKTO-M-ilp32" and js["lp64_view"]["r66_rewrites_relying_on_it"] == 8 and
            exec_equal(LP64_POS, R66_DEF + t))


case("--lp64-view (hvx, opt-in): `(ptrdiff_t) n` of a size_t, `(intptr_t) p` of a uintptr_t, `(int64_t) u` of a uint64_t, `(long long) w` of an unsigned long long are rewritten although "
     "Hexagon is ILP32; a 32-bit `unsigned int`/`uint32_t` source and a `(long)` target stay; the result JSON records the flag and the number of rewrites relying on it; "
     "the host (LP64 view) runs original and rewritten programs equal", LP64_POS, "ok", lp64_pos, pre=False, isa="hvx", extra=LP64_FLAGS)
case("--lp64-view absent (hvx): only the casts that are 64-bit on Hexagon too (uint64_t, unsigned long long sources) are rewritten; `(ptrdiff_t) n` and `(intptr_t) p` stay "
     "(Hexagon's size_t and uintptr_t are 32-bit), as in v1.23.7, and there is no lp64_view record", LP64_POS, "ok",
     lambda t, rw, js: len(ev(rw, "R66")) == 4 and "lp64_view" not in js and "(ptrdiff_t) n - 9" in t and "(intptr_t) p" in t, pre=False, isa="hvx", extra=["--u64-conv-provider"])
for _isa in ("x86", "neon", "rvv"):
    case(f"--lp64-view is rejected with --isa {_isa}", LP64_POS, "reject:LP64VIEW", pre=False, isa=_isa, extra=LP64_FLAGS)
case("--lp64-view without --u64-conv-provider (hvx): nothing is rewritten, the flag is still recorded", LP64_POS, "ok",
     lambda t, rw, js: not ev(rw, "R66") and js["lp64_view"]["r66_rewrites_relying_on_it"] == 0, pre=False, isa="hvx", extra=["--lp64-view"])
case("--lp64-view (hvx): a cast of an expression that lost its typedef name (`n + 1u` has type unsigned int on Hexagon) is left alone",
     "#include <stdint.h>\n#include <stddef.h>\nlong long f(size_t n) { return (ptrdiff_t) (n + 1u); }\n", "ok",
     lambda t, rw, js: not ev(rw, "R66") and "(ptrdiff_t) (n + 1u)" in t, pre=False, isa="hvx", extra=LP64_FLAGS)

# ---- v1.23.9 (w36 T17): R67 (opt-in, hvx only): `*(HVX_UVector*)E` with E a pointer to a 16/64-bit integer type ------------------------------------------
R67_FLAG = ["--hvx-typed-uvector"]
R67_POS = HVX_HEAD + """void f(const uint64_t* in, uint64_t* out, const uint16_t* in16, uint16_t* out16, const int16_t* sin, const uint32_t* in32, uint32_t* out32,
       const long long* ll) {
  HVX_Vector a = *((const HVX_UVector*) in);
  *((HVX_UVector*) out) = Q6_Vw_vadd_VwVw(a, a);
  HVX_Vector b = *((const HVX_UVector*) in16);
  *((HVX_UVector*) (out16 + 64)) = b;
  HVX_Vector c = *((const HVX_UVector*) (sin + 64));
  HVX_Vector d = *((const HVX_UVector*) in32);
  *((HVX_UVector*) out32) = d;
  HVX_Vector e = *((const HVX_UVector*) ll);
  *((HVX_UVector*) (out + 16)) = Q6_Vw_vadd_VwVw(c, e);
}
"""


def r67_pos(t, rw, js):
    c = code_only(t)
    ops = {r["ptr_op"]: r for r in js["ptr_ops"] if r.get("kind") in ("load", "store")}
    return (sorted(ops) == ["qcp_p_load_HVX_UVector_uint32_t", "qcp_p_load_HVX_UVector_uint8_t", "qcp_p_store_HVX_UVector_uint32_t", "qcp_p_store_HVX_UVector_uint8_t"] and
            "qcp_p_load_HVX_UVector_uint8_t(&a, (const uint8_t*) in);" in c and "qcp_p_load_HVX_UVector_uint8_t(&b, (const uint8_t*) in16);" in c and
            "(uint8_t*) out," in c and "qcp_p_store_HVX_UVector_uint8_t((uint8_t*)(out16 + 64), &b);" in c.replace("  ", " ") and
            "qcp_p_load_HVX_UVector_uint8_t(&c, (const uint8_t*)(sin + 64));" in c and "qcp_p_load_HVX_UVector_uint32_t(&d, in32);" in c and
            "qcp_p_load_HVX_UVector_uint8_t(&e, (const uint8_t*) ll);" in c and
            js["hvx_typed_uvector"]["enabled"] and js["hvx_typed_uvector"]["sites"] == 7 and not re.search(r"\*\s*\(\s*\(?(?:const )?HVX_\w*Vector\s*\*\)", c))


case("R67 positive (hvx, opt-in): `*(HVX_UVector*)E` with E a pointer to uint64_t / uint16_t / int16_t / long long is lowered through a byte pointer (`qcp_p_{load,store}_HVX_UVector_uint8_t` "
     "with `(const uint8_t*) E` / `(uint8_t*) E`; an offset expression is parenthesised); 32-bit `uint32_t` keeps its typed name (R54); the result JSON records the flag and the "
     "number of byte-view sites", R67_POS, "ok", r67_pos, pre=False, isa="hvx", extra=R67_FLAG)
case("R67 off by default (hvx): the same unit is rejected as before (VECEXPR: only char class, void, uint32_t/int/float pointees)", R67_POS, "reject:VECEXPR", pre=False, isa="hvx")
R67_NEG = [
    ("a pointer to a struct", "struct S { int a; };\nvoid f(const struct S* p, uint8_t* q) { HVX_Vector a = *((const HVX_UVector*) p); *((HVX_UVector*) q) = a; }\n"),
    ("a pointer to a double", "void f(const double* p, uint8_t* q) { HVX_Vector a = *((const HVX_UVector*) p); *((HVX_UVector*) q) = a; }\n"),
    ("a pointer to a vector", "void f(const HVX_Vector* p, uint8_t* q) { HVX_Vector a = *((const HVX_UVector*) p); *((HVX_UVector*) q) = a; }\n"),
    ("a pointer to a pointer", "void f(const void** p, uint8_t* q) { HVX_Vector a = *((const HVX_UVector*) p); *((HVX_UVector*) q) = a; }\n"),
    ("a store through a pointer to const uint64_t", "void f(const uint64_t* p) { HVX_Vector v = Q6_V_vzero(); *((HVX_UVector*) p) = v; }\n"),
    ("a store through a volatile uint64_t pointer", "void f(volatile uint64_t* p) { HVX_Vector v = Q6_V_vzero(); *((HVX_UVector*) p) = v; }\n"),
]
for _i, (_name, _src) in enumerate(R67_NEG):
    case(f"R67 rejected {_i:02d} (hvx, flag on): {_name}", HVX_HEAD + _src, "reject:VECEXPR", pre=False, isa="hvx", extra=R67_FLAG)
for _isa in ("x86", "neon", "rvv"):
    case(f"R67 flag with --isa {_isa} is rejected", "int f(int x) { return x; }\n", "reject:R67", pre=False, isa=_isa, extra=R67_FLAG)

# ---- v1.23.9 (w36 T16): R64b: `aligned(N) static const` local arrays with an initialiser under --local-aligned-sidefile -----------------------------------
R64B_POS = r"""#include <stdio.h>
static int f(int n) {
  __attribute__((__aligned__(16))) static const unsigned char pos0[16] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15};
  static const unsigned char pos1[4] __attribute__((aligned(8))) = {9, 8, 7, 6};
  int r = pos0[n & 15] + pos1[n & 3];
  return r;
}
static int g(int n) {
  __attribute__((aligned(32))) static const int wide[2][4] = {{1, 2, 3, 4}, {5, 6, 7, 8}};
  int r = wide[n & 1][n & 3];
  return r;
}
int main(void) { printf("%d %d %d\n", f(3), f(20), g(5)); return 0; }
"""


def r64b_pos(t, rw, js, out):
    c = code_only(t)
    side = json.loads((out / "t.alignments.json").read_text())
    recs = [(x["function"], x["variable"], x["type"], x["alignment"]) for x in side["alignments"]]
    return (recs == [("f", "pos0", "const unsigned char[16]", 16), ("f", "pos1", "const unsigned char[4]", 8), ("g", "wide", "const int[2][4]", 32)] and
            len(ev(rw, "R17")) == 3 and "static" not in c.replace("static int", "") and c.count("aligned") == 0 and t.count("R64: aligned(") == 3 and exec_equal(R64B_POS, t))


case("R64b positive (x86, --local-aligned-sidefile): `aligned(N) static const` local arrays with an initialiser (attribute before `static` or after the declarator; one 2-D) lose the attribute "
     "(recorded, same format as R64) and `static` (R17): automatic const arrays; host gcc equal", R64B_POS, "ok", r64b_pos, pre=False, extra=R64_FLAG)
case("R64b without the flag: the attribute-first form is still rejected by R17 (the attribute is never dropped silently)", R64B_POS, "reject:STATIC", pre=False)
R64B_NEG = [
    ("a non-const static array", "static unsigned char a[4] __attribute__((aligned(8))) = {1, 2, 3, 4};\n  int r = a[1];"),
    ("a static const array without initialiser", "static const unsigned char a[4] __attribute__((aligned(8)));\n  int r = a[1];"),
    ("the attribute shares its list with another", "static const unsigned char a[4] __attribute__((aligned(8), __unused__)) = {1, 2, 3, 4};\n  int r = a[1];"),
    ("the table is passed to a non-intrinsic call (address escape; R17)", "static const unsigned char a[4] __attribute__((aligned(8))) = {1, 2, 3, 4};\n  int r = sink(a);"),
    ("a static const scalar (not an array)", "static const int a __attribute__((aligned(8))) = 3;\n  int r = a;"),
]
for _i, (_name, _stmt) in enumerate(R64B_NEG):
    case(f"R64b rejected {_i:02d}: {_name}", "#include <stdio.h>\nint sink(const unsigned char* p);\nint main(void) {\n  " + _stmt + "\n  printf(\"%d\\n\", r);\n  return 0;\n}\n",
         "reject:" + ("STATIC" if "non-intrinsic" in _name else "R64"), pre=False, extra=R64_FLAG)
