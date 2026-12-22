# v1.14 fixtures: R46 (function-like macro intrinsics nested in the arguments of another macro intrinsic), R45, R44, R43.
# Exec'd by rule_tests.py after rule_tests_v113.py; uses `case`, `fx`, `exec_equal_x86`, `ev`, `code_only`, `TEMP_DECL`, `re`, `json`,
# `Path`, `tempfile`, `HERE`.

# ---- R46 ---------------------------------------------------------------------------------------
R46_POS = fx(r"""  r = _mm256_cmp_ps(_mm256_cmp_ps(a, b, _CMP_LT_OQ), a, _CMP_LT_OQ);
  _mm256_storeu_ps(out, r);
  __m256 s = _mm256_shuffle_ps(_mm256_shuffle_ps(a, b, 0x44), _mm256_round_ps(b, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC), _MM_SHUFFLE(1, 0, 3, 2));
  _mm256_storeu_ps(out + 8, s);
  __m256 p = _mm256_add_ps(_mm256_permute2f128_ps(a, b, 0x20), _mm256_permute2f128_ps(a, b, 0x31));
  _mm256_storeu_ps(out + 16, p);
  __m128i o = _mm_shuffle_epi32(_mm_packs_epi16(_mm256_castsi256_si128(_mm256_castps_si256(a)), _mm256_extracti128_si256(_mm256_castps_si256(b), 1)), _MM_SHUFFLE(3, 1, 2, 0));
  _mm_storeu_si128((__m128i*) (out + 24), o);
  _mm256_storeu_ps(out + 32, _mm256_blendv_ps(_mm256_shuffle_ps(_mm256_cmp_ps(a, b, _CMP_GT_OQ), a, 0x1b), b, _mm256_cmp_ps(b, a, _CMP_LE_OQ)));""")


def r46_pos_check(t, rw):
    c = code_only(t)
    temps = TEMP_DECL.findall(t)
    decl = {m.group(1): m.group(2) for m in re.finditer(r"const __m\d+\w* (qcpv_h\d+) = ([^;]*);", c)}
    # the immediates stay literal constant expressions inside the temporaries, the outer call keeps its own
    lit = ("_mm256_cmp_ps(a, b, _CMP_LT_OQ)" in c and "_mm256_permute2f128_ps(a, b, 0x20)" in c and
           "_mm256_permute2f128_ps(a, b, 0x31)" in c and "_mm256_extracti128_si256(_mm256_castps_si256(b), 1)" not in c and
           "_mm256_extracti128_si256(qcpv_h" in c and "_MM_SHUFFLE(3, 1, 2, 0)" in c and "_MM_SHUFFLE(1, 0, 3, 2)" in c and
           "_mm256_round_ps(b, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC)" in c)
    # no macro-intrinsic call is left inside the argument list of another macro intrinsic
    flat = not re.search(r"\b(?:_mm256_cmp_ps|_mm256_shuffle_ps|_mm256_permute2f128_ps|_mm_shuffle_epi32|_mm256_extracti128_si256|_mm256_round_ps)\s*\([^;]*\b_mm\w*\s*\(", c)
    return (len(temps) == len(set(temps)) and len(temps) == 14 and lit and flat and
            len([e for e in ev(rw, "R29") if e["original"] == ""]) == 5 and exec_equal_x86(R46_POS, t))


case("R46 positive (x86, X-C off): macro intrinsics (_mm256_cmp_ps, _mm256_shuffle_ps twice nested, _mm256_round_ps, _mm256_permute2f128_ps twice as siblings, "
     "_mm256_extracti128_si256 below a function call) nested in the arguments of another macro intrinsic are lifted into `const T qcpv_hN = ...;`, "
     "immediates untouched, native bits equal", R46_POS, "ok", r46_pos_check, pre=False, extra=["--config", str(V19_CFG)])

R46_NEG = [
    ("nested macro intrinsic under `?:` in the arguments of a macro intrinsic", "r = _mm256_cmp_ps(n ? _mm256_cmp_ps(a, b, _CMP_LT_OQ) : a, b, _CMP_LT_OQ);"),
    ("nested macro intrinsic in the condition of an `if`", "if (_mm256_movemask_ps(_mm256_cmp_ps(_mm256_cmp_ps(a, b, _CMP_LT_OQ), b, _CMP_LT_OQ))) n = 1;"),
    ("nested macro intrinsic under `&&` (a non-vector call with a macro argument)", "int t = n && _mm256_movemask_ps(_mm256_shuffle_ps(_mm256_cmp_ps(a, b, 1), b, 0x1b));"),
    ("user-defined function-like macro whose body is a vector call inside the arguments of a macro intrinsic",
     "#define MK(x) _mm256_add_ps((x), (x))\n  r = _mm256_cmp_ps(MK(a), b, _CMP_LT_OQ);"),
    ("the name of the nested macro occurs in a comment before the real nested call (the located text span does not hold the argument tokens)",
     "r = _mm256_cmp_ps(/* _mm256_cmp_ps(a, a, 0) */ _mm256_cmp_ps(a, b, _CMP_LT_OQ), a, _CMP_LT_OQ);"),
    ("nested macro intrinsic next to an impure call in the same statement", "r = _mm256_cmp_ps(_mm256_cmp_ps(a, b, _CMP_LT_OQ), impureh(a, b), _CMP_LT_OQ);"),
]
for _i, (_name, _stmt) in enumerate(R46_NEG):
    case(f"R46 rejected {_i:02d}: {_name}", fx("  " + _stmt, main=False), "reject:R29", pre=False, extra=["--config", str(V19_CFG)])

_r46_dir = Path(tempfile.mkdtemp(prefix="r46cfg_"))
_cfg46 = json.loads(V19_CFG.read_text())
_cfg46["isa"]["x86"]["pure_regex"] = _cfg46["isa"]["x86"]["pure_regex"].replace("(?!\\w*(?:store", "(?!\\w*(?:extractf128|store")
R46_NOPURE_CFG = _r46_dir / "r46-nopure.json"
R46_NOPURE_CFG.write_text(json.dumps(_cfg46, indent=1))
case("R46 negative control (x86, config): `_mm256_extractf128_ps` is removed from the pure callees, so the nested macro intrinsic is not a known-pure callee and R29 rejects",
     fx("  r = _mm256_insertf128_ps(a, _mm_add_ps(_mm256_extractf128_ps(a, 1), _mm256_extractf128_ps(b, 0)), 1);", main=False), "reject:R29", pre=False,
     extra=["--config", str(R46_NOPURE_CFG)])
case("R46 control (x86): the same statement with the default pure callees is accepted (the nested `_mm256_extractf128_ps` below a function call inside the `_mm256_insertf128_ps` arguments are lifted)",
     fx("  r = _mm256_insertf128_ps(a, _mm_add_ps(_mm256_extractf128_ps(a, 1), _mm256_extractf128_ps(b, 0)), 1);", main=False), "ok", lambda t, rw: bool(ev(rw, "R29")), pre=False, extra=["--config", str(V19_CFG)])

# ---- R45 ---------------------------------------------------------------------------------------
R45_HEAD = r"""#include <immintrin.h>
#include <stdio.h>
#include <string.h>
#define XNN_ALIGN(n) __attribute__((aligned(n)))
float gsink;
const float* gptr;
static void sink(const float* p) { gsink = p[0]; }
"""
R45_MAIN = r"""
static void show(const float* p, int n) { for (int i = 0; i < n; i++) { unsigned u; memcpy(&u, p + i, 4); printf("%08x ", u); } printf("\n"); }
int main(void) {
  float in[8], out[16];
  for (int i = 0; i < 8; i++) { in[i] = (float)(i * 3 - 7) * 0.37f; }
  for (int i = 0; i < 16; i++) out[i] = 0;
  f(out, in);
  g(out + 8, in);
  show(out, 16);
  return 0;
}
"""
R45_POS = R45_HEAD + r"""
void f(float *out, const float *in) {
  XNN_ALIGN(32) static const float tbl[8] = {1.0f, -2.5f, 0x1.8p+1f, 4.f, 5.0f, +6.0f, -0.0f, 0.25f,};
  static const double dtb[2] = {1.5, -2.0};
  static const int itb[4] = {1, 2, 3, 4};
  __m256 v = _mm256_loadu_ps(tbl);
  v = _mm256_add_ps(v, _mm256_loadu_ps(in));
  _mm256_storeu_ps(out, v);
  float s = (float) dtb[1] + (float) dtb[0] + (float) itb[2];
  out[0] = out[0] + s;
}
void g(float *out, const float *in) {
  for (int i = 0; i < 2; i++) {
    static const float tbl[4] = {10.0f, 20.0f, 30.0f, 40.0f};
    float a = tbl[i + 1] + in[i];
    float b = tbl[3 - i] * in[i];
    out[i] = a;
    out[i + 2] = b;
  }
}
""" + R45_MAIN


_cfg45x = json.loads((HERE / "config.json").read_text())
_cfg45x["isa"]["x86"]["enable_xc"] = False
_cfg45x["isa"]["x86"]["enable_r29"] = False
R45_NOXC_CFG = _r46_dir / "r45-noxc.json"
R45_NOXC_CFG.write_text(json.dumps(_cfg45x, indent=1))
N45 = 11


def r45_pos_check(t, rw):
    c = code_only(t)
    ev45 = ev(rw, "R45")
    fscope = c.split("void f(")[0]
    return (len(ev(rw, "R17")) == 1 and "itb" in c and "static const int itb" not in c and
            re.search(r"(?m)^static const float qcp_f_tbl\[8\] = \{\s*1\.0f, -2\.5f, 3\.0f, 4\.0f, 5\.0f, \+6\.0f, -0\.0f, 0\.25f\s*\};", c) is not None and
            re.search(r"(?m)^static const double qcp_f_dtb\[2\] = \{1\.5, -2\.0\};", c) is not None and
            re.search(r"(?m)^static const float qcp_g_tbl\[4\] = \{10\.0f, 20\.0f, 30\.0f, 40\.0f\};", c) is not None and
            "XNN_ALIGN(32)" not in c.split("void f(")[1] and "XNN_ALIGN(32) static" not in c and
            not re.search(r"\b(?:tbl|dtb)\b", c.split("void f(")[1].replace("qcp_f_tbl", "").replace("qcp_f_dtb", "").replace("qcp_g_tbl", "")) and
            len([e for e in ev45 if e["original"] == ""]) == 3 and len(ev45) == N45 and
            "qcp_f_tbl" in fscope and exec_equal_x86(R45_POS, t))


case("R45 positive (x86): function-local static const float/double tables (XNN_ALIGN, trailing comma, hex/negative/signed literals, one in a loop body of a second function) move to file scope as "
     "`static const T qcp_<fn>_NAME[N]`, alignment macro and trailing comma dropped, references renamed; the int table stays with R17; native bits equal", R45_POS, "ok", r45_pos_check, pre=False,
     extra=["--config", str(R45_NOXC_CFG)])

R45_FN = r"""
void f(float *out, const float *in, const float **gpp) {
%s
  out[0] = in[0];
}
void g(float *out, const float *in) { out[0] = in[1]; }
"""
R45_NEG = [
    ("the table address is passed to a user function", "STATIC", "  static const float tbl[2] = {1.0f, 2.0f};\n  sink(tbl);"),
    ("the table address is stored through a pointer parameter", "STATIC", "  static const float tbl[2] = {1.0f, 2.0f};\n  gpp[0] = tbl;"),
    ("the initialiser is not made of literals (1.0f + 2.0f)", "R45", "  static const float tbl[2] = {1.0f + 2.0f, 2.0f};\n  float x = tbl[0];\n  out[1] = x;"),
    ("several declarators in one declaration", "R45", "  static const float tbl[2] = {1.0f, 2.0f}, ubl[2] = {3.0f, 4.0f};\n  float x = tbl[0] + ubl[1];\n  out[1] = x;"),
    ("the new name qcp_f_tbl is already used", "R45", "  static const float tbl[2] = {1.0f, 2.0f};\n  float qcp_f_tbl = tbl[1];\n  out[1] = qcp_f_tbl;"),
    ("a reference to the table is written inside a user macro body", "R45", "#define LDT (tbl[1])\n  static const float tbl[2] = {1.0f, 2.0f};\n  float x = LDT;\n  out[1] = x;"),
    ("an attribute other than XNN_ALIGN(n) precedes the declarator", "R45", "  static const float tbl[2] __attribute__((aligned(16))) = {1.0f, 2.0f};\n  float x = tbl[0];\n  out[1] = x;"),
]
for _i, (_name, _rule, _stmt) in enumerate(R45_NEG):
    case(f"R45 rejected {_i:02d}: {_name}", R45_HEAD + R45_FN % _stmt, f"reject:{_rule}", pre=False)

_cfg45 = json.loads((HERE / "config.json").read_text())
_cfg45["isa"]["x86"]["enable_r45"] = False
R45_OFF_CFG = _r46_dir / "r45-off.json"
R45_OFF_CFG.write_text(json.dumps(_cfg45, indent=1))
_old = CASES[:]
CASES.clear()
_hits = 0
for _c in _old:
    if _c[0].startswith("R17 positive control: static const table passed to the system intrinsic"):
        _c = _c[:6] + (["--config", str(R45_OFF_CFG)],)
        _c = (_c[0] + " [v1.14: float tables are R45's; the control runs with enable_r45 = false]",) + _c[1:]
        _hits += 1
    CASES.append(_c)
assert _hits == 1, _hits
case("R45 control (config enable_r45 = false): the same float table falls back to R17 (local automatic const array), no R45 event",
     R45_HEAD + R45_FN % "  static const float tbl[2] = {1.0f, 2.0f};\n  float x = tbl[0];\n  out[1] = x;", "ok",
     lambda t, rw: not ev(rw, "R45") and len(ev(rw, "R17")) == 1 and "qcp_f_tbl" not in t, pre=False, extra=["--config", str(R45_OFF_CFG)])
case("R45 control (default config): the same declaration with R45 enabled gives the file-scope table and no R17 event",
     R45_HEAD + R45_FN % "  static const float tbl[2] = {1.0f, 2.0f};\n  float x = tbl[0];\n  out[1] = x;", "ok",
     lambda t, rw: bool(ev(rw, "R45")) and not ev(rw, "R17") and "static const float qcp_f_tbl[2] = {1.0f, 2.0f};" in code_only(t), pre=False)


# ---- fixtures of v1.13 that encoded "nested macro intrinsics are rejected / left alone": superseded by R46 ----
def _r46_nested_lifted(t, rw):
    c = code_only(t)
    return bool([e for e in ev(rw, "R29") if e["original"] == ""]) and "qcpv_h" in c


def _r46_neon_hidden(t, rw):
    c = code_only(t)
    return bool(ev(rw, "R29")) and "qcpv_h" in c and "vshrn_n_u32(vshlq_n_u32(" not in c


_R46_SUPERSEDED = {
    "R29 rejected (neon) 10:": ("ok", _r46_nested_lifted),
    "R29 not applied (neon): a statement whose only nesting is hidden": ("ok", _r46_neon_hidden),
    "R30 rejected 07:": ("ok", _r46_nested_lifted),
    "X-C rejected 26:": ("ok", _r46_nested_lifted),
}
_old = CASES[:]
CASES.clear()
_hits = 0
for _c in _old:
    for _pfx, (_exp, _chk) in _R46_SUPERSEDED.items():
        if _c[0].startswith(_pfx):
            _c = (_c[0] + " [v1.13: rejected / left as written; since v1.14 (R46) the nested macro intrinsics are lifted]", _c[1], _exp, _chk) + _c[4:]
            _hits += 1
            break
    CASES.append(_c)
assert _hits == 4, _hits


# ---- R46 with X-C on (the x86 default): the lifted statement then goes through R31/R32 ----
R46_XC = xfx(R46_POS.split("__m256 r = a;\n")[1].split("\n}\n")[0], main=True)


def r46_xc_check(t, rw, js):
    c = code_only(t)
    return (bool([e for e in ev(rw, "R29") if e["original"] == ""]) and
            not re.search(r"qcpo__mm256_(?:cmp_ps|shuffle_ps)\([^;]*qcpo__mm", c) and exec_equal_xc(R46_XC, t, js))


case("R46 positive (x86, X-C on): the nested macro intrinsics of the R46 fixture lower to out-parameter calls on lifted temporaries; native bits equal to the original",
     R46_XC, "ok", r46_xc_check, pre=False)
