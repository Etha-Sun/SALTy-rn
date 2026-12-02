# v1.11 fixtures: R33 (x86 --preprocessed: in-unit intrinsic wrapper definitions are removed after the redirect),
# the R20 widening (static + always_inline) and the R31 record-mention relaxation. Exec'd by rule_tests.py after
# rule_tests_v111.py; uses `case`, `xfx`, `ev`, `code_only`, `Path`, `json`, `tempfile`, `HERE`.

# ---- R33 -----------------------------------------------------------------------------------------------
PP = ["--preprocessed"]
_AI = "static inline __attribute__((always_inline)) "
R33_HEAD = ("typedef struct { float s0, s1, s2, s3; } __m128;\ntypedef struct { float s0, s1, s2, s3, s4, s5, s6, s7; } __m256;\n"
            + _AI + "__m256 _mm256_loadu_ps(const float* p) { __m256 r; r.s0 = p[0]; return r; }\n"
            + _AI + "void _mm256_storeu_ps(float* p, __m256 a) { p[0] = a.s0; }\n")
R33_W = _AI + "__m256 _mm256_wa_ps(__m256 a) { return a; }\n"
R33_K = ("void k(const float* in, float* out) {\n  __m256 a = _mm256_loadu_ps(in);\n  a = _mm256_wa_ps(a);\n"
         "  _mm256_storeu_ps(out, a);\n}\n")

R33_POS = (R33_HEAD
           + "static inline int w_helper(int x) { return x + 1; }\n"
           + _AI + "__m256 _mm256_wb_ps(__m256 a);\n"
           + _AI + "__m256 _mm256_wa_ps(__m256 a) { __m256 r = a; r.s0 = (float)w_helper(1); return r; }\n"
           + _AI + "__m256 _mm256_wb_ps(__m256 a) { return _mm256_wa_ps(a); }\n"
           + R33_K.replace("_mm256_wa_ps(a)", "_mm256_wb_ps(a)"))


def r33_pos(t, rw, js):
    c = code_only(t)
    return (sorted(js["xc"]["r33_dropped"]) == ["_mm256_loadu_ps", "_mm256_storeu_ps", "_mm256_wa_ps", "_mm256_wb_ps"] and
            sorted(e["function"] for e in ev(rw, "R33")) == ["_mm256_loadu_ps", "_mm256_storeu_ps", "_mm256_wa_ps", "_mm256_wb_ps", "_mm256_wb_ps"] and
            [e["function"] for e in ev(rw, "R20")] == ["w_helper"] and
            "always_inline" not in c and "w_helper" not in c and "r.s0" not in c and
            "qcpo__mm256_loadu_ps(&a, in);" in c and "qcpo__mm256_wb_ps(&qcpv_t1, &a);" in c and
            "qcpo__mm256_storeu_ps(out, &a);" in c and "qcpo__mm256_wa_ps" not in c)


case("R33 positive (x86 --preprocessed): in-unit always_inline intrinsic wrappers (a prototype, a wrapper calling another, a helper used only by "
     "a wrapper, bodies the other rules could not handle) are deleted after the redirect; the helper goes by the second R20 pass",
     R33_POS, "ok", r33_pos, pre=False, extra=PP)
case("R33 positive: `static` + always_inline without `inline` is dropped (internal linkage suffices)",
     R33_HEAD + R33_W.replace("static inline ", "static ") + R33_K, "ok",
     lambda t, rw, js: "_mm256_wa_ps" in js["xc"]["r33_dropped"] and "_mm256_wa_ps(__m256" not in code_only(t) and "qcpo__mm256_wa_ps(&" in t, pre=False, extra=PP)
case("R33 positive: `inline` without `static` (a C99 inline definition, no external definition) is dropped",
     R33_HEAD + R33_W.replace("static inline ", "inline ") + R33_K, "ok",
     lambda t, rw, js: "_mm256_wa_ps" in js["xc"]["r33_dropped"] and "_mm256_wa_ps(__m256" not in code_only(t) and "qcpo__mm256_wa_ps(&" in t, pre=False, extra=PP)

for _name, _body, _who in [
    ("address taken in the kernel", R33_HEAD + R33_W + "void k(const float* in, float* out) {\n  __m256 (*fp)(__m256) = _mm256_wa_ps;\n"
     "  __m256 a = _mm256_loadu_ps(in);\n  a = fp(a);\n  _mm256_storeu_ps(out, a);\n}\n", "FunctionDecl k"),
    ("address stored in a file-scope initialiser", R33_HEAD + R33_W + "__m256 (*fp)(__m256) = _mm256_wa_ps;\n" + R33_K, "VarDecl fp"),
    ("address taken in another (kept) wrapper that the kernel calls", R33_HEAD + R33_W + _AI +
     "__m256 _mm256_wb_ps(__m256 a) { __m256 (*f)(__m256) = _mm256_wa_ps; return f(a); }\n" + R33_K.replace("_mm256_wa_ps(a)", "_mm256_wb_ps(a)"),
     "FunctionDecl _mm256_wb_ps"),
]:
    case("R33 rejected: " + _name, _body, "reject:R33", pre=False, extra=PP)

case("R33 negative control: a wrapper not marked always_inline is kept (and converted by R24)",
     R33_HEAD + R33_W.replace("__attribute__((always_inline)) ", "") + R33_K, "ok",
     lambda t, rw, js: "_mm256_wa_ps" not in js["xc"].get("r33_dropped", []) and
     "void _mm256_wa_ps(__m256 *qcp_r, const __m256 *qcpp_a)" in t and
     {e["function"] for e in ev(rw, "R24")} == {"_mm256_wa_ps"} and "qcpo__mm256_wa_ps" not in t, pre=False, extra=PP)
case("R33 negative control: a wrapper carrying `used` is kept",
     R33_HEAD + R33_W.replace("__m256 _mm256_wa_ps", "__attribute__((used)) __m256 _mm256_wa_ps") + R33_K, "ok",
     lambda t, rw, js: "_mm256_wa_ps" not in js["xc"].get("r33_dropped", []) and
     "void _mm256_wa_ps(__m256 *qcp_r, const __m256 *qcpp_a)" in t and "qcpo__mm256_wa_ps" not in t, pre=False, extra=PP)
case("R33 negative control: a wrapper with external linkage and no `inline` is kept (and R24 rejects its by-value vector signature)",
     R33_HEAD + R33_W.replace("static inline ", "") + R33_K, "reject:R24", pre=False, extra=PP)
case("R33 negative control: the entry function is never dropped",
     R33_HEAD + R33_W + R33_K, "ok",
     lambda t, rw, js: "_mm256_wa_ps" not in js["xc"].get("r33_dropped", []) and "void _mm256_wa_ps(__m256 *qcp_r" in t and "void k(" not in t,
     pre=False, extra=PP + ["--entry", "_mm256_wa_ps"])
case("R33 negative control: a function outside the intrinsic vocabulary is untouched (a scalar one, and an always_inline static one with a "
     "by-value vector signature, which R24 converts as before)",
     R33_HEAD + R33_W + _AI + "float sc_add(float x, float y) { return x + y; }\n" + _AI + "__m256 my_vid(__m256 a) { return a; }\n" +
     R33_K.replace("  _mm256_storeu_ps(out, a);", "  a = my_vid(a);\n  _mm256_storeu_ps(out, a);\n  out[1] = sc_add(in[0], in[1]);"), "ok",
     lambda t, rw, js: "sc_add" not in js["xc"]["r33_dropped"] and "my_vid" not in js["xc"]["r33_dropped"] and
     "float sc_add(float x, float y)" in t and "sc_add(in[0], in[1])" in t and "void my_vid(__m256 *qcp_r, const __m256 *qcpp_a)" in t and
     "qcpo_my_vid" not in t, pre=False, extra=PP)

case("R33 negative control: a wrapper with a scalar-only signature is kept (X-C does not redirect its calls, so dropping it would leave a dangling call)",
     R33_HEAD + R33_W + _AI + "int _mm_sc_x(int a) { return a + 1; }\n" +
     R33_K.replace("  _mm256_storeu_ps(out, a);", "  _mm256_storeu_ps(out, a);\n  out[1] = (float)_mm_sc_x((int)in[1]);"), "ok",
     lambda t, rw, js: "_mm_sc_x" not in js["xc"]["r33_dropped"] and "int _mm_sc_x(int a)" in t and "_mm_sc_x((int)in[1])" in t,
     pre=False, extra=PP)

_c33 = json.loads((HERE / "config.json").read_text())
_c33["isa"]["x86"]["enable_r33"] = False
R33_OFF_CFG = _xc_dir / "r33-off.json"
R33_OFF_CFG.write_text(json.dumps(_c33, indent=1))
case("R33 off (config): the wrappers are not dropped; they are kept and converted by R24, the output has no R33 events",
     R33_HEAD + R33_W + R33_K, "ok",
     lambda t, rw, js: not ev(rw, "R33") and "r33_dropped" not in js["xc"] and "void _mm256_wa_ps(__m256 *qcp_r" in t and
     "void _mm256_loadu_ps(__m256 *qcp_r" in t, pre=False, extra=PP + ["--config", str(R33_OFF_CFG)])
_c33 = json.loads((HERE / "config.json").read_text())
_c33["isa"]["x86"]["enable_xc"] = False
R33_NOXC_CFG = _xc_dir / "r33-noxc.json"
R33_NOXC_CFG.write_text(json.dumps(_c33, indent=1))
case("R33 inert when enable_xc is off (the wrappers are neither redirected nor dropped; X-C off keeps the original text)",
     R33_HEAD + R33_W + R33_K, "ok", lambda t, rw, js: not ev(rw, "R33") and "xc" not in js and "always_inline" in t and "qcpo_" not in t,
     pre=False, extra=PP + ["--config", str(R33_NOXC_CFG)])
case("R33 not applied without --preprocessed (x86 plain kernel file with the real headers): no R33 events, no dropped wrappers",
     XC_P1b, "ok", lambda t, rw, js: not ev(rw, "R33") and "r33_dropped" not in js["xc"] and "qcpo__mm256_mul_ps(&r, &a, &b);" in t, pre=False)
R33_PLAIN_DEFS = (_AI + "__m256 _mm256_wy_ps(__m256 a) { return a; }\n"
                   + _AI + "__m256 _mm256_wa_ps(__m256 a) { return _mm256_wy_ps(_mm256_wy_ps(a)); }\n")
R33_NEST = (R33_HEAD + _AI + "__m256 _mm256_wy_ps(__m256 a) { return a; }\n"
            + _AI + "__m256 _mm256_wa_ps(__m256 a) { return _mm256_wy_ps(_mm256_wy_ps(a)); }\n" + R33_K)
case("R33 not applied without --preprocessed (wrappers in the main file of a plain run): no R33 events, the other rules still work on the "
     "wrapper bodies (R29 lifts the nested call in _mm256_wa_ps)",
     xfx("  r = _mm256_wa_ps(a);\n  _mm256_storeu_ps(out, r);", main=False, defs=R33_PLAIN_DEFS), "ok",
     lambda t, rw, js: not ev(rw, "R33") and "r33_dropped" not in js["xc"] and "_mm256_wa_ps" in {e["function"] for e in ev(rw, "R29")}, pre=False)
case("R33 inert when enable_xc is off: the other rules still work on the wrapper bodies (R29 lifts the nested call in _mm256_wa_ps)",
     R33_NEST, "ok", lambda t, rw, js: not ev(rw, "R33") and "_mm256_wa_ps" in {e["function"] for e in ev(rw, "R29")},
     pre=False, extra=PP + ["--config", str(R33_NOXC_CFG)])
case("R33 positive: the nested call in a dropped wrapper body is not lifted (the body goes with the wrapper)",
     R33_NEST, "ok", lambda t, rw, js: "_mm256_wa_ps" in js["xc"]["r33_dropped"] and "_mm256_wa_ps" not in {e["function"] for e in ev(rw, "R29")},
     pre=False, extra=PP)

# ---- R20 widening (static + always_inline) ----------------------------------------------------------
case("R20 widening: a `static` always_inline function without `inline` is a candidate and goes when unreferenced; non-static always_inline, "
     "static non-inline without always_inline and a referenced one are kept",
     """/* END-TYPES */
static __attribute__((always_inline)) int dead_ai(void) { return 1; }
static __attribute__((always_inline)) int dead_ai_proto(void);
static __attribute__((always_inline)) int dead_ai_proto(void) { return 2; }
__attribute__((always_inline)) int keep_ext_ai(void) { return 3; }
static int keep_plain(void) { return 4; }
static __attribute__((always_inline)) int keep_used(void) { return 5; }
int user(void) { return keep_used() + keep_plain(); }
""", "ok", lambda t, rw: (
    sorted({e["function"] for e in rw if e["rule"] == "R20"}) == ["dead_ai", "dead_ai_proto"] and
    "dead_ai" not in t and "keep_ext_ai(void) {" in t and "keep_plain(void) {" in t and "keep_used(void) {" in t))

# ---- R31 record check relaxation --------------------------------------------------------------------------------
R31R_POS = [
    ("an unused file-scope record with a vector field (tagged) is accepted", "struct vs { __m256 v; };\n"),
    ("an unused record and its typedef alias are accepted", "typedef struct vs { __m256 v; } vs_t;\n"),
    ("an unused record whose typedef alias has a second alias is accepted", "typedef struct vs { __m256 v; } vs_t;\ntypedef vs_t vs2_t;\n"),
]
for _i, (_name, _defs) in enumerate(R31R_POS):
    case(f"R31 record relaxation positive {_i}: {_name}", xfx("  _mm256_storeu_ps(out, r);", defs=_defs, main=False), "ok",
         lambda t, rw, js: "struct vs" in t and "__m256 v;" in t and bool(ev(rw, "R31")), pre=False)

R31R_NEG = [
    ("an anonymous record with a vector field always counts", "typedef struct { __m256 v; } anon_t;\n", ""),
    ("the tagged record is the type of a local variable of the kernel", "struct vs { __m256 v; };\n", "struct vs sv; (void)sizeof(sv);"),
    ("the record is named through its typedef alias in the kernel", "typedef struct vs { __m256 v; } vs_t;\n", "vs_t sv; (void)sizeof(sv);"),
    ("the record is named through a second alias in the kernel", "typedef struct vs { __m256 v; } vs_t;\ntypedef vs_t vs2_t;\n", "vs2_t sv; (void)sizeof(sv);"),
    ("another record contains it", "struct vs { __m256 v; };\nstruct outer { struct vs in; };\n", ""),
    ("an unused prototype mentions it", "struct vs { __m256 v; };\nvoid usevs(struct vs* p);\n", ""),
    ("a file-scope variable has its type", "struct vs { __m256 v; };\nstatic struct vs gvs;\n", ""),
]
for _i, (_name, _defs, _stmt) in enumerate(R31R_NEG):
    case(f"R31 record relaxation rejected {_i}: {_name}", xfx("  " + _stmt + "\n  _mm256_storeu_ps(out, r);", defs=_defs, main=False),
         "reject:R31", pre=False)
