# v1.12 fixtures: X-C for NEON on shim-style preprocessed units (struct vector types, declared-only intrinsics), R38 (stale by-value
# prototypes), the pointer-form exemption (xc_ptrform), pure_extra (`__assert_fail`). Exec'd by rule_tests.py after rule_tests_v111d.py;
# uses `case`, `ev`, `code_only`, `Path`, `re`, `json`, `subprocess`, `tempfile`, `HERE`, `L`, `_xc_dir`.

_cn = json.loads((HERE / "config.json").read_text())
_cn["isa"]["neon"]["enable_xc"] = True
_cn["isa"]["neon"]["enable_r21"] = True
NX_CFG = _xc_dir / "neon-xc-r21.json"
NX_CFG.write_text(json.dumps(_cn, indent=1))
NX = ["--config", str(NX_CFG)]

_c0 = json.loads((HERE / "config.json").read_text())
_c0["isa"]["neon"]["enable_xc"] = True
_c0["isa"]["neon"]["enable_r21"] = True
_c0["isa"]["neon"]["xc_ptrform"] = False
NX_NOPF_CFG = _xc_dir / "neon-xc-noptrform.json"
NX_NOPF_CFG.write_text(json.dumps(_c0, indent=1))

_c1 = json.loads((HERE / "config.json").read_text())
_c1["isa"]["neon"]["enable_xc"] = True
_c1["isa"]["neon"]["enable_r21"] = True
_c1["isa"]["neon"]["pure_extra"] = []
NX_NOPE_CFG = _xc_dir / "neon-xc-nopureextra.json"
NX_NOPE_CFG.write_text(json.dumps(_c1, indent=1))
_c2 = json.loads((HERE / "config.json").read_text())
_c2["isa"]["neon"]["enable_xc"] = True
_c2["isa"]["neon"]["enable_r21"] = True
_c2["isa"]["neon"]["pure_extra"] = ["probe_ok"]
NX_PEX_CFG = _xc_dir / "neon-xc-pureextra-probe.json"
NX_PEX_CFG.write_text(json.dumps(_c2, indent=1))

NXH = r"""typedef unsigned long size_t;
typedef struct { float s0, s1, s2, s3; } float32x4_t;
typedef float32x4_t xnn_simd_f32_t;
float32x4_t vaddq_f32(float32x4_t a, float32x4_t b)
/*@ Require 0 == 0 && emp
    Ensure emp */;
float32x4_t vmulq_f32(float32x4_t a, float32x4_t b);
float32x4_t vld1q_f32(const float *p);
void vst1q_f32(float *p, float32x4_t v);
void qcp_vst1q_f32(float *p, const float32x4_t *v);
void __assert_fail(const char *assertion, const char *file, unsigned int line, const char *function);
"""
NXD = r"""
/* HOST-BEGIN */
float32x4_t vaddq_f32(float32x4_t a, float32x4_t b) { float32x4_t r = {a.s0 + b.s0, a.s1 + b.s1, a.s2 + b.s2, a.s3 + b.s3}; return r; }
float32x4_t vmulq_f32(float32x4_t a, float32x4_t b) { float32x4_t r = {a.s0 * b.s0, a.s1 * b.s1, a.s2 * b.s2, a.s3 * b.s3}; return r; }
float32x4_t vld1q_f32(const float *p) { float32x4_t r = {p[0], p[1], p[2], p[3]}; return r; }
void vst1q_f32(float *p, float32x4_t v) { p[0] = v.s0; p[1] = v.s1; p[2] = v.s2; p[3] = v.s3; }
void qcp_vst1q_f32(float *p, const float32x4_t *v) { p[0] = v->s0; p[1] = v->s1; p[2] = v->s2; p[3] = v->s3; }
void __assert_fail(const char *a, const char *f, unsigned int l, const char *fn) { __builtin_trap(); }
void probe_ok(void) { __builtin_trap(); }
void qcpo_vaddq_f32(float32x4_t *r, const float32x4_t *a, const float32x4_t *b) { *r = vaddq_f32(*a, *b); }
void qcpo_vmulq_f32(float32x4_t *r, const float32x4_t *a, const float32x4_t *b) { *r = vmulq_f32(*a, *b); }
void qcpo_vld1q_f32(float32x4_t *r, const float *p) { *r = vld1q_f32(p); }
void qcpo_vst1q_f32(float *p, const float32x4_t *v) { vst1q_f32(p, *v); }
void qcp_copy_float32x4_t(float32x4_t *d, const float32x4_t *s) { *d = *s; }
#include <stdio.h>
#include <string.h>
int main(void) {
  float in[40], out[40];
  for (int i = 0; i < 40; i++) { in[i] = (float)(i * 3 - 20) * 0.37f; out[i] = 0; }
  k(in, out, 5);
  for (int i = 0; i < 40; i++) { unsigned u; memcpy(&u, out + i, 4); printf("%08x ", u); }
  printf("\n");
  return 0;
}
"""


def nx_exec_equal(orig, new):
    """Host gcc: the original and the lowered unit run against struct-based definitions of the declared-only operations
    (qcpo_* defined through them); same stdout, non-empty."""
    outs = []
    with tempfile.TemporaryDirectory(prefix="nxexec_") as tmp:
        for tag, txt in (("o", orig), ("n", new)):
            c = Path(tmp) / (tag + ".c")
            c.write_text(txt.replace("/* HOST-BEGIN */", "") + NXD if "/* HOST-BEGIN */" not in txt else txt)
            b = Path(tmp) / (tag + ".exe")
            r = subprocess.run(["gcc", "-O1", "-w", "-Wno-error=implicit-function-declaration", "-ffp-contract=off", "-o", str(b), str(c)], capture_output=True, text=True)
            if r.returncode:
                return False
            q = subprocess.run([str(b)], capture_output=True, text=True, timeout=60)
            outs.append((q.returncode, q.stdout))
    return outs[0] == outs[1] and outs[0][1].strip() != ""


def nxfx(body, defs="", head=NXH):
    return head + defs + "void k(const float* in, float* out, int n) {\n  xnn_simd_f32_t a = vld1q_f32(in);\n  xnn_simd_f32_t b = vld1q_f32(in + 4);\n  float32x4_t r = a;\n" + body + "\n}\n"


NX_HELP = r"""static inline xnn_simd_f32_t fma_like(xnn_simd_f32_t x, xnn_simd_f32_t y) { return vaddq_f32(vmulq_f32(x, y), x); }
static inline xnn_simd_f32_t chk(xnn_simd_f32_t x) { if (!(1)) __assert_fail("1", "f.c", 1, "chk"); return x; }
static inline void twice(float *p, xnn_simd_f32_t x) { vst1q_f32(p, x); vst1q_f32(p + 4, x); }
"""
NX_P1 = nxfx(r"""  r = fma_like(a, b);
  qcp_vst1q_f32(out, &r);
  r = vaddq_f32(chk(a), vmulq_f32(r, r));
  vst1q_f32(out + 8, r);
  twice(out + 16, vaddq_f32(a, a));
  xnn_simd_f32_t c = r;
  qcp_vst1q_f32(out + 24, &c);""", defs=NX_HELP)


def nx_k(t):
    return code_only(t[t.index("void k("):])


def nx_p1(t, rw, js):
    k = nx_k(t)
    c = code_only(t)
    return (re.search(r"xnn_simd_f32_t a;\s*qcpo_vld1q_f32\(&a, in\);", k) and
            re.search(r"qcp_vst1q_f32\(out, &r\);", k) and
            re.search(r"qcpo_vst1q_f32\(out \+ 8, &r\);", k) and
            re.search(r"qcp_copy_float32x4_t\(&c, &r\);", k) and
            "void fma_like(xnn_simd_f32_t *qcp_r, const xnn_simd_f32_t *qcpp_x, const xnn_simd_f32_t *qcpp_y)" in c and
            "void twice(float *p, const xnn_simd_f32_t *qcpp_x)" in c and
            "void chk(xnn_simd_f32_t *qcp_r, const xnn_simd_f32_t *qcpp_x)" in c and
            len(ev(rw, "R24")) >= 3 and len(ev(rw, "R31")) >= 6 and
            js["xc"]["copies"] == ["float32x4_t"] and
            not re.search(r"\b(?:vaddq_f32|vmulq_f32|vld1q_f32)\(", c) and
            nx_exec_equal(NX_P1, t))


case("X-C positive (neon, shim-style unit): typedef'd vector type (xnn_simd_f32_t) matched through desugaring, R24 helpers with by-value parameters, "
     "pointer-form `qcp_vst1q_f32(p, &v)` kept, by-value store `vst1q_f32` redirected, __assert_fail helper lifted, R21 copies; host gcc equal",
     NX_P1, "ok", nx_p1, isa="neon", extra=NX)

NX_STALE = nxfx(r"""  r = vaddq_f32(a, b);
  qcp_vst1q_f32(out, &r);""", defs="float32x4_t vsubq_f32(float32x4_t a, float32x4_t b);\nvoid vst1q_lane_f32(float *p, float32x4_t v)\n/*@ Require 1 == 1 && emp Ensure emp */;\n")
case("R38 (neon X-C): by-value prototypes of declared-only intrinsics that are unreferenced after X-C are deleted with their contract comments "
     "(vaddq_f32, vld1q_f32 referenced then redirected: all by-value prototypes go; the pointer-form qcp_vst1q_f32 stays)",
     NX_STALE, "ok",
     lambda t, rw, js: (len(ev(rw, "R38")) >= 4 and "vsubq_f32" not in t and "vst1q_lane_f32" not in t and "float32x4_t vaddq_f32" not in t and
                        "vld1q_f32(const" not in t and "void qcp_vst1q_f32(float *p, const float32x4_t *v);" in code_only(t) and
                        "/*@ Require 0 == 0 && emp" not in t and "/*@ Require 1 == 1" not in t),
     isa="neon", extra=NX)

NX_KEEPPROTO = nxfx(r"""  r = vaddq_f32(a, b);
  qcp_vst1q_f32(out, &r);""", defs="float32x4_t unrelated_vec_fn(float32x4_t a);\n")
case("R38 negative control (neon X-C): a by-value prototype whose name is neither a pure nor a heap-write intrinsic is not deleted, "
     "so the X-C post-check rejects the unit (nothing is silently dropped)", NX_KEEPPROTO, "reject:INTERNAL", isa="neon", extra=NX)

# ---- pointer-form exemption (xc_ptrform) --------------------------------------------------
NX_PF_BODY = "  r = vaddq_f32(a, b);\n  %s\n"
NX_PF = [
    ("callee name outside heap_write_regex", "void stash_vec(float *p, const float32x4_t *v);\n", "stash_vec(out, &r);"),
    ("callee parameter is not `const T *`", "void qcp_vst1q_g(float *p, float32x4_t *v);\n", "qcp_vst1q_g(out, &r);"),
    ("callee is defined in the unit (not declared-only)", "void qcp_vst1q_h(float *p, const float32x4_t *v) { p[0] = v->s0; }\n", "qcp_vst1q_h(out, &r);"),
    ("address taken into a pointer variable", "", "const float32x4_t *pv = &r; qcp_vst1q_f32(out, pv);"),
    ("address of the vector passed to a pure intrinsic prototype", "float32x4_t vcvtq_f32(const float32x4_t *v);\n", "r = vcvtq_f32(&r);"),
]
for _i, (_nm, _defs, _st) in enumerate(NX_PF):
    case(f"X-C pointer-form exemption rejected (neon) {_i:02d}: {_nm}", nxfx(NX_PF_BODY % _st, defs=_defs), "reject:R31", isa="neon", extra=NX)

case("X-C pointer-form exemption off (config xc_ptrform=false): `qcp_vst1q_f32(out, &r)` is an escaping address and is rejected",
     NX_P1, "reject:R31", isa="neon", extra=["--config", str(NX_NOPF_CFG)])

# ---- pure_extra ----------------------------------------------------------------------------
NX_PE_DEFS = "void probe_ok(void);\nstatic inline xnn_simd_f32_t chkp(xnn_simd_f32_t x) { if (!(1)) probe_ok(); return x; }\n"
NX_PE = nxfx("  r = vaddq_f32(chkp(a), b);\n  qcp_vst1q_f32(out, &r);", defs=NX_PE_DEFS)
# v1.13: __assert_fail is pure by G1, so the pure_extra mechanism is exercised with a non-assert callee `probe_ok`
case("pure_extra positive (neon): a helper whose body calls the declared-only, listed `probe_ok` is pure, so its nested call is lifted (R29) and the unit lowers",
     NX_PE, "ok", lambda t, rw, js: nx_exec_equal(NX_PE, t) and ev(rw, "R29"), isa="neon", extra=["--config", str(NX_PEX_CFG)])
case("pure_extra negative control (neon): with pure_extra empty the same unit is rejected (R29), `probe_ok` is then an unknown impure call",
     NX_PE, "reject:R29", isa="neon", extra=["--config", str(NX_NOPE_CFG)])
NX_PE2 = nxfx("  r = vaddq_f32(chk2(a), b);\n  qcp_vst1q_f32(out, &r);",
              defs="void other_fail(void);\nstatic inline xnn_simd_f32_t chk2(xnn_simd_f32_t x) { if (!(1)) other_fail(); return x; }\n")
case("pure_extra negative control (neon): a declared-only callee that is not listed is still impure (R29 rejects)", NX_PE2, "reject:R29", isa="neon", extra=NX)

# ---- default off / unchanged behaviour ------------------------------------------------------
case("X-C off by default (neon): the unit is not lowered to out-parameters (no qcpo_, no xc record)",
     NX_P1, "ok", lambda t, rw, js: "xc" not in js and "qcpo_" not in t and not ev(rw, "R31"), isa="neon")
case("X-C on (neon) is a config switch only: `enable_xc` without R21 rejects a vector variable used twice as an operand (R21 is required)",
     nxfx("  r = vaddq_f32(a, a);\n  qcp_vst1q_f32(out, &r);"), "reject:R31", isa="neon",
     extra=["--config", str(XC_NEON_CFG)])
