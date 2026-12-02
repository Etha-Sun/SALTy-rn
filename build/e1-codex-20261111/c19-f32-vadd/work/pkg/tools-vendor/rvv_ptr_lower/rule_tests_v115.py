# v1.15 fixtures: R47 (uninitialised vector locals that are read first). Exec'd by rule_tests.py after rule_tests_v114b.py.
# NEON fixtures use a mini vocabulary (struct vectors, declared-only intrinsics) with the neon-xc config; x86 fixtures use the real immintrin.h.

R47_HEAD = r"""typedef unsigned char uint8_t;
typedef unsigned int uint32_t;
int printf(const char *fmt, ...);
typedef struct { uint8_t b[16]; } uint8x16_t;
typedef struct { uint32_t w[4]; } uint32x4_t;
uint8x16_t vld1q_u8(const uint8_t *p);
void vst1q_u8(uint8_t *p, uint8x16_t v);
uint8x16_t vandq_u8(uint8x16_t a, uint8x16_t b);
uint8x16_t vorrq_u8(uint8x16_t a, uint8x16_t b);
uint32x4_t vld1q_u32(const uint32_t *p);
void vst1q_u32(uint32_t *p, uint32x4_t v);
uint32x4_t vandq_u32(uint32x4_t a, uint32x4_t b);
"""
R47_MAIN = r"""
int main(void) {
  uint8_t in[96], out[96];
  for (int i = 0; i < 96; i++) { in[i] = (uint8_t) ((i * 7 + 3) % 61); out[i] = 0; }
  k(in, out, 5);
  for (int i = 0; i < 96; i++) printf("%02x ", out[i]);
  printf("\n");
  return 0;
}
"""
R47_HOST_COMMON = r"""
#include <string.h>
uint8x16_t vld1q_u8(const uint8_t *p) { uint8x16_t r; memcpy(r.b, p, 16); return r; }
void vst1q_u8(uint8_t *p, uint8x16_t v) { memcpy(p, v.b, 16); }
uint8x16_t vandq_u8(uint8x16_t a, uint8x16_t b) { uint8x16_t r; for (int i = 0; i < 16; i++) r.b[i] = a.b[i] & b.b[i]; return r; }
uint8x16_t vorrq_u8(uint8x16_t a, uint8x16_t b) { uint8x16_t r; for (int i = 0; i < 16; i++) r.b[i] = a.b[i] | b.b[i]; return r; }
uint32x4_t vld1q_u32(const uint32_t *p) { uint32x4_t r; memcpy(r.w, p, 16); return r; }
void vst1q_u32(uint32_t *p, uint32x4_t v) { memcpy(p, v.w, 16); }
uint32x4_t vandq_u32(uint32x4_t a, uint32x4_t b) { uint32x4_t r; for (int i = 0; i < 4; i++) r.w[i] = a.w[i] & b.w[i]; return r; }
"""
R47_HOST_NEW = r"""
void qcpo_vld1q_u8(uint8x16_t *r, const uint8_t *p) { *r = vld1q_u8(p); }
void qcpo_vst1q_u8(uint8_t *p, const uint8x16_t *v) { vst1q_u8(p, *v); }
void qcpo_vandq_u8(uint8x16_t *r, const uint8x16_t *a, const uint8x16_t *b) { *r = vandq_u8(*a, *b); }
void qcpo_vorrq_u8(uint8x16_t *r, const uint8x16_t *a, const uint8x16_t *b) { *r = vorrq_u8(*a, *b); }
void qcpo_vld1q_u32(uint32x4_t *r, const uint32_t *p) { *r = vld1q_u32(p); }
void qcpo_vst1q_u32(uint32_t *p, const uint32x4_t *v) { vst1q_u32(p, *v); }
void qcpo_vandq_u32(uint32x4_t *r, const uint32x4_t *a, const uint32x4_t *b) { *r = vandq_u32(*a, *b); }
void qcp_copy_uint8x16_t(uint8x16_t *d, const uint8x16_t *s) { *d = *s; }
void qcp_copy_uint32x4_t(uint32x4_t *d, const uint32x4_t *s) { *d = *s; }
"""
R47_CFG = HERE / "config-neon-xc.json"
_c47 = json.loads(R47_CFG.read_text())
_c47["isa"]["neon"]["enable_r47"] = False
R47_OFF_CFG = _xc_dir / "neon-r47-off.json"
R47_OFF_CFG.write_text(json.dumps(_c47, indent=1))


def r47_fx(body, head=R47_HEAD, main=R47_MAIN):
    return head + "void k(const uint8_t* in, uint8_t* out, int n) {\n  uint8x16_t z = vld1q_u8(in + 64);\n" + body + "\n}\n" + main


def r47_exec_equal(orig, new, js):
    """-O0 host runs of the original and of the lowered unit (the vindet operation is the generated host macro); the fixtures only read the
    indeterminate vector through `& z` with z = 0, so the observable output does not depend on its value."""
    hdr = L.gen_xc_header(js["xc"]["ops"], js["xc"]["copies"], "neon", js["xc"].get("vindet", ()))
    vind = "\n".join(l for l in hdr.split("\n") if l.startswith("#define qcpo_vindet_"))
    outs = []
    with tempfile.TemporaryDirectory(prefix="r47exec_") as tmp:
        for tag, txt in (("o", orig + R47_HOST_COMMON), ("n", vind + "\n" + new + R47_HOST_COMMON + R47_HOST_NEW)):
            c = Path(tmp) / (tag + ".c")
            c.write_text(txt)
            b = Path(tmp) / (tag + ".exe")
            r = subprocess.run(["gcc", "-O0", "-w", "-o", str(b), str(c)], capture_output=True, text=True)
            if r.returncode:
                return False
            q = subprocess.run([str(b)], capture_output=True, text=True, timeout=60)
            outs.append((q.returncode, q.stdout))
    return outs[0] == outs[1] and len(outs[0][1].split()) == 96


R47_POS = r47_fx(r"""  uint8x16_t zero = vandq_u8(z, vld1q_u8(in + 80));
  uint8x16_t u;
  uint8x16_t w;
  uint8x16_t unused;
  uint8x16_t r0 = vandq_u8(u, zero);
  w = vld1q_u8(in + 16);
  uint8x16_t r1 = vandq_u8(w, z);
  uint8x16_t c = u;
  uint8x16_t r2 = vorrq_u8(r0, vandq_u8(c, zero));
  u = vorrq_u8(u, zero);
  uint32x4_t q;
  uint32x4_t q0 = vld1q_u32((const uint32_t *) in);
  uint32x4_t r3 = vandq_u32(q, q0);
  vst1q_u8(out, r0);
  vst1q_u8(out + 16, r1);
  vst1q_u8(out + 32, r2);
  vst1q_u8(out + 48, u);
  vst1q_u32((uint32_t *) (out + 64), vandq_u32(q0, q0));
  for (int i = 0; i < n; i++) {
    uint8x16_t t;
    uint8x16_t s = vandq_u8(t, zero);
    vst1q_u8(out + 80, s);
  }""")


def r47_pos_check(t, rw, js, outdir):
    c = code_only(t)
    k = c.split("void k(")[1]
    ev47 = ev(rw, "R47")
    hdr = (outdir / "qcp_neon_ptr_ops.h").read_text()
    proto = (outdir / "qcp_neon_ptr_ops.proto.h").read_text()
    vi = {v["name"]: v for v in js["xc"].get("vindet", [])}
    return (
        len(ev47) == 3 and sorted(e["rewritten"].strip() for e in ev47) == ["qcpo_vindet_u32x4(&q);", "qcpo_vindet_u8x16(&t);", "qcpo_vindet_u8x16(&u);"] and
        all(e["original"] == "" and e["rewritten"].startswith("\n") for e in ev47) and
        "uint8x16_t u;\n  qcpo_vindet_u8x16(&u);\n  uint8x16_t w;" in k and
        "uint32x4_t q;\n  qcpo_vindet_u32x4(&q);\n  uint32x4_t q0;" in k and
        "uint8x16_t t;\n    qcpo_vindet_u8x16(&t);\n    uint8x16_t s;" in k and
        "uint8x16_t w;\n  uint8x16_t unused;" in k and "(&w)" not in k and "vindet_u8x16(&unused)" not in k and "vindet_u8x16(&w)" not in k and
        "uint8x16_t c;\n  qcp_copy_uint8x16_t(&c, &u);" in k and
        "qcpo_vandq_u8(&r0, &u, &zero);" in k and "qcpo_vandq_u32(&r3, &q, &q0);" in k and
        sorted(vi) == ["qcpo_vindet_u32x4", "qcpo_vindet_u8x16"] and vi["qcpo_vindet_u8x16"]["sites"] == 2 and vi["qcpo_vindet_u32x4"]["sites"] == 1 and
        vi["qcpo_vindet_u8x16"]["require"] == "UCharArray::undef_full(qcp_r->s, 16)" and
        vi["qcpo_vindet_u8x16"]["ensure"] == "exists (V : list Z), Zlength(V) == 16 && UCharArray::full(qcp_r@pre->s, 16, V)" and
        vi["qcpo_vindet_u32x4"]["require"] == "UIntArray::undef_full(qcp_r->s, 4)" and
        vi["qcpo_vindet_u32x4"]["ensure"] == "exists (V : list Z), Zlength(V) == 4 && UIntArray::full(qcp_r@pre->s, 4, V)" and
        "#define qcpo_vindet_u8x16(r) ((void)(r))" in hdr and "#define qcpo_vindet_u32x4(r) ((void)(r))" in hdr and
        "void qcpo_vindet_u8x16(uint8x16_t *qcp_r);" in proto and "void qcpo_vindet_u32x4(uint32x4_t *qcp_r);" in proto and
        "Require UCharArray::undef_full(qcp_r->s, 16)" in proto and "modelling assumption, not an equivalence" in proto and
        r47_exec_equal(R47_POS, t, js))


case("R47 positive (neon, X-C on): uninitialised vector locals whose first reference is a read (call argument, copy source, loop-body local, uint32x4_t) get "
     "`qcpo_vindet_<elem><lanes>(&v);` right after the declaration; a local written first, an unused one and one read after a write are untouched; the "
     "prototype/host macro/contract text and the lowering.json record are generated; host run equal to the original",
     R47_POS, "ok", r47_pos_check, isa="neon", extra=["--config", str(R47_CFG)])

R47_SELF = r47_fx(r"""  uint8x16_t zero = vandq_u8(z, vld1q_u8(in + 80));
  uint8x16_t u;
  u = vandq_u8(u, zero);
  vst1q_u8(out, u);""")
case("R47 positive (neon, X-C on): `u = f(u, ..)` as the first statement mentioning u: the right-hand side is evaluated first, so the first reference is a read "
     "(one event; R31 still uses a temporary because the call mentions u)",
     R47_SELF, "ok",
     lambda t, rw, js, outdir: len(ev(rw, "R47")) == 1 and "uint8x16_t u;\n  qcpo_vindet_u8x16(&u);\n  {" in code_only(t) and r47_exec_equal(R47_SELF, t, js),
     isa="neon", extra=["--config", str(R47_CFG)])

R47_WRITE_FIRST = r47_fx(r"""  uint8x16_t u;
  uint8x16_t v;
  u = vld1q_u8(in);
  vst1q_u8(out, vandq_u8(u, z));
  if (n) { v = vld1q_u8(in + 16); }
  vst1q_u8(out + 16, vandq_u8(v, z));""")
case("R47 not applied (neon): a local whose first reference is a write is not an R47 variable, even when the write is conditional and a later read may see an "
     "unwritten value (R47 does no definite-assignment analysis; documented limit): no event, no rejection",
     R47_WRITE_FIRST, "ok", lambda t, rw: not ev(rw, "R47") and "vindet" not in t, isa="neon", extra=["--config", str(R47_CFG)])

case("R47 control (neon): with enable_r47 = false the same unit is lowered without any R47 event or vindet call",
     R47_POS, "ok", lambda t, rw, js: not ev(rw, "R47") and "vindet" not in t and "vindet" not in json.dumps(js["xc"]), isa="neon", extra=["--config", str(R47_OFF_CFG)])

R47_NEG = [
    ("the address of the variable is taken after the first read", "uint8x16_t u; uint8x16_t r = vandq_u8(u, z); uint8x16_t *p = &u; vst1q_u8(out, r); vst1q_u8(out + 16, *p);"),
    ("the first read is inside an if body (it may follow a write on another path)", "uint8x16_t u; if (n) { uint8x16_t r = vandq_u8(u, z); vst1q_u8(out, r); }"),
    ("the first read is inside a for loop (a later iteration may see the write below)", "uint8x16_t u; for (int i = 0; i < n; i++) { uint8x16_t r = vandq_u8(u, z); u = vld1q_u8(in + i); vst1q_u8(out, r); }"),
    ("the first read is under ?:", "uint8x16_t u; uint8x16_t r; r = n ? vandq_u8(u, z) : z; vst1q_u8(out, r);"),
    ("the first read is inside a nested block", "uint8x16_t u; { uint8x16_t r = vandq_u8(u, z); vst1q_u8(out, r); }"),
    ("the variable is also used with sizeof", "uint8x16_t u; uint8x16_t r = vandq_u8(u, z); vst1q_u8(out, r); out[16] = (uint8_t) sizeof(u);"),
    ("the first read is inside a macro body", "uint8x16_t u;\n#define RDU(b) vandq_u8(u, b)\n  uint8x16_t r = RDU(z);\n  vst1q_u8(out, r);"),
    ("the first read is under the comma operator (not a call argument, initialiser or assignment source)", "uint8x16_t u; uint8x16_t r = (vst1q_u8(out, z), u); vst1q_u8(out + 16, r);"),
]
for _i, (_n, _s) in enumerate(R47_NEG):
    case(f"R47 rejected {_i:02d} (neon): {_n}", r47_fx("  " + _s, main=""), "reject:R47", isa="neon", extra=["--config", str(R47_CFG)])
case("R47 rejected 08 (neon): the name qcpo_vindet_u8x16 is already used in the unit",
     r47_fx("  uint8x16_t u; uint8x16_t r = vandq_u8(u, z); vst1q_u8(out, r);", head=R47_HEAD + "int qcpo_vindet_u8x16;\n", main=""),
     "reject:R47", isa="neon", extra=["--config", str(R47_CFG)])
case("R47 rejected 09 (neon): a vector type without a lane type (float16x8_t has no vindet operation)",
     R47_HEAD.replace("typedef struct { uint32_t w[4]; } uint32x4_t;", "typedef struct { uint32_t w[4]; } uint32x4_t;\ntypedef struct { uint8_t b[16]; } float16x8_t;\nfloat16x8_t vandq_f16(float16x8_t a, float16x8_t b);\n") +
     "void k(const uint8_t* in, uint8_t* out, int n) {\n  float16x8_t u; float16x8_t r = vandq_f16(u, u);\n}\n",
     "reject:R47", isa="neon", extra=["--config", str(R47_CFG)])

# ---- x86 (real immintrin.h) ---------------------------------------------------------------------
R47_X86_BODY = r"""  __m256 z = _mm256_setzero_ps();
  __m256 u;
  __m256 r47 = _mm256_and_ps(u, z);
  __m128d d;
  __m128d e = _mm_and_pd(d, _mm_setzero_pd());
  __m256d g;
  __m256d h = _mm256_and_pd(g, _mm256_setzero_pd());
  __m128 f;
  __m128 f2 = _mm_and_ps(f, _mm_setzero_ps());
  _mm256_storeu_ps(out, r47);
  _mm_storeu_pd((double *) (out + 8), e);
  _mm256_storeu_pd((double *) (out + 12), h);
  _mm_storeu_ps(out + 20, f2);"""


def r47_x86_exec(orig, new, js):
    """Host gcc (AVX2) run of the original and of the lowered unit compiled against the generated host header (which now carries the vindet macros);
    the fixture only reads the indeterminate registers through `& 0`."""
    hdr = L.gen_xc_header(js["xc"]["ops"], js["xc"]["copies"], "x86", js["xc"].get("vindet", ()))
    outs = []
    with tempfile.TemporaryDirectory(prefix="r47x86_") as tmp:
        for tag, txt in (("o", orig), ("n", hdr + new)):
            c = Path(tmp) / (tag + ".c")
            c.write_text(txt)
            b = Path(tmp) / (tag + ".exe")
            r = subprocess.run(["gcc", "-O0", "-mavx2", "-mfma", "-w", "-DQCP_XC_ALIASCHECK" if tag == "n" else "-DNOALIAS", "-o", str(b), str(c)], capture_output=True, text=True)
            if r.returncode:
                return False
            q = subprocess.run([str(b)], capture_output=True, text=True)
            outs.append((q.returncode, q.stdout))
    return outs[0] == outs[1] and outs[0][1].strip() != ""


def r47_x86_check(t, rw, js, outdir):
    k = k_text(t)
    vi = {v["name"]: v for v in js["xc"].get("vindet", [])}
    hdr = (outdir / "qcp_x86_ptr_ops.h").read_text()
    return (len(ev(rw, "R47")) == 4 and
            "__m256 u;\n  qcpo_vindet_f32x8(&u);" in k and "__m128d d;\n  qcpo_vindet_f64x2(&d);" in k and "__m256d g;\n  qcpo_vindet_f64x4(&g);" in k and "__m128 f;\n  qcpo_vindet_f32x4(&f);" in k and
            sorted(vi) == ["qcpo_vindet_f32x4", "qcpo_vindet_f32x8", "qcpo_vindet_f64x2", "qcpo_vindet_f64x4"] and
            vi["qcpo_vindet_f32x8"]["require"] == "UIntArray::undef_full(qcp_r->s, 8)" and
            vi["qcpo_vindet_f32x4"]["require"] == "UIntArray::undef_full(qcp_r->s, 4)" and
            vi["qcpo_vindet_f64x2"]["require"] == "UInt64Array::undef_full(qcp_r->s, 2)" and
            vi["qcpo_vindet_f64x4"]["ensure"] == "exists (V : list Z), Zlength(V) == 4 && UInt64Array::full(qcp_r@pre->s, 4, V)" and
            "#define qcpo_vindet_f64x4(r) ((void)(r))" in hdr and
            r47_x86_exec(R47_X86_SRC, t, js))


R47_X86_SRC = xfx(R47_X86_BODY)
case("R47 positive (x86): __m256/__m128 read first -> f32x8/f32x4 (bit lanes, UIntArray), __m128d/__m256d -> f64x2/f64x4 (UInt64Array); host run (AVX2) equal",
     R47_X86_SRC, "ok", r47_x86_check, pre=False)
case("R47 rejected 10 (x86): an integer register __m128i has no lane type in its C type",
     xfx("  __m128i u;\n  __m128i r47 = _mm_and_si128(u, _mm_setzero_si128());\n  _mm_storeu_si128((__m128i *) out, r47);"), "reject:R47", pre=False)

R47_SCALAR = r47_fx(r"""  int s;
  uint8x16_t v = vld1q_u8(in);
  out[15] = (uint8_t) (s & 0);
  vst1q_u8(out, vandq_u8(v, z));""")
case("R47 not applied (neon): a scalar local that is read before it is written is not a vector variable (no event, no rejection)",
     R47_SCALAR, "ok", lambda t, rw: not ev(rw, "R47") and "vindet" not in t and "int s;" in t, isa="neon", extra=["--config", str(R47_CFG)])
case("R47 not applied (neon): an initialised vector local whose address is taken is left to X-C (rejected by R31, not by R47)",
     r47_fx("  uint8x16_t v = vld1q_u8(in);\n  vst1q_u8(out, vandq_u8(v, z));\n  uint8x16_t *p = &v;\n  vst1q_u8(out + 16, vandq_u8(*p, z));", main=""), "reject:R31", isa="neon", extra=["--config", str(R47_CFG)])
