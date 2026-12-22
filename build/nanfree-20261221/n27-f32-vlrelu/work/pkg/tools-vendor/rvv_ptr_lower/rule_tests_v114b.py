# v1.14 fixtures, part 2: R44 (NEON tuple locals) and R43 (float literal normalisation). Exec'd by rule_tests.py after rule_tests_v114.py.

# ---- R44 ---------------------------------------------------------------------------------------
R44_HEAD = r"""typedef unsigned char uint8_t;
int printf(const char *fmt, ...);
typedef unsigned long size_t;
typedef struct { uint8_t b[16]; } uint8x16_t;
typedef struct uint8x16x4_t { uint8x16_t val[4]; } uint8x16x4_t;
typedef struct uint8x16x2_t { uint8x16_t val[2]; } uint8x16x2_t;
uint8x16_t vld1q_u8(const uint8_t *p);
void vst1q_u8(uint8_t *p, uint8x16_t v);
uint8x16x2_t vld2q_u8(const uint8_t *p);
uint8x16_t vqtbl4q_u8(uint8x16x4_t t, uint8x16_t idx);
uint8x16_t vqtbl2q_u8(uint8x16x2_t t, uint8x16_t idx);
uint8x16_t vqtbx4q_u8(uint8x16_t a, uint8x16x4_t t, uint8x16_t idx);
void use4(uint8x16x4_t t);
"""
R44_MAIN = r"""
int main(void) {
  uint8_t in[96], out[96];
  for (int i = 0; i < 96; i++) { in[i] = (uint8_t) ((i * 7 + 3) % 61); out[i] = 0; }
  k(in, out, 5);
  for (int i = 0; i < 96; i++) printf("%02x ", out[i]);
  printf("\n");
  return 0;
}
"""
R44_HOST_COMMON = r"""
#include <string.h>
uint8x16_t vld1q_u8(const uint8_t *p) { uint8x16_t r; memcpy(r.b, p, 16); return r; }
void vst1q_u8(uint8_t *p, uint8x16_t v) { memcpy(p, v.b, 16); }
uint8x16x2_t vld2q_u8(const uint8_t *p) { uint8x16x2_t r; memcpy(r.val[0].b, p, 16); memcpy(r.val[1].b, p + 16, 16); return r; }
void use4(uint8x16x4_t t) { (void) t; }
static uint8x16_t tbl_n(const uint8x16_t *t, int n, const uint8x16_t *a, uint8x16_t idx) {
  uint8x16_t r;
  for (int i = 0; i < 16; i++) r.b[i] = idx.b[i] < 16 * n ? t[idx.b[i] / 16].b[idx.b[i] % 16] : (a ? a->b[i] : 0);
  return r;
}
"""
R44_HOST_ORIG = R44_HOST_COMMON + r"""
uint8x16_t vqtbl4q_u8(uint8x16x4_t t, uint8x16_t idx) { return tbl_n(t.val, 4, 0, idx); }
uint8x16_t vqtbl2q_u8(uint8x16x2_t t, uint8x16_t idx) { return tbl_n(t.val, 2, 0, idx); }
uint8x16_t vqtbx4q_u8(uint8x16_t a, uint8x16x4_t t, uint8x16_t idx) { return tbl_n(t.val, 4, &a, idx); }
"""
R44_HOST_NEW = R44_HOST_COMMON + r"""
uint8x16_t vqtbl4q_u8(uint8x16_t t_0, uint8x16_t t_1, uint8x16_t t_2, uint8x16_t t_3, uint8x16_t idx) { uint8x16_t t[4] = {t_0, t_1, t_2, t_3}; return tbl_n(t, 4, 0, idx); }
uint8x16_t vqtbl2q_u8(uint8x16_t t_0, uint8x16_t t_1, uint8x16_t idx) { uint8x16_t t[2] = {t_0, t_1}; return tbl_n(t, 2, 0, idx); }
uint8x16_t vqtbx4q_u8(uint8x16_t a, uint8x16_t t_0, uint8x16_t t_1, uint8x16_t t_2, uint8x16_t t_3, uint8x16_t idx) { uint8x16_t t[4] = {t_0, t_1, t_2, t_3}; return tbl_n(t, 4, &a, idx); }
"""
R44_BODY = r"""void k(const uint8_t* in, uint8_t* out, int n) {
  uint8x16x4_t v;
  uint8x16x2_t w;
  v.val[0] = vld1q_u8(in);
  v.val[1] = vld1q_u8(in + 16);
  v.val[2] = vld1q_u8(in + 32);
  w.val[0] = v.val[2];
  w.val[1] = vld1q_u8(in + 8);
  uint8x16_t idx = vld1q_u8(in + 5);
  uint8x16_t r0 = vqtbl4q_u8(v, idx);
  uint8x16_t r1 = vqtbl2q_u8(w, idx);
  uint8x16_t r2 = vqtbx4q_u8(r0, v, vld1q_u8(in + 9));
  vst1q_u8(out, r0);
  vst1q_u8(out + 16, r1);
  vst1q_u8(out + 32, r2);
  {
    uint8x16x2_t v;
    v.val[1] = vld1q_u8(in + 2);
    v.val[0] = v.val[1];
    vst1q_u8(out + 48, vqtbl2q_u8(v, idx));
  }
}
"""
R44_POS = R44_HEAD + R44_BODY + R44_MAIN


def r44_exec_equal(orig_text, new_text):
    outs = []
    with tempfile.TemporaryDirectory(prefix="r44exec_") as tmp:
        for tag, txt in (("o", orig_text + R44_HOST_ORIG), ("n", new_text + R44_HOST_NEW)):
            c = Path(tmp) / (tag + ".c")
            c.write_text(txt)
            b = Path(tmp) / (tag + ".exe")
            r = subprocess.run(["gcc", "-O1", "-w", "-o", str(b), str(c)], capture_output=True, text=True)
            if r.returncode:
                return False
            q = subprocess.run([str(b)], capture_output=True, text=True, timeout=60)
            outs.append((q.returncode, q.stdout))
    return outs[0] == outs[1] and len(outs[0][1].split()) == 96 and any(x != "00" for x in outs[0][1].split())


def r44_pos_check(t, rw):
    c = code_only(t)
    return (".val[" not in c.split("void k(")[1] and
            c.count("uint8x16_t v_0;") == 2 and "uint8x16_t v_3;" in c and
            "uint8x16_t v_0; uint8x16_t v_1; uint8x16_t v_2; uint8x16_t v_3;" in c and
            "uint8x16_t v_0; uint8x16_t v_1;" in c and
            "vqtbl4q_u8(v_0, v_1, v_2, v_3, idx)" in c and "vqtbl2q_u8(w_0, w_1, idx)" in c and
            "vqtbx4q_u8(r0, v_0, v_1, v_2, v_3, qcpv_h1)" in c and "vqtbl2q_u8(v_0, v_1, idx)" in c and
            "w_0 = v_2;" in c and "v_0 = v_1;" in c and
            "uint8x16_t vqtbl4q_u8(uint8x16_t t_0, uint8x16_t t_1, uint8x16_t t_2, uint8x16_t t_3, uint8x16_t idx);" in c and
            "uint8x16_t vqtbl2q_u8(uint8x16_t t_0, uint8x16_t t_1, uint8x16_t idx);" in c and
            "uint8x16_t vqtbx4q_u8(uint8x16_t a, uint8x16_t t_0, uint8x16_t t_1, uint8x16_t t_2, uint8x16_t t_3, uint8x16_t idx);" in c and
            "void use4(uint8x16x4_t t);" in c and
            len([e for e in rw if e["rule"] == "R44"]) == 19 and
            r44_exec_equal(R44_POS, t))


R44_CFG = _xc_dir / "neon-r44-noxc.json"
_c44 = json.loads((HERE / "config.json").read_text())
_c44["isa"]["neon"]["enable_xc"] = False
R44_CFG.write_text(json.dumps(_c44, indent=1))
R44_OFF_CFG = _xc_dir / "neon-r44-off.json"
_c44["isa"]["neon"]["enable_r44"] = False
R44_OFF_CFG.write_text(json.dumps(_c44, indent=1))

case("R44 positive (neon, X-C off): uninitialised tuple locals (x4 and x2, one shadowed in an inner scope) written/read through .val[k], whole-passed to "
     "vqtbl4q/vqtbl2q/vqtbx4q become component locals; the prototypes are rewritten in step; compiled output equal on the host",
     R44_POS, "ok", r44_pos_check, isa="neon", extra=["--config", str(R44_CFG)])
case("R44 control (neon): with enable_r44 = false the same unit is left alone (the tuple locals stay, no R44 event)",
     R44_POS, "ok", lambda t, rw: ".val[0] = vld1q_u8(in);" in t and not [e for e in rw if e["rule"] == "R44"], isa="neon", extra=["--config", str(R44_OFF_CFG)])

R44_NEG = [
    ("the address of the tuple is taken", "uint8x16x4_t v; uint8x16x4_t* p = &v; v.val[0] = vld1q_u8(in); vst1q_u8(out, vqtbl4q_u8(v, vld1q_u8(in))); vst1q_u8(out + 16, (*p).val[0]);"),
    ("whole-tuple assignment between two locals", "uint8x16x4_t v; uint8x16x4_t u; v.val[0] = vld1q_u8(in); u = v; vst1q_u8(out, vqtbl4q_u8(u, vld1q_u8(in)));"),
    ("the tuple is passed to a function that is not a table-lookup intrinsic (besides a lookup call)", "uint8x16x4_t v; v.val[0] = vld1q_u8(in); vst1q_u8(out, vqtbl4q_u8(v, vld1q_u8(in))); use4(v);"),
    ("non-constant component index", "uint8x16x4_t v; v.val[n & 3] = vld1q_u8(in); vst1q_u8(out, vqtbl4q_u8(v, vld1q_u8(in)));"),
    ("component index out of range", "uint8x16x2_t v; v.val[2] = vld1q_u8(in); vst1q_u8(out, vqtbl2q_u8(v, vld1q_u8(in)));"),
    ("the component name is already used", "uint8x16_t v_0 = vld1q_u8(in); uint8x16x2_t v; v.val[1] = v_0; vst1q_u8(out, vqtbl2q_u8(v, v_0));"),
    ("sizeof of the tuple", "uint8x16x2_t v; v.val[0] = vld1q_u8(in); v.val[1] = v.val[0]; out[0] = (uint8_t) sizeof(v); vst1q_u8(out + 16, vqtbl2q_u8(v, vld1q_u8(in)));"),
    ("parenthesised member access, not the plain `v.val[k]` text", "uint8x16x2_t v; (v).val[0] = vld1q_u8(in); v.val[1] = vld1q_u8(in + 1); vst1q_u8(out, vqtbl2q_u8(v, vld1q_u8(in)));"),
    ("static tuple local", "static uint8x16x2_t v; v.val[0] = vld1q_u8(in); v.val[1] = vld1q_u8(in + 1); vst1q_u8(out, vqtbl2q_u8(v, vld1q_u8(in)));"),
    ("the lookup intrinsic is also called with a tuple that is not a converted local (a parameter)",
     "uint8x16x2_t v; v.val[0] = vld1q_u8(in); v.val[1] = vld1q_u8(in + 1); vst1q_u8(out, vqtbl2q_u8(v, vld1q_u8(in))); g2(in, out);"),
    ("the lookup intrinsic is also used as a function pointer",
     "uint8x16x2_t v; v.val[0] = vld1q_u8(in); v.val[1] = vld1q_u8(in + 1); vst1q_u8(out, vqtbl2q_u8(v, vld1q_u8(in))); uint8x16_t (*fp)(uint8x16x2_t, uint8x16_t) = vqtbl2q_u8; (void) fp;"),
    ("the tuple member is read as a whole array (v.val decays)", "uint8x16x2_t v; v.val[0] = vld1q_u8(in); v.val[1] = vld1q_u8(in + 1); const uint8x16_t* q = v.val; vst1q_u8(out, q[1]); vst1q_u8(out + 16, vqtbl2q_u8(v, q[0]));"),
]
for _i, (_n, _s) in enumerate(R44_NEG):
    _g2 = "static void g2(const uint8_t* in, uint8_t* out) { uint8x16x2_t t = vld2q_u8(in); vst1q_u8(out + 32, vqtbl2q_u8(t, vld1q_u8(in))); }\n" if "parameter" in _n else ""
    case(f"R44 rejected {_i:02d} (neon): {_n}", R44_HEAD + _g2 + "void k(const uint8_t* in, uint8_t* out, int n) {\n  " + _s + "\n}\n", "reject:R44",
         isa="neon", extra=["--config", str(R44_CFG)])
case("R44 rejected 12 (neon): the lookup intrinsic has a body in the file (the prototype rewrite would not reach it)",
     R44_HEAD + "uint8x16_t vqtbl2q_u8(uint8x16x2_t t, uint8x16_t idx) { return idx; }\n"
     "void k(const uint8_t* in, uint8_t* out, int n) {\n  uint8x16x2_t v; v.val[0] = vld1q_u8(in); v.val[1] = vld1q_u8(in + 1); vst1q_u8(out, vqtbl2q_u8(v, vld1q_u8(in)));\n}\n",
     "reject:R44", isa="neon", extra=["--config", str(R44_CFG)])
case("R44 rejected 13 (neon): the lookup prototype has a second tuple parameter that is not a converted local (its tuple parameters differ from the converted positions)",
     R44_HEAD + "uint8x16_t vqtbx2q_u8(uint8x16x2_t a, uint8x16x2_t t, uint8x16_t idx);\n"
     "void k(const uint8_t* in, uint8_t* out, int n) {\n  uint8x16x2_t z = vld2q_u8(in); uint8x16x2_t v; v.val[0] = vld1q_u8(in); v.val[1] = vld1q_u8(in + 1);\n  vst1q_u8(out, vqtbx2q_u8(z, v, vld1q_u8(in)));\n}\n",
     "reject:R44", isa="neon", extra=["--config", str(R44_CFG)])
case("R44 not applied (neon): an initialised tuple local and a tuple parameter are left to the other rules (no R44 event, text unchanged)",
     R44_HEAD + "static void g2(uint8x16x2_t t, uint8_t* out) { vst1q_u8(out + 32, vqtbl2q_u8(t, vld1q_u8(out))); }\n"
     "void k(const uint8_t* in, uint8_t* out, int n) {\n  uint8x16x2_t z = vld2q_u8(in);\n  vst1q_u8(out, vqtbl2q_u8(z, vld1q_u8(in)));\n  g2(z, out);\n}\n",
     "ok", lambda t, rw: not [e for e in rw if e["rule"] == "R44"] and "uint8x16x2_t z = vld2q_u8(in);" in t and "vqtbl2q_u8(uint8x16x2_t t, uint8x16_t idx)" in t,
     isa="neon", extra=["--config", str(R44_CFG)])
R44_NOLOOKUP_FN = ("void g(const uint8_t* in, uint8_t* out) {\n  uint8x16x2_t z; z.val[0] = vld1q_u8(in);\n  z = vld2q_u8(in);\n  vst1q_u8(out, z.val[1]);\n"
                   "  uint8x16x2_t y; uint8x16x2_t* py = &y; y.val[0] = vld1q_u8(in); use2(py);\n  use4w(y.val[0]);\n}\n")
R44_NOLOOKUP_HEAD = R44_HEAD + "void use2(uint8x16x2_t *t);\nvoid use4w(uint8x16_t t);\n"
case("R44 not applied (neon): an uninitialised tuple local that is never passed whole to a lookup intrinsic (assigned from vld2q_u8, address taken) is left untouched "
     "while a candidate in the same file is converted",
     R44_NOLOOKUP_HEAD + R44_NOLOOKUP_FN +
     "void k(const uint8_t* in, uint8_t* out, int n) {\n  uint8x16x2_t v; v.val[0] = vld1q_u8(in); v.val[1] = vld1q_u8(in + 1);\n  vst1q_u8(out, vqtbl2q_u8(v, vld1q_u8(in)));\n}\n",
     "ok", lambda t, rw: ("uint8x16x2_t z;" in t and "uint8x16x2_t y;" in t and "z = vld2q_u8(in);" in t and "uint8x16_t v_0; uint8x16_t v_1;" in t and
                          "vqtbl2q_u8(v_0, v_1, qcpv_h1)" in t and len(ev(rw, "R44")) == 5), isa="neon", extra=["--config", str(R44_CFG)])
case("R44 not applied (neon): a file without any lookup prototype (a source that includes arm_neon.h) with uninitialised tuple locals is left untouched, no rejection",
     R44_HEAD.replace("uint8x16_t vqtbl4q_u8(uint8x16x4_t t, uint8x16_t idx);\n", "").replace("uint8x16_t vqtbl2q_u8(uint8x16x2_t t, uint8x16_t idx);\n", "")
     .replace("uint8x16_t vqtbx4q_u8(uint8x16_t a, uint8x16x4_t t, uint8x16_t idx);\n", "") + "void use2(uint8x16x2_t *t);\nvoid use4w(uint8x16_t t);\n" + R44_NOLOOKUP_FN,
     "ok", lambda t, rw: not ev(rw, "R44") and "uint8x16x2_t z;" in t and "z.val[0] = vld1q_u8(in);" in t, isa="neon", extra=["--config", str(R44_CFG)])

R44_HDR_TEST = r"""#include "qcp_neon_ptr_ops.h"
#include <stdio.h>
#include <string.h>
int main(void) {
  uint8_t tb[64], ib[16], ab[16];
  for (int i = 0; i < 64; i++) tb[i] = (uint8_t) (i * 5 + 1);
  for (int i = 0; i < 16; i++) { ib[i] = (uint8_t) (i * 5 + 3); ab[i] = (uint8_t) (200 + i); }
  uint8x16_t t0 = vld1q_u8(tb), t1 = vld1q_u8(tb + 16), t2 = vld1q_u8(tb + 32), t3 = vld1q_u8(tb + 48), idx = vld1q_u8(ib), a = vld1q_u8(ab);
  uint8x16x4_t T4 = {{t0, t1, t2, t3}};
  uint8x16x2_t T2 = {{t0, t1}};
  uint8x16_t r, e;
  int bad = 0;
  qcpo_vqtbl4q_u8(&r, &t0, &t1, &t2, &t3, &idx);
  e = vqtbl4q_u8(T4, idx);
  bad |= memcmp(&r, &e, 16) != 0;
  qcpo_vqtbl2q_u8(&r, &t0, &t1, &idx);
  e = vqtbl2q_u8(T2, idx);
  bad |= memcmp(&r, &e, 16) != 0;
  qcpo_vqtbx4q_u8(&r, &a, &t0, &t1, &t2, &t3, &idx);
  e = vqtbx4q_u8(a, T4, idx);
  bad |= memcmp(&r, &e, 16) != 0;
  printf("%s\n", bad ? "BAD" : "OK");
  return bad;
}
"""


def r44_header_check(t, rw, js, outdir):
    hdr = outdir / "qcp_neon_ptr_ops.h"
    if not hdr.exists() or "vqtbl4q_u8(((uint8x16x4_t){{" not in hdr.read_text() or "vqtbx4q_u8(*(a0), (" not in hdr.read_text():
        return False
    with tempfile.TemporaryDirectory(prefix="r44hdr_") as tmp:
        c = Path(tmp) / "h.c"
        c.write_text(R44_HDR_TEST)
        b = Path(tmp) / "h.elf"
        r = subprocess.run([str(_V.ZIG), "cc", "-target", "aarch64-linux-musl", "-O1", "-static", "-w", "-I", str(outdir), "-o", str(b), str(c)], capture_output=True, text=True)
        if r.returncode:
            return False
        q = subprocess.run([str(_QEMU_A64), str(b)], capture_output=True, text=True, timeout=120)
    return q.returncode == 0 and q.stdout.strip() == "OK"


case("R44 header (neon, X-C on, neon-xc config): the host header rebuilds the tuple of a split lookup call (`vqtbl4q_u8((uint8x16x4_t){{...}}, idx)`, also vqtbl2q and vqtbx4q "
     "with the fallback first); compiled with the real arm_neon.h and run under qemu-aarch64 it gives the same lanes as the intrinsics on real tuples",
     "\n".join(l for l in R44_POS.split("\n") if "use4" not in l and "vld2q_u8" not in l), "ok", r44_header_check, isa="neon", extra=["--config", str(HERE / "config-neon-xc.json")])

# ---- R43 ---------------------------------------------------------------------------------------
R43_POS = r"""#include <stdio.h>
#include <string.h>
#define NEG_ZERO -0.f
#define ID(x) (x)
static void pf(float v) { unsigned u; memcpy(&u, &v, 4); printf("%08x\n", u); }
static void pd(double v) { unsigned long long u; memcpy(&u, &v, 8); printf("%016llx\n", u); }
int main(void) {
  float a = 0.f, b = -0.f, c = 1.f, d = 1.e3f, e = -2.F, f = 3.e-2f, m = NEG_ZERO, n = ID(-0.f), k = 0.5f, h = 0x1p-1f, o = 0x1.p0f;
  double g = 2., p = -5., q = 4.e1, r = -0., s = 1.0;
  long double t = 3.L;
  float m2 = NEG_ZERO, m3 = NEG_ZERO;
  pf(m2); pf(m3);
  pf(a); pf(b); pf(c); pf(d); pf(e); pf(f); pf(m); pf(n); pf(k); pf(h); pf(o); pd(g); pd(p); pd(q); pd(r); pd(s); pd((double) t);
  printf("%s %s\n", "0.f", "1.e3f");  /* 0.f 1.e3f */
  return 0;
}
"""


def r43_pos_check(t, rw):
    c = code_only(t)
    return (len(ev(rw, "R43")) == 13 and
            "float a = 0.0f, b = -0.0f, c = 1.0f, d = 1.0e3f, e = -2.0F, f = 3.0e-2f, m = NEG_ZERO, n = ID(-0.0f), k = 0.5f, h = 0.5f, o = 1.0f;" in c and
            "#define NEG_ZERO -0.0f" in c and "float m2 = NEG_ZERO, m3 = NEG_ZERO;" in c and "double g = 2.0, p = -5.0, q = 4.0e1, r = -0.0, s = 1.0;" in c and "long double t = 3.0L;" in c and
            '"0.f", "1.e3f"' in t and "/* 0.f 1.e3f */" in t and
            not [e for e in ev(rw, "R43") if e["original"].lower().startswith("0x")] and exec_equal(R43_POS, t))


case("R43 positive (x86): `D.f`, `-D.f`, `D.e3f`, `D.` (float, double, long double, macro body once, macro argument) get a `0` after the point, the sign of "
     "-0.f is kept, hexadecimal floats are left to R28, strings and comments untouched; native bits equal", R43_POS, "ok", r43_pos_check, pre=False)
for _isa in ("neon", "rvv", "hvx"):
    case(f"R43 positive ({_isa} profile): the same literals are rewritten", R43_POS, "ok",
         lambda t, rw: len(ev(rw, "R43")) == 13 and "float a = 0.0f, b = -0.0f" in t, pre=False, isa=_isa)
case("R43 not applied: literals that already have digits after the point, integers, member names and `1.e` shapes in strings are untouched",
     "struct S { float f; } sg;\nfloat g(struct S s) { return s.f + 0.5f + 1.0f + 2.25 + 3 + .5f + 1e3f; }\nconst char* str = \"1.f 2.\";\n", "ok",
     lambda t, rw: not ev(rw, "R43") and ".5f + 1e3f" in t and "s.f + 0.5f" in t and '"1.f 2."' in t, pre=False)
_c43 = json.loads((HERE / "config.json").read_text())
_c43["isa"]["x86"]["enable_r43"] = False
R43_OFF_CFG = _xc_dir / "x86-r43-off.json"
R43_OFF_CFG.write_text(json.dumps(_c43, indent=1))
case("R43 control (x86): with enable_r43 = false the literals stay as written (no R43 event)", R43_POS, "ok",
     lambda t, rw: not ev(rw, "R43") and "float a = 0.f, b = -0.f" in t, pre=False, extra=["--config", str(R43_OFF_CFG)])

R44_XC_SRC = "\n".join(l for l in R44_POS.split("\n") if "use4" not in l and "vld2q_u8" not in l)
R44_HOST_XC = R44_HOST_COMMON + r"""
uint8x16_t vqtbl4q_h(uint8x16_t t_0, uint8x16_t t_1, uint8x16_t t_2, uint8x16_t t_3, uint8x16_t idx) { uint8x16_t t[4] = {t_0, t_1, t_2, t_3}; return tbl_n(t, 4, 0, idx); }
void qcpo_vld1q_u8(uint8x16_t *r, const uint8_t *p) { *r = vld1q_u8(p); }
void qcpo_vst1q_u8(uint8_t *p, const uint8x16_t *v) { vst1q_u8(p, *v); }
void qcp_copy_uint8x16_t(uint8x16_t *d, const uint8x16_t *s) { *d = *s; }
void qcpo_vindet_u8x16(uint8x16_t *r) { (void) r; }
void qcpo_vqtbl4q_u8(uint8x16_t *r, const uint8x16_t *t0, const uint8x16_t *t1, const uint8x16_t *t2, const uint8x16_t *t3, const uint8x16_t *idx) { *r = vqtbl4q_h(*t0, *t1, *t2, *t3, *idx); }
void qcpo_vqtbl2q_u8(uint8x16_t *r, const uint8x16_t *t0, const uint8x16_t *t1, const uint8x16_t *idx) { uint8x16_t t[2] = {*t0, *t1}; *r = tbl_n(t, 2, 0, *idx); }
void qcpo_vqtbx4q_u8(uint8x16_t *r, const uint8x16_t *a, const uint8x16_t *t0, const uint8x16_t *t1, const uint8x16_t *t2, const uint8x16_t *t3, const uint8x16_t *idx) { uint8x16_t t[4] = {*t0, *t1, *t2, *t3}; *r = tbl_n(t, 4, a, *idx); }
"""


def r44_xc_check(t, rw):
    c = code_only(t)
    outs = []
    with tempfile.TemporaryDirectory(prefix="r44xc_") as tmp:
        for tag, txt in (("o", R44_XC_SRC + R44_HOST_ORIG), ("n", t + R44_HOST_XC)):
            f = Path(tmp) / (tag + ".c")
            f.write_text(txt)
            b = Path(tmp) / (tag + ".exe")
            r = subprocess.run(["gcc", "-O1", "-w", "-o", str(b), str(f)], capture_output=True, text=True)
            if r.returncode:
                return False
            q = subprocess.run([str(b)], capture_output=True, text=True, timeout=60)
            outs.append((q.returncode, q.stdout))
    return (outs[0] == outs[1] and any(x != "00" for x in outs[0][1].split()) and
            "qcpo_vqtbl4q_u8(&r0, &v_0, &v_1, &v_2, &v_3, &idx);" in c and "qcpo_vqtbl2q_u8(&r1, &w_0, &w_1, &idx);" in c and
            "qcpo_vqtbx4q_u8(&r2, &r0, &v_0, &v_1, &v_2, &v_3, &qcpv_h1);" in c and ".val[" not in c.split("void k(")[1] and
            # v1.15 (R47): the outer tuple's val[3] is never assigned, so its component local v_3 is read first by the lookup: one vindet call, on v_3 only
            c.count("qcpo_vindet_") == 1 and "uint8x16_t v_0; uint8x16_t v_1; uint8x16_t v_2; uint8x16_t v_3;\n  qcpo_vindet_u8x16(&v_3);" in c)


case("R44 positive (neon, X-C on, neon-xc config): the component locals reach the out-parameter lookup calls `qcpo_vqtbl4q_u8(&r, &v_0, &v_1, &v_2, &v_3, &idx)`; "
     "host run equal to the original", R44_XC_SRC, "ok", r44_xc_check, isa="neon", extra=["--config", str(HERE / "config-neon-xc.json")])
