# v1.11 fixtures: R29 on NEON (enable_r29 + pure_regex of the NEON profile; macro intrinsics that expand to statement
# expressions; effect-free function-like macros). Exec'd by rule_tests.py after rule_tests_v111b.py; uses `case`, `ev`,
# `code_only`, `Path`, `subprocess`, `tempfile`, `HERE`, `L`.
sys.path.insert(0, str(HERE))
import validate as _V  # noqa: E402

_QEMU_A64 = _V.SOL / "tools/qemu-aarch64-static"

NEON_HEAD = r"""#include <arm_neon.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
int gcount;
#define K2(x) ((x) + 1)
#define SCF(p) extp(p)
#define SIDE(x) ({ gcount++; (float)(x); })
static inline float32x4_t pureh(float32x4_t a, float32x4_t b) { return vaddq_f32(a, b); }
static inline float32x4_t impureh(float32x4_t a, float32x4_t b) { gcount++; return vaddq_f32(a, b); }
static inline float32x4_t stor(float* p, float32x4_t v) { vst1q_f32(p, v); return v; }
float32x4_t vnotintrin(float32x4_t a, float32x4_t b);
float* extp(float* p);
"""
NEON_MAIN = r"""
static void show(const float* p, int n) { for (int i = 0; i < n; i++) { uint32_t u; memcpy(&u, p + i, 4); printf("%08x ", (unsigned)u); } printf("\n"); }
int main(void) {
  float in[40], out[48];
  for (int i = 0; i < 40; i++) { in[i] = (float)(i * 3 - 20) * 0.37f; }
  for (int i = 0; i < 48; i++) out[i] = 0;
  k(in, out, 5);
  show(out, 48);
  return 0;
}
"""


def nfx(body, main=True):
    return NEON_HEAD + ("void k(const float* in, float* out, int n) {\n  float32x4_t a = vld1q_f32(in);\n  float32x4_t b = vld1q_f32(in + 4);\n"
                        "  float32x4_t r = a;\n" + body + "\n}\n" + (NEON_MAIN if main else ""))


def exec_equal_neon(orig, new):
    """zig cc (aarch64-linux-musl) + qemu-aarch64: original vs rewritten program, same stdout and exit code, non-empty output."""
    outs = []
    with tempfile.TemporaryDirectory(prefix="r29neon_") as tmp:
        for tag, txt in (("o", orig), ("n", new)):
            c = Path(tmp) / (tag + ".c")
            c.write_text(txt)
            b = Path(tmp) / (tag + ".elf")
            r = subprocess.run([str(_V.ZIG), "cc", "-target", "aarch64-linux-musl", "-O1", "-static", "-w", "-ffp-contract=off",
                                "-o", str(b), str(c)], capture_output=True, text=True)
            if r.returncode:
                return False
            q = subprocess.run([str(_QEMU_A64), str(b)], capture_output=True, text=True, timeout=120)
            outs.append((q.returncode, q.stdout))
    return outs[0] == outs[1] and outs[0][1].strip() != ""


NEON_POS = nfx(r"""  uint32x4_t m = vcltq_s32(vreinterpretq_s32_f32(a), vmovq_n_s32(0));
  r = vbslq_f32(m, vmulq_f32(a, b), vaddq_f32(a, vdupq_n_f32(1.5f)));
  vst1q_f32(out, vaddq_f32(vmulq_f32(a, b), r));
  uint16x8_t h = vcombine_u16(vshrn_n_u32(vreinterpretq_u32_f32(a), 13), vshrn_n_u32(vreinterpretq_u32_f32(b), 13));
  vst1q_u16((uint16_t*)(out + 4), h);
  r = vreinterpretq_f32_s32(vshlq_n_s32(vreinterpretq_s32_f32(r), 1));
  vst1q_f32(out + 8, r);
  int32x4_t acc = vmlal_lane_s16(vdupq_n_s32(K2(3)), vget_low_s16(vreinterpretq_s16_f32(a)), vget_high_s16(vreinterpretq_s16_f32(b)), 1);
  vst1q_s32((int32_t*)(out + 12), acc);
  float32x4_t c = vreinterpretq_f32_u32(vmovq_n_u32(UINT32_C(0x40400000)));
  vst1q_f32(out + 16, vaddq_f32(r, vmulq_f32(r, c)));
  vst1q_f32(out + 20, pureh(vmulq_f32(a, a), r));
  r = vsetq_lane_f32(in[n], vmulq_f32(a, b), 2);
  vst1q_f32(out + 24, r);""")


def neon_pos_check(t, rw):
    c = code_only(t)
    ev29 = ev(rw, "R29")
    return (not re.search(r"qcpv_h\d+ = vst", c) and
            re.search(r"const uint32x4_t (qcpv_h\d+) = vreinterpretq_u32_f32\(a\);\s*const uint16x4_t (qcpv_h\d+) = vshrn_n_u32\(\1, 13\);", c) and
            re.search(r"const int32x4_t qcpv_h\d+ = vshlq_n_s32\(qcpv_h\d+, 1\);", c) and
            "vmlal_lane_s16(qcpv_h" in c and "const int16x4_t qcpv_h" in c and
            "const uint32x4_t qcpv_h" in c and re.search(r"vmovq_n_u32\(UINT32_C\(0x40400000\)\)", c) and
            "vdupq_n_s32(K2(3))" in c and
            len({e["function"] for e in ev29}) == 1 and len([e for e in ev29 if e["original"] == ""]) == 10 and len(re.findall(r"const \w+ qcpv_h\d+ = ", c)) == 24 and
            re.search(r"const float32x4_t (qcpv_h\d+) = vmulq_f32\(a, b\);\s*r = vsetq_lane_f32\(in\[n\], \1, 2\);", c) and
            exec_equal_neon(NEON_POS, t))


case("R29 positive (neon): nested pure intrinsics lifted (the E3-22 shape `vcltq_s32(vreinterpretq_s32_f32(..), vmovq_n_s32(0))`), macro intrinsics "
     "that expand to statement expressions (vshrn_n_u32, vshlq_n_s32, vmlal_lane_s16 with a macro inside its body, vsetq_lane_f32) with nested "
     "calls in their arguments, stores stay outermost, effect-free function-like macros (UINT32_C, K2) are not impure calls; qemu-aarch64 outputs equal",
     NEON_POS, "ok", neon_pos_check, pre=False, isa="neon")

NEON_NEG = [
    ("`?:` between the outer and the nested call", "r = vaddq_f32(n ? vmulq_f32(a, b) : a, b);"),
    ("nested call under `&&` (argument of a statement-expression macro)", "int t = n && vgetq_lane_u32(vcltq_f32(vmulq_f32(a, b), a), 0);"),
    ("nested callee outside the NEON vocabulary (a name starting with `v` but without a type suffix)", "r = vaddq_f32(vnotintrin(a, b), a);"),
    ("nested callee is a user function that writes a global", "r = vaddq_f32(impureh(a, b), a);"),
    ("nested callee is a user function that stores to memory", "r = vaddq_f32(stor(out, a), b);"),
    ("function-like macro whose expansion is a call (not an effect-free expression) inside the arguments",
     "r = vaddq_f32(vmulq_f32(a, b), vdupq_n_f32(*SCF(out)));"),
    ("increment in an argument of a statement-expression macro (not a variable of the macro body)",
     "r = vaddq_f32(vmulq_f32(a, b), vsetq_lane_f32(in[n++], a, 0));"),
    ("user statement-expression macro with a global write in the arguments (a logical macro call, but not effect-free)",
     "r = vaddq_f32(vmulq_f32(a, b), vdupq_n_f32(SIDE(1.0f)));"),
    ("an unknown call next to the outermost store", "vst1q_f32(extp(out), vaddq_f32(vmulq_f32(a, b), a));"),
    ("nested call in an `if` condition", "if (vgetq_lane_u32(vcltq_f32(vmulq_f32(a, b), a), 0)) { }"),
    ("macro intrinsic nested in the arguments of a macro intrinsic, next to a call that would be lifted",
     "uint16x8_t q = vcombine_u16(vshrn_n_u32(vshlq_n_u32(vreinterpretq_u32_f32(a), 1), 13), vshrn_n_u32(vreinterpretq_u32_f32(b), 13));"),
    ("user-written statement expression in the arguments", "r = vaddq_f32(({ float32x4_t t = a; t; }), vmulq_f32(a, b));"),
]
for _i, (_name, _stmt) in enumerate(NEON_NEG):
    case(f"R29 rejected (neon) {_i:02d}: {_name}", nfx("  " + _stmt, main=False), "reject:R29", pre=False, isa="neon")

_cn = json.loads((HERE / "config.json").read_text())
_cn["isa"]["neon"]["enable_r29"] = False
NEON_R29_OFF_CFG = _xc_dir / "neon-r29-off.json"
NEON_R29_OFF_CFG.write_text(json.dumps(_cn, indent=1))
case("R29 off (neon, config switch): the nested calls stay as written, no R29 events",
     NEON_POS, "ok", lambda t, rw: not ev(rw, "R29") and "qcpv_h" not in t, pre=False, isa="neon", extra=["--config", str(NEON_R29_OFF_CFG)])

case("R29 not applied (neon): a statement without nested calls is untouched (no R29 event, no temporaries)",
     nfx("  vst1q_f32(out, r);\n  r = vaddq_f32(a, b);\n  vst1q_f32(out + 4, r);"), "ok",
     lambda t, rw: not ev(rw, "R29") and "qcpv_h" not in t and exec_equal_neon(nfx("  vst1q_f32(out, r);\n  r = vaddq_f32(a, b);\n  vst1q_f32(out + 4, r);"), t),
     pre=False, isa="neon")

_MM = "  uint16x4_t q = vshrn_n_u32(vshlq_n_u32(vreinterpretq_u32_f32(a), 1), 13);\n  vst1q_f32(out + 24, vsetq_lane_f32(in[n], vmulq_f32(a, b), 2));\n  uint16x8_t h = vcombine_u16(q, q);\n  vst1q_u16((uint16_t*)out, h);"
case("R29 not applied (neon): a statement whose only nesting is hidden inside macro-intrinsic arguments is left as written (nothing is moved, no event)",
     nfx(_MM), "ok",
     lambda t, rw: not ev(rw, "R29") and "qcpv_h" not in t and "vshrn_n_u32(vshlq_n_u32(" in code_only(t) and exec_equal_neon(nfx(_MM), t),
     pre=False, isa="neon")
