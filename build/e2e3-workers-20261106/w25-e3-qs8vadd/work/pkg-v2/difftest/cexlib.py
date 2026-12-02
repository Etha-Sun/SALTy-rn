#!/usr/bin/env python3
"""Reproduces the main result "NEON ld64 u32 != AVX2 mul32 ld64 u16 outside the init image of xnn_init_qs8_add_minmax_scalar_params"
on the ORIGINAL kernels (impl/, verbatim): AVX2 is compiled with gcc and run natively (-O0/-O2/-O3), NEON is cross-compiled with
zig cc (clang) and run under qemu-aarch64 (-O0/-O2).  Harness: difftest/dt.c (detail mode: dumps every output byte of one
parameter record over all 65536 (a,b) int8 pairs plus 16 large ragged batches).
Used by proof/check.py (gate G13) and by difftest/mk_cex_expected.py (one-off generator of difftest/cex-expected.json)."""
import hashlib, json, os, struct, subprocess

REPO = "/srv/home/yuechunsun/tools/lean"
XNN = REPO + "/benchmark/XNNPACK"
TOOLS = REPO + "/research/sol-pipeline-comparison-20261030/tools"
ZIG = TOOLS + "/ziglang/zig"
QEMU = TOOLS + "/qemu-aarch64-static"
STUB = REPO + "/tools/rvv_ptr_lower/stub-include"
AVX_FN = "xnn_qs8_vadd_minmax_ukernel__avx2_mul32_ld64_u16"
NEON_FN = "xnn_qs8_vadd_minmax_ukernel__neon_ld64_u32"
AVX_SRC = "qs8-vadd-minmax-avx2-mul32-ld64-u16.c"
NEON_SRC = "qs8-vadd-minmax-neon-ld64-u32.c"
INC = ["-I" + XNN, "-I" + XNN + "/include", "-I" + STUB]
AVX_LEVELS = ["O0", "O2", "O3"]
NEON_LEVELS = ["O0", "O2"]


def sh(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, **kw)


def rec_bytes(p):
    """struct xnn_qs8_add_minmax_params record (24 bytes, same layout on x86-64 and aarch64)"""
    return (struct.pack("<bbxx", p["a_zero_point"], p["b_zero_point"]) + struct.pack("<iiii", p["bias"], p["a_multiplier"], p["b_multiplier"], p["shift"]) +
            struct.pack("<hbb", p["output_zero_point"], p["output_min"], p["output_max"]))


def build(impl_dir, dt_c, out):
    """returns {side: command-prefix}; raises RuntimeError on a build failure"""
    os.makedirs(out, exist_ok=True)
    bins = {}
    for lv in AVX_LEVELS:
        obj, dto, exe = (os.path.join(out, n) for n in ("avx2_%s.o" % lv, "dt_avx2_%s.o" % lv, "dt_avx2_%s" % lv))
        for cmd in (["gcc", "-" + lv, "-mavx2"] + INC + ["-c", os.path.join(impl_dir, AVX_SRC), "-o", obj],
                    ["gcc", "-O2"] + INC + ["-DUK=" + AVX_FN, "-c", dt_c, "-o", dto], ["gcc", dto, obj, "-o", exe]):
            r = sh(cmd)
            if r.returncode:
                raise RuntimeError("build failed: %s: %s" % (" ".join(cmd[:4]), r.stderr.decode()[:400]))
        bins["avx2_" + lv] = [exe]
    for lv in NEON_LEVELS:
        exe = os.path.join(out, "dt_neon_%s" % lv)
        cmd = [ZIG, "cc", "-target", "aarch64-linux-musl", "-" + lv] + INC + ["-DUK=" + NEON_FN, "-static", dt_c, os.path.join(impl_dir, NEON_SRC), "-o", exe]
        r = sh(cmd)
        if r.returncode:
            raise RuntimeError("build failed: zig cc neon %s: %s" % (lv, r.stderr.decode()[:400]))
        bins["neon_" + lv] = [QEMU, exe]
    return bins


def dump(cmd, params, tmp):
    """all output bytes of the record (retries when the qemu 7.2 user-mode emulator itself crashes, a known sporadic failure)"""
    pf = os.path.join(tmp, "rec.params")
    open(pf, "wb").write(rec_bytes(params))
    last = None
    for attempt in range(1, 4):
        r = sh(cmd + [pf, "/dev/null", "0", "0"])
        if r.returncode == 0:
            return r.stdout, attempt
        last = (r.returncode, r.stderr[:200])
    raise RuntimeError("harness failed 3 times: %s rc=%s" % (cmd[-1], last))


def s8(x):
    return x - 256 if x > 127 else x


def first_diff(a, b):
    for i in range(min(len(a), len(b))):
        if a[i] != b[i]:
            ab = ((i & 255) - (256 if (i & 255) > 127 else 0), ((i >> 8) & 255) - (256 if ((i >> 8) & 255) > 127 else 0)) if i < 65536 else None
            return {"offset_in_dump": i, "avx2": s8(a[i]), "neon": s8(b[i]), "in_group1": i < 65536, "pair_a_b": list(ab) if ab else None}
    if len(a) != len(b):
        return {"offset_in_dump": min(len(a), len(b)), "length_mismatch": [len(a), len(b)]}
    return None


def run_case(bins, params, tmp):
    """-> {avx2: sha256, neon: sha256, dump_len, per_level_equal, first_diff, attempts}"""
    out, attempts = {}, 0
    for name, cmd in bins.items():
        d, k = dump(cmd, params, tmp)
        out[name] = d
        attempts += k - 1
    sha = lambda b: hashlib.sha256(b).hexdigest()
    avx = {sha(out["avx2_" + l]) for l in AVX_LEVELS}
    neon = {sha(out["neon_" + l]) for l in NEON_LEVELS}
    return {"avx2_sha256": sorted(avx)[0], "neon_sha256": sorted(neon)[0], "dump_len": len(out["avx2_O2"]),
            "levels_consistent": len(avx) == 1 and len(neon) == 1,
            "first_diff": first_diff(out["avx2_O2"], out["neon_O2"]), "retries": attempts}


def init_violations(p):
    """conditions of the init image (src/microparams-init.c, asserts) that the record violates; [] = inside the image"""
    v = []
    s = p["shift"]
    if s < 12:
        v.append("shift<12")
    if s > 30:
        v.append("shift>30")
    if abs(p["a_multiplier"]) > 2 ** 21 or abs(p["b_multiplier"]) > 2 ** 21:
        v.append("|mult|>2^21")
    if 1 <= s <= 31:
        b = (1 << (s - 1)) - p["a_multiplier"] * p["a_zero_point"] - p["b_multiplier"] * p["b_zero_point"]
        b = (b + 2 ** 31) % 2 ** 32 - 2 ** 31
        if b != p["bias"]:
            v.append("bias!=init")
    return v


def compare_case(got, exp, rec):
    """list of problems of one reproduced case against the recorded expectation (exp) and cex.json record (rec)"""
    pr = []
    if not got["levels_consistent"]:
        pr.append("outputs differ between optimisation levels")
    for k in ("avx2_sha256", "neon_sha256", "dump_len"):
        if got[k] != exp[k]:
            pr.append("%s: %s != expected %s" % (k, got[k], exp[k]))
    if got["first_diff"] != rec["first_diff"]:
        pr.append("first_diff %s != recorded %s" % (got["first_diff"], rec["first_diff"]))
    viol = init_violations(rec["params"])
    if got["first_diff"] is not None and not viol:
        pr.append("kernels differ INSIDE the init image (would contradict condition C2)")
    if exp.get("must_differ") and got["first_diff"] is None:
        pr.append("expected counterexample not reproduced")
    return pr
