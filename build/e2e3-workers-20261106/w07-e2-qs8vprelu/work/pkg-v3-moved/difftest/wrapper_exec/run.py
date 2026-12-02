#!/usr/bin/env python3
"""Wrapper/lowering execution test (gate rule 6: a helper that has a C body and is used through a contract is executed, not only modelled).

For each ISA the kernel produced by the rule tool (proof/lowered/<isa>/...), compiled WITH the tool's own pointer-form wrapper
header (static inline functions and macros whose bodies are the code under test), is run against the original kernel on
random inputs (int8 / wide int32 zero points satisfying C-010, float multipliers incl. NaN/Inf/denormal, batch 1..299 and
random).  The output bytes (and the bytes past `batch`) must be identical.
  x86: native gcc -mavx2, with -DQCP_XC_ALIASCHECK (aliased vector resources abort the run)
  rvv: zig cc riscv64, qemu-riscv64 7.2 and 11.1.3, VLEN 128/256/512
Not a proof; evidence that the lowering and the wrapper bodies preserve the behaviour of the original.
usage: run.py --pkg <package dir> --lowered <dir containing x86/ and rvv/ tool outputs> --out <dir> [--cases N]
Result: <out>/wrapper-exec.json"""
import argparse, json, os, subprocess, sys

T = "/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools"
ZIG = T + "/ziglang/zig"
QEMUS = {"qemu-7.2": T + "/qemu-riscv64-static", "qemu-11.1.3": T + "/qemu-11.1.3-dl/x/usr/bin/qemu-riscv64"}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pkg", required=True)
    ap.add_argument("--lowered", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--cases", type=int, default=20000)
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    inc = os.path.join(a.pkg, "proof", "units", "avx2", "include")  # stub XNNPACK headers (quoted includes only: -iquote)
    harness = os.path.join(a.pkg, "difftest", "wrapper_exec", "wx_harness.c")
    res = {"cases": a.cases}
    ok = True
    # ---- x86
    xl = os.path.join(a.lowered, "x86")
    xo = a.out
    cf = ["gcc", "-O1", "-mavx2", "-msse4.1", "-include", "immintrin.h", "-iquote", inc]
    steps = [cf + ["-c", os.path.join(a.pkg, "impl", "qs8-vprelu-avx2-u16.c"), "-Dxnn_qs8_vprelu_ukernel__avx2_u16=orig_kernel", "-o", xo + "/x_orig.o"],
             cf + ["-include", os.path.join(xl, "qcp_x86_ptr_ops.h"), "-DQCP_XC_ALIASCHECK", "-c", os.path.join(xl, "qs8-vprelu-avx2-u16.normalized.c"),
                   "-Dxnn_qs8_vprelu_ukernel__avx2_u16=low_kernel", "-o", xo + "/x_low.o"],
             cf + ["-c", harness, "-DORIG=orig_kernel", "-DLOW=low_kernel", "-o", xo + "/x_h.o"],
             ["gcc", xo + "/x_h.o", xo + "/x_orig.o", xo + "/x_low.o", "-o", xo + "/x_wx"]]
    for s in steps:
        r = subprocess.run(s, capture_output=True, text=True)
        if r.returncode != 0:
            print("wrapper_exec x86 build failed:", " ".join(s), "\n", r.stderr[-2000:])
            return False
    r = subprocess.run([xo + "/x_wx", str(a.cases), "1"], capture_output=True, text=True)
    res["x86"] = {"rc": r.returncode, "out": r.stdout.strip().splitlines()[-1:]}
    ok &= r.returncode == 0 and ("failures 0" in r.stdout)
    # ---- rvv
    rl = os.path.join(a.lowered, "rvv")
    zf = [ZIG, "cc", "-target", "riscv64-linux-musl", "-mcpu=baseline_rv64+v", "-O1", "-static", "-iquote", inc, "-include", os.path.join(inc, "src", "xnnpack", "microparams.h")]
    steps = [zf + ["-c", os.path.join(a.pkg, "target", "qs8-vprelu-rvv-u1v.c"), "-Dxnn_qs8_vprelu_ukernel__rvv_u1v=orig_kernel", "-o", xo + "/r_orig.o"],
             zf + ["-I", rl, "-c", os.path.join(rl, "qs8-vprelu-rvv-u1v.lowered.c"), "-Dxnn_qs8_vprelu_ukernel__rvv_u1v=low_kernel", "-o", xo + "/r_low.o"],
             zf[:-2] + ["-c", harness, "-DORIG=orig_kernel", "-DLOW=low_kernel", "-o", xo + "/r_h.o"],
             zf[:-2] + [xo + "/r_h.o", xo + "/r_orig.o", xo + "/r_low.o", "-o", xo + "/r_wx"]]
    for s in steps:
        r = subprocess.run(s, capture_output=True, text=True)
        if r.returncode != 0:
            print("wrapper_exec rvv build failed:", " ".join(s), "\n", r.stderr[-2000:])
            return False
    res["rvv"] = {}
    for qn, q in QEMUS.items():
        for V in (128, 256, 512):
            r = subprocess.run([q, "-cpu", "rv64,v=true,vlen=%d,vext_spec=v1.0" % V, xo + "/r_wx", str(a.cases // 4), "7"], capture_output=True, text=True)
            res["rvv"]["%s/%d" % (qn, V)] = {"rc": r.returncode, "out": r.stdout.strip().splitlines()[-1:]}
            ok &= r.returncode == 0 and ("failures 0" in r.stdout)
    res["ok"] = ok
    json.dump(res, open(os.path.join(a.out, "wrapper-exec.json"), "w"), indent=1)
    return ok


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
