#!/usr/bin/env python3
"""Differential test of the named Coq lane functions against the real instructions.
usage: run.py N [--jobs 32] [--only avx|neon]
 - generates the harnesses and one Coq file per function (gen.py),
 - builds hw_avx (host gcc -mavx2, -O1 and -O0) and hw_neon (zig cc aarch64, -O1, run under qemu-aarch64),
 - compiles/evaluates every D_<fn>.v with coqc (parallel), parses the printed Z hash,
 - compares per function with the hardware hash, writes result.json."""
import argparse, json, os, re, shutil, subprocess, sys, concurrent.futures as cf, time

W = os.path.dirname(os.path.abspath(__file__))
ROOT = "/srv/home/yuechunsun/tools/lean"
ENV = ROOT + "/.local/qcp/env-exec.sh"
TOOLS = ROOT + "/research/sol-pipeline-comparison-20261030/tools"
ZIG = TOOLS + "/ziglang/zig"
QEMU = TOOLS + "/qemu-aarch64-static"
GEN = os.path.join(W, "gen")   # default; overridden by --outdir (the gate regenerates everything in its work directory)
C = os.path.join(W, "..")

def sh(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)

def coq_one(args):
    name, lib = args
    gen = GEN
    t0 = time.time()
    r = sh(["timeout", "7200", "prlimit", "--as=34359738368", ENV, "coqc", "-R", os.path.join(gen, "lib"), "", "D_%s.v" % name], cwd=gen)
    m = re.search(r"=\s*(\d+)\s*:\s*Z", r.stdout)
    return name, (int(m.group(1)) if m else None), r.returncode, r.stderr[-300:], round(time.time() - t0, 1)

def hw(cmd, n):
    r = sh(cmd + [str(n)])
    out = {}
    for line in r.stdout.splitlines():
        k, v = line.split()
        out[k] = int(v)
    return r.returncode, out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int); ap.add_argument("--jobs", type=int, default=32)
    ap.add_argument("--only", default=None)
    ap.add_argument("--outdir", default=None, help="directory for generated sources, binaries and result.json (default: next to this script)")
    a = ap.parse_args()
    global GEN
    resdir = W
    if a.outdir:
        resdir = os.path.abspath(a.outdir)
        GEN = os.path.join(resdir, "gen")
        os.makedirs(GEN, exist_ok=True)
    sh(["python3", os.path.join(W, "gen.py"), GEN, str(a.n)])
    # compile the named-function libraries the D_*.v files import (fresh .vo in <outdir>/gen/lib; nothing is taken from an earlier build)
    lib = os.path.join(GEN, "lib")
    os.makedirs(lib, exist_ok=True)
    for sub, f in (("common", "LaneBase"), ("avx", "AvxLists"), ("neon", "NeonLists")):
        shutil.copy(os.path.join(C, sub, f + ".v"), os.path.join(lib, f + ".v"))
    for f in ("LaneBase", "AvxLists", "NeonLists"):
        r = sh(["timeout", "7200", "prlimit", "--as=34359738368", ENV, "coqc", "-R", ".", "", f + ".v"], cwd=lib)
        if r.returncode:
            print("library compile failed:", f, r.stdout[-400:], r.stderr[-400:])
            sys.exit(2)
    funcs = json.load(open(GEN + "/funcs.json"))
    res = {"N": a.n, "functions": {}}
    hws = {}
    # hardware sides
    sh(["gcc", "-O1", "-mavx2", GEN + "/hw_avx.c", "-o", GEN + "/hw_avx_O1"])
    sh(["gcc", "-O0", "-mavx2", GEN + "/hw_avx.c", "-o", GEN + "/hw_avx_O0"])
    r = sh([ZIG, "cc", "-target", "aarch64-linux-musl", "-O1", "-static", GEN + "/hw_neon.c", "-o", GEN + "/hw_neon_O1"])
    if r.returncode: print(r.stderr[:2000]); sys.exit(2)
    rc1, avx1 = hw([GEN + "/hw_avx_O1"], a.n)
    rc0, avx0 = hw([GEN + "/hw_avx_O0"], a.n)
    rcn, neon1 = hw([QEMU, GEN + "/hw_neon_O1"], a.n)
    print("hw rc", rc1, rc0, rcn, flush=True)
    jobs = []
    if a.only in (None, "avx"): jobs += [(f, "avx") for f in funcs["avx"]]
    if a.only in (None, "neon"): jobs += [(f, "neon") for f in funcs["neon"]]
    bad = 0
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        for name, val, rc, err, secs in ex.map(coq_one, jobs):
            isavx = name.startswith("avx_")
            hwv = [avx1.get(name), avx0.get(name)] if isavx else [neon1.get(name)]
            ok = val is not None and all(h == val for h in hwv)
            res["functions"][name] = {"coq": val, "hw": hwv, "ok": ok, "coq_rc": rc, "coq_seconds": secs}
            if not ok:
                bad += 1; print("MISMATCH", name, val, hwv, err, flush=True)
            else:
                print("ok", name, secs, flush=True)
    import hashlib
    res["generated_sha256"] = {f: hashlib.sha256(open(os.path.join(GEN, f), "rb").read()).hexdigest()
                               for f in sorted(os.listdir(GEN)) if f.endswith((".v", ".c", ".json")) and not f.endswith("vo")}
    res["mismatches"] = bad
    res["cases_per_function"] = a.n
    res["total_cases"] = a.n * len(jobs)
    json.dump(res, open(os.path.join(resdir, "result.json" if a.only is None else "result-%s.json" % a.only), "w"), indent=1)
    print("functions", len(jobs), "mismatches", bad)
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
