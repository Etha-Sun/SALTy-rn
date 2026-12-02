#!/usr/bin/env python3
"""Differential driver: NEON ld64 u32 (qemu-aarch64, -O0/-O2) vs AVX2 mul32 ld64 u16 (host, -O0/-O2/-O3).
usage: run.py --mode reach|wild --shards N --per-shard M [--maxb 80] [--jobs 32] [--seed0 0] [--out result-<mode>.json]
Every binary of one shard sees the same parameter file; hashes (one per parameter record) must agree across all
five binaries.  Mismatching records are re-run in detail to report the first differing element."""
import argparse, json, os, struct, subprocess, sys, concurrent.futures as cf, time

W = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(W, "bin")
QEMU = "/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools/qemu-aarch64-static"
SCR = os.path.join(W, "..", "scratch", "dt")
os.makedirs(SCR, exist_ok=True)
SIDES = [("avx2_O0", [os.path.join(BIN, "dt_avx2_O0")]), ("avx2_O2", [os.path.join(BIN, "dt_avx2_O2")]),
         ("avx2_O3", [os.path.join(BIN, "dt_avx2_O3")]),
         ("neon_O0", [QEMU, os.path.join(BIN, "dt_neon_O0")]), ("neon_O2", [QEMU, os.path.join(BIN, "dt_neon_O2")])]
REC = 24

def shard(args):
    mode, seed, per, maxb = args
    pf = f"{SCR}/{mode}-{seed}.params"
    subprocess.check_call([os.path.join(BIN, "gen_params"), mode, str(seed), str(per), pf])
    hs = {}
    for name, cmd in SIDES:
        hf = f"{SCR}/{mode}-{seed}.{name}.h"
        r = subprocess.run(cmd + [pf, hf, str(maxb)], capture_output=True)
        if r.returncode != 0:
            return {"seed": seed, "error": f"{name} rc={r.returncode} {r.stderr[:200]!r}"}
        hs[name] = open(hf, "rb").read()
        os.unlink(hf)
    recs = open(pf, "rb").read()
    bad = []
    n = len(recs) // REC
    ref = hs["avx2_O2"]
    for i in range(n):
        vals = {k: v[8 * i:8 * i + 8] for k, v in hs.items()}
        if len(set(vals.values())) != 1:
            bad.append({"idx": i, "params": recs[REC * i:REC * i + REC].hex(),
                        "agree": {k: v.hex() for k, v in vals.items()}})
    os.unlink(pf)
    return {"seed": seed, "n": n, "bad": bad}

def decode(h):
    b = bytes.fromhex(h)
    azp, bzp = struct.unpack("<bb", b[0:2])
    bias, am, bm, sh = struct.unpack("<iiii", b[4:20])
    ozp, mn, mx = struct.unpack("<hbb", b[20:24])
    return dict(a_zero_point=azp, b_zero_point=bzp, bias=bias, a_multiplier=am, b_multiplier=bm, shift=sh,
                output_zero_point=ozp, output_min=mn, output_max=mx)

def first_diff(rec_hex, maxb):
    """Dump all outputs of that record from avx2_O2 and neon_O2, return the first differing (group-local) element."""
    pf = f"{SCR}/one.{os.getpid()}.params"
    open(pf, "wb").write(bytes.fromhex(rec_hex))
    outs = {}
    for name, cmd in (SIDES[1], SIDES[4]):
        r = subprocess.run(cmd + [pf, "/dev/null", str(maxb), "0"], capture_output=True)
        outs[name] = r.stdout
    os.unlink(pf)
    a, n = outs["avx2_O2"], outs["neon_O2"]
    for i in range(min(len(a), len(n))):
        if a[i] != n[i]:
            return {"offset_in_dump": i, "avx2": a[i] - 256 if a[i] > 127 else a[i], "neon": n[i] - 256 if n[i] > 127 else n[i],
                    "in_group1": i < 65536, "pair_a_b": ((i & 255) - (256 if (i & 255) > 127 else 0),
                                                         ((i >> 8) & 255) - (256 if ((i >> 8) & 255) > 127 else 0)) if i < 65536 else None}
    return None

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", default="reach"); ap.add_argument("--shards", type=int, default=8)
    ap.add_argument("--per-shard", type=int, default=500); ap.add_argument("--maxb", type=int, default=80)
    ap.add_argument("--jobs", type=int, default=32); ap.add_argument("--seed0", type=int, default=0)
    ap.add_argument("--out", default=None)
    a = ap.parse_args()
    t0 = time.time()
    jobs = [(a.mode, a.seed0 + k, a.per_shard, a.maxb) for k in range(a.shards)]
    total = 0; bad = []; errs = []
    with cf.ProcessPoolExecutor(a.jobs) as ex:
        for r in ex.map(shard, jobs):
            if "error" in r:
                errs.append(r); continue
            total += r["n"]
            for b in r["bad"]:
                b["seed"] = r["seed"]; bad.append(b)
    per_rec_elems = 65536 + sum(range(1, a.maxb + 1)) + sum([65535, 65529, 65528, 65527, 65521, 65505, 65504, 65503, 39999, 4097, 4111, 1000, 33, 47, 63, 65])
    res = {"mode": a.mode, "param_records": total, "elements_per_record": per_rec_elems,
           "elements_total": total * per_rec_elems, "binaries": [n for n, _ in SIDES],
           "mismatching_records": len(bad), "errors": errs, "seconds": round(time.time() - t0, 1)}
    ex_list = []
    for b in bad[:12]:
        d = decode(b["params"]); d["first_diff"] = first_diff(b["params"], a.maxb); d["seed"] = b["seed"]; d["idx"] = b["idx"]
        d["hash_agree_classes"] = b["agree"]
        ex_list.append(d)
    res["examples"] = ex_list
    # classification of ALL mismatching records by param properties
    cls = {"shift<12": 0, "shift>30": 0, "|mult|>2^21": 0, "bias!=init": 0, "inside_init_image": 0}
    for b in bad:
        d = decode(b["params"])
        rnd = 1 << (d["shift"] - 1) if 1 <= d["shift"] <= 31 else None
        c = False
        if d["shift"] < 12: cls["shift<12"] += 1; c = True
        if d["shift"] > 30: cls["shift>30"] += 1; c = True
        if abs(d["a_multiplier"]) > 2**21 or abs(d["b_multiplier"]) > 2**21: cls["|mult|>2^21"] += 1; c = True
        if rnd is not None:
            bi = rnd - d["a_multiplier"] * d["a_zero_point"] - d["b_multiplier"] * d["b_zero_point"]
            bi = (bi + 2**31) % 2**32 - 2**31
            if bi != d["bias"]: cls["bias!=init"] += 1; c = True
        if not c: cls["inside_init_image"] += 1
    res["mismatch_classes"] = cls
    if a.out:
        json.dump(res, open(a.out, "w"), indent=1)
    print(json.dumps(res, indent=1)[:3500])
    return 1 if (errs or (a.mode == "reach" and bad)) else 0

if __name__ == "__main__":
    sys.exit(main())
