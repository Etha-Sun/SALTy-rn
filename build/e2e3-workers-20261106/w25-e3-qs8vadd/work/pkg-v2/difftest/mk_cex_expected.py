#!/usr/bin/env python3
"""One-off generator (NOT called by proof/check.py) of difftest/cex-expected.json: the expected output hashes of the original kernels on the
records of difftest/cex.json.  cex.json is the older independent record (written by cex.py on 2026-11-07); this script asserts that the
first differing element reproduced now equals the one recorded there, so the expectation is not circular.
usage: mk_cex_expected.py <workdir>"""
import json, os, sys
W = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, W)
import cexlib as L

work = os.path.abspath(sys.argv[1])
os.makedirs(work, exist_ok=True)
bins = L.build(os.path.join(W, "..", "impl"), os.path.join(W, "dt.c"), work)
cex = json.load(open(os.path.join(W, "cex.json")))
out = []
for rec in cex:
    r = L.run_case(bins, rec["params"], work)
    assert r["first_diff"] == rec["first_diff"], (rec["label"], r["first_diff"], rec["first_diff"])
    assert r["levels_consistent"]
    out.append({"label": rec["label"], "relaxed": rec["relaxed"], "avx2_sha256": r["avx2_sha256"], "neon_sha256": r["neon_sha256"],
                "dump_len": r["dump_len"], "must_differ": rec["first_diff"] is not None})
    print(rec["label"], "differ" if rec["first_diff"] else "equal", flush=True)
json.dump(out, open(os.path.join(W, "cex-expected.json"), "w"), indent=1)
