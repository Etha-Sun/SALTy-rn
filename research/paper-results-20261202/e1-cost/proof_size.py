#!/usr/bin/env python3
"""Per-directory proof-text inventory of a package (read-only).
Usage: proof_size.py OUT.json pkgdir [pkgdir...]
Walk the package, pruning shared infrastructure / evidence dirs (deps, vendor, tools, difftest, cex, history, runs, ...).
For every remaining directory record {n_v: *.v/*.v.inc files, v_lines, n_strat, strat_lines, gen_files, gen_lines}.
Files named *_goal*.v / *_proof_auto*.v (QCP-generated) or larger than 400 KB are counted as 'gen' and not as proof text.
Classification into core vs per-VC happens in extract_e1_cost.py (dir with > 30 .v files => per-VC witness batch)."""
import os,sys,json
PRUNE={'deps','tools-vendor','vendor','tools','difftest','cex','history','runs','.runs','cache','lowered','__pycache__','.git','native','scratch','logs'}
BIG=400_000
def scan(d):
    out={}
    for root,ds,fs in os.walk(d):
        ds[:]=[x for x in ds if x not in PRUNE and not x.startswith('.')]
        r={'n_v':0,'v_lines':0,'n_strat':0,'strat_lines':0,'gen_files':0,'gen_lines':0}
        for f in fs:
            if not f.endswith(('.v','.v.inc','.strategies')): continue
            p=os.path.join(root,f)
            try: sz=os.path.getsize(p)
            except OSError: continue
            if '_goal' in f or '_proof_auto' in f or sz>BIG:
                r['gen_files']+=1
                if sz<=BIG: r['gen_lines']+=sum(1 for _ in open(p,errors='ignore'))
                continue
            n=sum(1 for _ in open(p,errors='ignore'))
            if f.endswith('.strategies'): r['n_strat']+=1; r['strat_lines']+=n
            else: r['n_v']+=1; r['v_lines']+=n
        if any(r.values()): out[os.path.relpath(root,d)]=r
    return out
res={}
for d in sys.argv[2:]:
    res[d]=scan(d); print(d,len(res[d]),flush=True)
json.dump(res,open(sys.argv[1],'w'))
