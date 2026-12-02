#!/usr/bin/env python3
"""Collect supervisor-recheck gate time from status.json files (depth<=3 under rechecks/). Read-only."""
import glob,json,os
R='/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/rechecks'
fs=set()
for p in ('*/status.json','*/*/status.json','*/*/*/status.json'):
    fs|=set(glob.glob(f'{R}/{p}'))
out=[]
for f in sorted(fs):
    try:d=json.load(open(f))
    except Exception as e: continue
    if not isinstance(d,dict): continue
    rel=os.path.relpath(f,R)
    if rel.startswith('e1') or rel.startswith('lib') or rel.startswith('w30') or rel.startswith('w31') or rel.startswith('w32') or rel.startswith('axiom'): continue
    out.append(dict(path=rel,package=d.get('package'),schema=d.get('schema'),verdict=d.get('verdict'),passed=d.get('passed'),rc=d.get('rc'),
        partial=d.get('partial'),seconds=d.get('seconds'),n_gates=d.get('n_gates'),jobs=d.get('jobs'),
        stages={k:(v.get('seconds') if isinstance(v,dict) else v) for k,v in (d.get('stages_done') or {}).items()} if isinstance(d.get('stages_done'),dict) else None,
        keys=[k for k in d if k not in('gates',)] if d.get('seconds') is None else None))
json.dump(out,open('rechecks-status.json','w'),indent=1)
for o in out: print(o['path'],o['package'],o['verdict'],o['passed'],o['rc'],o['seconds'],o['n_gates'])
