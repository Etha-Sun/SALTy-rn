#!/usr/bin/env python3
"""Exit (wake supervisor) on: FINISHED codex run; HUNG (no event 150 min); QUOTA crossing 30/40/48 percent used."""
import json,os,sys,time,subprocess
from pathlib import Path
ROOT=Path(__file__).resolve().parent; STATE=ROOT/'.watch-state.json'
seen=set(map(tuple,json.loads(STATE.read_text()))) if STATE.exists() else set()
def quota():
    try: return json.loads(subprocess.run([sys.executable,str(ROOT/'codex_quota.py')],capture_output=True,text=True).stdout)
    except Exception: return {'used_percent':-1}
while True:
    hits=[]
    for meta in sorted(ROOT.glob('c*/runs/run*/meta.json')):
        run=meta.parent; key=str(run.relative_to(ROOT))
        try: m=json.loads(meta.read_text())
        except ValueError: continue
        later=any(p.name>run.name for p in run.parent.glob('run*'))
        if 'exit_code' in m:
            if (key,'FINISHED') not in seen and not later: hits.append((key,'FINISHED',f"exit_code={m['exit_code']}"))
            continue
        ev=run/'events.jsonl'
        unit=f"e1c-{run.parent.parent.name}-{run.name}.scope"
        import subprocess as _sp
        active=_sp.run(['systemctl','--user','is-active','-q',unit]).returncode==0
        if not active:
            if ev.exists() and (key,'FINISHED') not in seen and not later and (time.time()-ev.stat().st_mtime)<1800:
                hits.append((key,'FINISHED','exit_code=unknown (scope ended)'))
            continue
        if ev.exists() and not later and (time.time()-ev.stat().st_mtime)/60>=150 and (key,'HUNG') not in seen:
            hits.append((key,'HUNG','no events 150 min'))
    q=quota(); u=q.get('used_percent',-1)
    started=q.get('file_mtime',0) > float(os.environ.get('E1_QUOTA_EPOCH','0'))
    for th in (30,40,48):
        if started and u>=th and (f'q{th}','QUOTA') not in seen: hits.append((f'q{th}','QUOTA',f'used {u}%'))
    if hits:
        for k,r,i in hits: print(f'{r}: {k} ({i})'); seen.add((k,r))
        STATE.write_text(json.dumps(sorted(seen))); sys.exit(0)
    time.sleep(120)
