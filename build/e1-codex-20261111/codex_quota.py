#!/usr/bin/env python3
"""Print the latest Codex weekly used_percent seen in ~/.codex/sessions (rate_limits.primary). -1 if unknown."""
import json,glob,os
fs=sorted(glob.glob(os.path.expanduser(os.environ.get('CODEX_HOME','~/.codex')+'/sessions/2026/*/*/*.jsonl')),key=os.path.getmtime)[-40:]
best=(0,-1.0,None)
for f in fs:
    for l in open(f,errors='replace'):
        if '"used_percent"' not in l: continue
        try: d=json.loads(l)
        except: continue
        s=json.dumps(d); i=s.find('"primary": {')
        if i<0: continue
        try:
            p=json.loads(s[i+11:s.index('}',i)+1])
            t=os.path.getmtime(f)
            if t>=best[0]: best=(t,p['used_percent'],p.get('resets_at'))
        except Exception: pass
print(json.dumps({'used_percent':best[1],'resets_at':best[2],'file_mtime':best[0]}))
