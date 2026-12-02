#!/usr/bin/env python3
"""Fresh review of the MSG-38 witness/helper/comparator closure only; always partial."""
from pathlib import Path
import argparse,json,sys,time
import kernel_replay,check
p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,choices=[32],default=32);p.add_argument('--run-dir',type=Path,required=True);o=p.parse_args();rd=o.run_dir.resolve();rd.mkdir(exist_ok=False);st=dict(argv=[sys.executable,*sys.argv],jobs=32,partial=True,rc=1,formal_package_gate=False,phase='running');kernel_replay.write(rd/'status.json',st)
try:
 check.pins();m=json.loads((check.P/'proof/kernel/manifest.json').read_text());roots=[f'C04SymCmp{v}.CompleteCall'for v in [128,256,512]]+[f'C04Witness.ActualEntry{v}'for v in [128,256,512]]+['C04Witness.Helpers','C04Witness.Numerical'];r=kernel_replay.coq_replay(rd/'Coq',m,32,roots);st.update(rc=3,phase='finished',fresh_compiled=r['compiled'],new_closure_checked=True)
except Exception as e:st.update(error=repr(e),phase='failed')
kernel_replay.write(rd/'status.json',st);print('New closure review partial rc',st['rc'],flush=True);sys.exit(st['rc'])
