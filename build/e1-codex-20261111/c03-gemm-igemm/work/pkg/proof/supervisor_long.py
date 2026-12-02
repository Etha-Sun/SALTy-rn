#!/usr/bin/env python3
"""Supervisor-only long generation replay; default only rebuilds and prepares."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

P=Path(__file__).resolve().parents[1]


def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--target',required=True)
    ap.add_argument('--run-dir',type=Path,required=True)
    ap.add_argument('--jobs',type=int,default=32)
    ap.add_argument('--seconds',type=int,default=21600)
    ap.add_argument('--memory-gib',type=int,choices=[64],default=64)
    ap.add_argument('--execute',action='store_true',help='Supervisor runs this for budgets over two hours')
    a=ap.parse_args();assert a.jobs==32 and 1<=a.seconds<=86400
    d=a.run_dir.resolve();d.mkdir(parents=True,exist_ok=False)
    targets=json.loads((P/'proof/generation-targets.json').read_text());target=targets[a.target]
    ledger=json.loads((P/'ledger.json').read_text())
    for name,digest in ledger['external_tools'].items():assert sha(Path(name))==digest,name
    for line in (P/'vendor/intrinsics-v1.6.6/SHA256SUMS').read_text().splitlines():
        digest,name=line.split(maxsplit=1);assert sha(P/'vendor/intrinsics-v1.6.6'/name)==digest
    commands=[]
    def prepare(cmd,label):
        tick=time.monotonic();r=subprocess.run(cmd,capture_output=True,text=True,timeout=300)
        (d/(label+'.log')).write_text(r.stdout+r.stderr)
        commands.append(dict(argv=cmd,rc=r.returncode,seconds=time.monotonic()-tick,log=label+'.log'))
        return r.returncode
    assert prepare([sys.executable,str(P/'proof/prepare_original.py'),'--jobs','32','--run-dir',str(d/'lowering')],'lowering')==0
    build=[sys.executable,str(P/'proof'/target['builder']),'--jobs','32','--lowering-dir',str(d/'lowering'),
           '--run-dir',str(d/'unit'),'--seconds','7000',*target['builder_args']]
    assert prepare(build,'annotations')==3
    prepared=json.loads((d/'unit/prepared-status.json').read_text());assert sha(d/'unit/unit.c')==target['unit_sha256']
    qcp=prepared['qcp_argv'][:];qcp[qcp.index('/usr/bin/timeout')+2]=str(a.seconds)
    memory_bytes=a.memory_gib*1024**3
    qcp[qcp.index('/usr/bin/prlimit')+1]='--as='+str(memory_bytes)
    st=dict(argv=[sys.executable,*sys.argv],jobs=32,rc=3,partial=True,formal_complete=False,
        manual_patch_unsigned=False,scope=target['scope'],unit_sha256=target['unit_sha256'],
        commands=commands,qcp_argv=qcp,qcp_seconds=a.seconds,qcp_memory_bytes=memory_bytes,
        qcp_executed=False,prepared=True,source_rebuilt_from_pinned_tool=True)
    (d/'prepared-status.json').write_text(json.dumps(st,indent=2)+'\n')
    if not a.execute:
        print('Prepared only; QCP not executed. Long command belongs to supervisor.');return 3
    begin=time.monotonic();st['qcp_executed']=True
    (d/'execution-status.json').write_text(json.dumps(dict(st,running=True),indent=2)+'\n')
    try:
        with (d/'qcp.stdout').open('w')as out,(d/'qcp.stderr').open('w')as err:
            r=subprocess.run(qcp,stdout=out,stderr=err,timeout=a.seconds+30)
        st['qcp_rc']=r.returncode
    except subprocess.TimeoutExpired:st['qcp_rc']=124
    finally:
        st.update(seconds=time.monotonic()-begin,generation_complete=st.get('qcp_rc')==0,
                  rc=3 if st.get('qcp_rc')==0 else 1,running=False)
        st['log_sha256']={name:sha(d/name)for name in ['qcp.stdout','qcp.stderr']if(d/name).exists()}
        (d/'generation-status.json').write_text(json.dumps(st,indent=2)+'\n')
    print('generation_complete',st['generation_complete'],'formal_complete remains false');return st['rc']


if __name__=='__main__':sys.exit(main())
