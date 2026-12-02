#!/usr/bin/env python3
"""Independently query recompiled legacy proof exports; no current C claim."""
import argparse
import concurrent.futures as cf
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time
P=Path(__file__).resolve().parents[1]

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--replay-dir',type=Path,required=True)
    ap.add_argument('--run-dir',type=Path,required=True)
    ap.add_argument('--jobs',type=int,default=32)
    a=ap.parse_args();assert a.jobs==32
    replay=a.replay_dir.resolve();d=a.run_dir.resolve();d.mkdir(parents=True,exist_ok=False)
    state=json.loads((replay/'status.json').read_text());assert state['replay_passed']
    allow={x.split('#',1)[0].strip() for x in (P/'proof/assumptions-allowlist.txt').read_text().splitlines()};allow.discard('')
    tasks=[];hashes={}
    for root in state['roots']:
        f=replay/'coq'/Path(*root.split('.')).with_suffix('.v')
        hashes[root]=hashlib.sha256(f.read_bytes()).hexdigest()
        fields=re.findall(r'^Definition (proof_of_\w+)\s*:',f.read_text(),re.M);assert fields
        tasks.extend((root,fields[i:i+16])for i in range(0,len(fields),16))
    st=dict(argv=[sys.executable,*sys.argv],jobs=32,rc=1,partial=True,formal_complete=False,
            scope='independent assumptions of historical propositions recompiled with current library; not current C goals',
            root_source_sha256=hashes,queries=sum(len(fs)for _,fs in tasks),audits=[],commands=[])
    start=time.monotonic()
    def run(cmd,label):
        tick=time.monotonic()
        try:
            r=subprocess.run(cmd,cwd=d,capture_output=True,text=True,timeout=270);rc=r.returncode;log=r.stdout+r.stderr
        except subprocess.TimeoutExpired as e:
            rc=124;log=(e.stdout or b'').decode(errors='replace')+(e.stderr or b'').decode(errors='replace')
        (d/(label+'.log')).write_text(log)
        return dict(argv=cmd,rc=rc,seconds=time.monotonic()-tick,log=label+'.log')
    def one(task):
        number,(root,fields)=task;label='Audit'+str(number);f=d/(label+'.v')
        prefix='Require Import '+root+'.\nSet Printing All.\n'
        f.write_text(prefix+''.join('Print Assumptions '+root+'.VC_Correctness.'+p+'.\n'for p in fields))
        r=run(state['base_argv']+[str(f)],label);records=[r];log=(d/r['log']).read_text()
        names={m[1]for line in log.splitlines()if(m:=re.match(r'^(\S+)\s*:',line))and not line.startswith('Axioms')}
        aliases={}
        for n in names-allow:
            matches=[q for q in allow if q.endswith('.'+n)]
            if len(matches)==1:aliases[n]=matches[0]
        valid=r['rc']==0
        if aliases:
            f=d/(label+'_Names.v');f.write_text(prefix+''.join('Check (eq_refl '+n+' : '+n+' = '+q+').\n'for n,q in sorted(aliases.items())))
            r=run(state['base_argv']+[str(f)],label+'_Names');records.append(r);valid&=r['rc']==0
        names={aliases.get(n,n)for n in names}
        valid&=not names-allow and 'addr_of_arrow_field_inv'not in log
        valid&=log.count('Axioms:')+log.count('Closed under the global context')==len(fields)
        return dict(root=root,fields=fields,passed=bool(valid),axioms=sorted(names),verified_name_aliases=aliases),records
    with cf.ThreadPoolExecutor(max_workers=32)as pool:
        for result,commands in pool.map(one,enumerate(tasks)):
            st['audits'].append(result);st['commands'].extend(commands)
    st.update(assumptions_passed=all(x['passed']for x in st['audits']),seconds=time.monotonic()-start)
    st['rc']=3 if st['assumptions_passed']else 1
    (d/'status.json').write_text(json.dumps(st,indent=2)+'\n');print('reuse assumptions',st['assumptions_passed'],'queries',st['queries']);return st['rc']
if __name__=='__main__':sys.exit(main())
