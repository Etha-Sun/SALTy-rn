#!/usr/bin/env python3
"""Independent STANDARD queries for successfully compiled actual VC fields."""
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
    ap.add_argument('--proof-dir',type=Path,required=True)
    ap.add_argument('--replay-dir',type=Path,required=True)
    ap.add_argument('--run-dir',type=Path,required=True)
    ap.add_argument('--jobs',type=int,default=32)
    a=ap.parse_args();assert a.jobs==32
    proofdir=a.proof_dir.resolve();replay=a.replay_dir.resolve();d=a.run_dir.resolve();d.mkdir(parents=True,exist_ok=False)
    source=json.loads((proofdir/'status.json').read_text());basis=json.loads((replay/'status.json').read_text())
    assert basis['replay_passed']
    fields=source['compiled'];assert fields
    allow={line.split('#',1)[0].strip()for line in (P/'proof/assumptions-allowlist.txt').read_text().splitlines()};allow.discard('')
    namespace='C03ActualNeon';base=basis['base_argv']+['-Q',str(proofdir),namespace,'-Q',str(d),'C03ActualAudit']
    st=dict(argv=[sys.executable,*sys.argv],jobs=32,partial=True,formal_complete=False,rc=1,
        scope='independent assumptions of actual compiled C VC fields',fields=len(fields),commands=[],audits=[],
        actual_proof_state_sha256=hashlib.sha256((proofdir/'status.json').read_bytes()).hexdigest(),
        proof_source_sha256={p:hashlib.sha256((proofdir/('VC_'+p+'.v')).read_bytes()).hexdigest()for p in fields})
    start=time.monotonic()
    def command(cmd,label):
        tick=time.monotonic()
        try:
            r=subprocess.run(cmd,cwd=d,capture_output=True,text=True,timeout=270);rc=r.returncode;log=r.stdout+r.stderr
        except subprocess.TimeoutExpired as exc:
            rc=124;log=(exc.stdout or b'').decode(errors='replace')+(exc.stderr or b'').decode(errors='replace')
        (d/(label+'.log')).write_text(log)
        return dict(argv=cmd,rc=rc,seconds=time.monotonic()-tick,log=label+'.log')
    def one(task):
        number,batch=task;label='Audit'+str(number);file=d/(label+'.v')
        text=''.join('Require Import '+namespace+'.VC_'+prop+'.\n'for prop in batch)+'Set Printing All.\n'
        text+=''.join('Print Assumptions '+namespace+'.VC_'+prop+'.'+source['mapping'][prop]['new_proof']+'.\n'for prop in batch)
        file.write_text(text);r=command(base+[str(file)],label);records=[r];log=(d/r['log']).read_text()
        names={m.group(1)for line in log.splitlines()if(m:=re.match(r'^(\S+)\s*:',line))and not line.startswith('Axioms')}
        aliases={}
        for name in names-allow:
            options=[q for q in allow if q.endswith('.'+name)]
            if len(options)==1:aliases[name]=options[0]
        valid=r['rc']==0
        if aliases:
            alias=d/(label+'_Names.v');alias.write_text(''.join('Require Import '+namespace+'.VC_'+p+'.\n'for p in batch)+
                ''.join('Check (eq_refl '+short+' : '+short+' = '+qualified+').\n'for short,qualified in sorted(aliases.items())))
            result=command(base+[str(alias)],label+'_Names');records.append(result);valid&=result['rc']==0
        names={aliases.get(name,name)for name in names}
        valid&=log.count('Axioms:')+log.count('Closed under the global context')==len(batch)
        valid&=not names-allow and 'addr_of_arrow_field_inv'not in log
        return dict(batch=number,fields=batch,passed=bool(valid),axioms=sorted(names),verified_name_aliases=aliases),records
    batches=[fields[i:i+8]for i in range(0,len(fields),8)]
    with cf.ThreadPoolExecutor(max_workers=32)as pool:
        for result,commands in pool.map(one,enumerate(batches)):
            st['audits'].append(result);st['commands'].extend(commands)
    st['assumptions_passed']=all(x['passed']for x in st['audits'])
    st.update(rc=3 if st['assumptions_passed']else 1,seconds=time.monotonic()-start)
    (d/'status.json').write_text(json.dumps(st,indent=2)+'\n')
    print('actual field assumptions',st['assumptions_passed'],'fields',len(fields));return st['rc']


if __name__=='__main__':sys.exit(main())
