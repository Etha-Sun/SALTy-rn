#!/usr/bin/env python3
"""Audit historical and current proof fields with independent STANDARD queries."""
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
    ap.add_argument('--bundle',choices=['neon','igemm'],default='igemm')
    a=ap.parse_args();assert a.jobs==32
    replay=a.replay_dir.resolve();d=a.run_dir.resolve();d.mkdir(parents=True,exist_ok=False)
    bundle=P/('proof/reuse-'+a.bundle);manifest=json.loads((bundle/'manifest.json').read_text())
    basis=json.loads((replay/'status.json').read_text())
    for module,entry in manifest['modules'].items():
        assert basis['modules'][module]['sha256']==entry['sha256']
        assert hashlib.sha256((bundle/entry['source']).read_bytes()).hexdigest()==entry['sha256']
        assert hashlib.sha256((replay/entry['source']).read_bytes()).hexdigest()==entry['sha256']
    assert basis['replay_passed']
    exports={'historical::'+p:c for p,c in manifest.get('fields',{}).items()}
    exports.update({'current::'+p:c for p,c in manifest.get('current_fields',{}).items()})
    fields=sorted(exports);assert fields
    allow={line.split('#',1)[0].strip()for line in (P/'proof/assumptions-allowlist.txt').read_text().splitlines()};allow.discard('')
    base=basis['base_argv']+['-Q',str(d),'C03IgemmAudit']
    st=dict(argv=[sys.executable,*sys.argv],jobs=32,partial=True,formal_complete=False,rc=1,
        scope='independent assumptions of historical support and current actual fields, counted separately',bundle=a.bundle,fields=len(fields),historical_fields=len(manifest.get('fields',{})),current_fields=len(manifest.get('current_fields',{})),commands=[],audits=[],
        replay_state_sha256=hashlib.sha256((replay/'status.json').read_bytes()).hexdigest(),
        bundle_manifest_sha256=hashlib.sha256((bundle/'manifest.json').read_bytes()).hexdigest())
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
        text=''.join('Require '+exports[prop].rsplit('.',1)[0]+'.\n'for prop in batch)+'Set Printing All.\n'
        for prop in batch:
            if prop.startswith('current::'):
                current_type=manifest['current_generation']['adapted_goal_module']+'.'+prop.split('::',1)[1]
                text+='Definition type_check_'+prop.split('::',1)[1]+' : '+current_type+' := '+exports[prop]+'.\n'
            text+='Print Assumptions '+exports[prop]+'.\n'
        file.write_text(text);r=command(base+[str(file)],label);records=[r];log=(d/r['log']).read_text()
        names={m.group(1)for line in log.splitlines()if(m:=re.match(r'^(\S+)\s*:',line))and not line.startswith('Axioms')}
        aliases={}
        for name in names-allow:
            options=[q for q in allow if q.endswith('.'+name)]
            if len(options)==1:aliases[name]=options[0]
        valid=r['rc']==0
        if aliases:
            alias=d/(label+'_Names.v');alias.write_text(''.join('Require '+exports[p].rsplit('.',1)[0]+'.\n'for p in batch)+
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
