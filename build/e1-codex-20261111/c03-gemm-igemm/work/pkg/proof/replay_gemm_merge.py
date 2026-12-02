#!/usr/bin/env python3
"""Replay a pinned GEMM merge-entry proof bundle; never claim whole-kernel closure."""
import argparse
import concurrent.futures as cf
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from support import strip_comments

P=Path(__file__).resolve().parents[1]


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--models-dir',type=Path,required=True)
    ap.add_argument('--run-dir',type=Path,required=True)
    ap.add_argument('--jobs',type=int,default=32)
    ap.add_argument('--execute',action='store_true')
    ap.add_argument('--generation',choices=['merge29b'],required=True)
    a=ap.parse_args();assert a.jobs==32
    d=a.run_dir.resolve();d.mkdir(parents=True,exist_ok=False)
    modeldir=a.models_dir.resolve();model=json.loads((modeldir/'status.json').read_text())
    assert model['models_passed'] and not model['failed']
    for entry in model['modules'].values():
        assert hashlib.sha256((modeldir/entry['source']).read_bytes()).hexdigest()==entry['sha256']
    bundle=P/'proof/reuse-rvv-gemm'/a.generation;manifest=json.loads((bundle/'manifest.json').read_text());modules=manifest['modules']
    frozen=manifest['frozen_implementation']
    assert hashlib.sha256((P/frozen['source']).read_bytes()).hexdigest()==frozen['sha256']
    targets=json.loads((P/'proof/generation-targets.json').read_text())
    for v,h in manifest['production_units'].items():assert targets['rvv-gemm-'+v]['unit_sha256']==h
    for v,g in manifest['generations'].items():
        unit=bundle/g['unit_source'];goal=bundle/g['goal_source']
        assert hashlib.sha256(unit.read_bytes()).hexdigest()==g['unit_sha256']
        assert hashlib.sha256(goal.read_bytes()).hexdigest()==g['goal_sha256']
        adapted=bundle/modules[g['adapted_goal_module']]['source']
        ns=g['adapted_goal_module'].rsplit('.',1)[0]
        assert (adapted.read_text().replace('From '+ns+' Require Import Layouts.\n','',1)if g.get('layout_import_added')else adapted.read_text())==goal.read_text()
        fields=re.findall(r'^Axiom proof_of_(\w+) :',goal.read_text(),re.M)
        assert sorted(fields)==sorted(g['fields'])
        if not manifest.get('historical_generation',False):
            assert g['unit_sha256']==targets['rvv-igemm-'+v]['unit_sha256']

    for m,entry in modules.items():
        f=bundle/entry['source'];assert hashlib.sha256(f.read_bytes()).hexdigest()==entry['sha256']
        assert not re.search(r'\bAdmitted\.|\bAbort\.|\btimeout\s+\d+',strip_comments(f.read_text())),m
        t=d/entry['source'];t.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(f,t)
    env=json.loads((P/'environment.json').read_text())
    base=['/usr/bin/prlimit','--as=34359738368','--','/usr/bin/timeout','--kill-after=10','240',env['env_exec'],*env['coq_flags']]
    for group in sorted({e['group']for e in model['modules'].values()}):base+=['-Q',str(modeldir/(group or 'Root')),group]
    for name in ['C03Memory','neon_array']:base+=['-Q',str(modeldir/name),name]
    for group in sorted({Path(e['source']).parts[1]for e in modules.values()}):
        base+=['-Q',str(d/'coq'/group),''if group=='Root'else group]
    state=dict(argv=[sys.executable,*sys.argv],jobs=32,rc=3,partial=True,formal_complete=False,
        manual_patch_unsigned=False,scope='local GEMM merge-entry adapters recompiled from source; generation '+a.generation+'; production full body and public callers remain open',generation=a.generation,field_exports=manifest['fields'],generation_data=manifest['generations'],pending_fields=manifest['pending'],
        modules=modules,models_dir=str(modeldir),base_argv=base,commands=[],compiled=[],failed=[],
        qcp_executed=False,executed=False,roots=manifest['roots'])
    (d/'prepared-status.json').write_text(json.dumps(state,indent=2)+'\n')
    if not a.execute:print('prepared source-only modules',len(modules));return 3
    available=int(next(l.split()[1]for l in Path('/proc/meminfo').read_text().splitlines()if l.startswith('MemAvailable:')))*1024
    assert available>=512*1024**3,('available memory for bounded source replay and concurrent generators',available)
    state.update(executed=True,available_memory_bytes=available,configured_coq_memory_bytes=32*1024**3)
    begin=time.monotonic();left=set(modules);done=set();failed=set();active={}
    external=set(model['modules'])|{'C03Memory.exact_array_strategy_goal','C03Memory.exact_array_strategy_proof',
        'neon_array.neon_array_strategy_goal','neon_array.neon_array_strategy_proof'}
    def one(m):
        limit=600 if Path(modules[m]['source']).name in ['unit_goal.v','Complete.v'] else 240
        cmd=base[:];cmd[cmd.index('/usr/bin/timeout')+2]=str(limit);cmd+=[str(d/modules[m]['source'])]
        tick=time.monotonic()
        try:
            r=subprocess.run(cmd,cwd=d,capture_output=True,text=True,timeout=limit+30)
            rc,log=r.returncode,r.stdout+r.stderr
        except subprocess.TimeoutExpired as exc:
            rc=124;log=(exc.stdout or b'').decode(errors='replace')+(exc.stderr or b'').decode(errors='replace')
        path=d/'logs'/(m+'.log');path.parent.mkdir(exist_ok=True);path.write_text(log)
        return dict(module=m,argv=cmd,rc=rc,seconds=time.monotonic()-tick,log=str(path.relative_to(d)))
    def save():
        state.update(compiled=sorted(done),failed=sorted(failed),pending=sorted(left),active=sorted(active.values()),seconds=time.monotonic()-begin)
        tmp=d/'status.tmp';tmp.write_text(json.dumps(state,indent=2)+'\n');tmp.replace(d/'status.json')
    with cf.ThreadPoolExecutor(max_workers=32)as pool:
        while left or active:
            blocked={m for m in left if set(modules[m]['dependencies'])&failed};left-=blocked;failed|=blocked
            ready=sorted(m for m in left if set(modules[m]['dependencies'])<=done|external)
            if time.monotonic()-begin>6300:
                state['overall_budget_exhausted']=True;break
            for m in ready[:32-len(active)]:left.remove(m);active[pool.submit(one,m)]=m
            if not active:
                assert not left,('unresolved dependencies',[(m,set(modules[m]['dependencies'])-done-external)for m in sorted(left)[:5]])
                break
            complete,_=cf.wait(active,timeout=20,return_when=cf.FIRST_COMPLETED)
            for future in complete:
                m=active.pop(future);r=future.result();state['commands'].append(r)
                (done if r['rc']==0 else failed).add(m)
            save()
        for future in cf.as_completed(active):
            m=active[future];r=future.result();state['commands'].append(r)
            (done if r['rc']==0 else failed).add(m)
    active.clear();state['replay_passed']=not failed and not left
    if not state['replay_passed']:state['rc']=1
    save();print('compiled',len(done),'failed',len(failed),'pending',len(left));return state['rc']


if __name__=='__main__':sys.exit(main())
