"""Fresh compilation of the public mathematical/memory model dependency graph.
These modules are specification/frame facts, not C kernel VC_Correct proofs.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import time


def run(pkg, rd, ledger, jobs=32):
    pkg, rd = Path(pkg), Path(rd)
    assert jobs == 32 and (not rd.exists() or not any(rd.iterdir()))
    rd.mkdir(parents=True, exist_ok=True)
    pins = ledger['pinned_tools']
    for item in pins.values():
        assert hashlib.sha256(Path(item['path']).read_bytes()).hexdigest() == item['sha256']
    lib=Path(ledger['library']['path'])
    source=json.loads((pkg/'spec/model-sources.json').read_text())
    assert {p.stem for p in (pkg/'spec/MaxPool').glob('*.v')}==set(source['modules']), \
        'Every package model module must be listed; do not silently omit a draft obligation.'
    paths={}; deps={}
    for n in ['NeonLib', 'VektoRvv', 'MaxPool']: (rd/n).mkdir()
    for name,rel in [('NeonLib.NeonLib','neon/NeonLib.v'), ('VektoRvv.RvvModel','rvv/RvvModel.v')]:
        dst=rd/(name.replace('.', '/')+'.v');shutil.copyfile(lib/rel,dst)
        paths[name]=dst;deps[name]=set()
    for name, item in source['modules'].items():
        src=pkg/'spec/MaxPool'/(name+'.v')
        assert hashlib.sha256(src.read_bytes()).hexdigest()==item['current_sha256'], name
        key='MaxPool.'+name;dst=rd/'MaxPool'/(name+'.v');shutil.copyfile(src,dst)
        paths[key]=dst;deps[key]={'MaxPool.'+n for n in item['dependencies']}
    deps['MaxPool.Model'].update(['NeonLib.NeonLib','VektoRvv.RvvModel'])
    flags=json.loads(Path(pins['coq_flags']['path']).read_text())['flags']
    for n in ['NeonLib','VektoRvv','MaxPool']:flags+=['-Q',str(rd/n),n]
    state=dict(scope='pure_math_memory_model_only', jobs=jobs, partial=True,
               whole_kernel_verified=False, model_component_passed=False, commands=[])
    def coq(name, src):
        cmd=[pins['env_exec']['path'],pins['prlimit']['path'],'--as=34359738368','--',*flags,str(src)]
        t=time.monotonic()
        try:
            p=subprocess.run(cmd,cwd=rd,capture_output=True,text=True,timeout=120)
            rc,out,err=p.returncode,p.stdout,p.stderr
        except subprocess.TimeoutExpired as e:
            rc=124;out,err=(e.stdout or b'').decode(),(e.stderr or b'').decode()
        (rd/(name+'.stdout')).write_text(out);(rd/(name+'.stderr')).write_text(err)
        return dict(label=name,argv=cmd,cwd=str(rd),returncode=rc,
                    timeout_seconds=120,seconds=time.monotonic()-t)
    try:
        done=set();submitted=set()
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            active={}
            while len(done)<len(paths):
                for name in sorted(paths):
                    if name not in submitted and deps[name]<=done:
                        active[pool.submit(coq,name,paths[name])]=name;submitted.add(name)
                assert active,'Dependency cycle'
                finished,_=wait(active,return_when=FIRST_COMPLETED)
                for f in finished:
                    name=active.pop(f);record=f.result();state['commands'].append(record)
                    assert record['returncode']==0, name+': '+(rd/(name+'.stderr')).read_text()[-1500:]
                    done.add(name)
        lemmas=[]
        for name,src in paths.items():
            if name.startswith('MaxPool.'):
                for lemma in re.findall(r'^(?:Lemma|Theorem|Corollary)\s+(\w+)',src.read_text(),re.M):
                    lemmas.append(name+'.'+lemma)
        audits=[]
        for k in range(0,len(lemmas),16):
            audit=rd/('ModelAssumptions'+str(k//16)+'.v')
            audit.write_text('\n'.join('Require Import '+n+'.'for n in sorted(paths))+'\n'+
                '\n'.join('Print Assumptions '+n+'.'for n in lemmas[k:k+16])+'\n')
            audits.append(audit)
        assumptions=set();allow=[x.split('#')[0].strip()for x in(pkg/'proof/assumptions-allowlist.txt').read_text().splitlines()]
        with ThreadPoolExecutor(max_workers=jobs)as pool:
            active={pool.submit(coq,a.stem,a):a for a in audits}
            while active:
                finished,_=wait(active,return_when=FIRST_COMPLETED)
                for f in finished:
                    audit=active.pop(f);rec=f.result();state['commands'].append(rec);assert rec['returncode']==0,audit.stem
                    log=(rd/(audit.stem+'.stdout')).read_text();assert 'addr_of_arrow_field_inv'not in log
                    axs=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',log,re.M))-{'Axioms'}
                    assert not[n for n in axs if not any(a and(a==n or a.endswith('.'+n))for a in allow)]
                    assumptions.update(axs)
        state.update(model_component_passed=True,compiled_modules=len(paths),
                     assumptions_checked_lemmas=len(lemmas),assumptions=sorted(assumptions))
        return state
    finally:
        (rd/'status.json').write_text(json.dumps(state,ensure_ascii=False,indent=2)+'\n')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs',type=int,default=32)
    ap.add_argument('--run-dir',type=Path,required=True)
    a=ap.parse_args();pkg=Path(__file__).resolve().parents[1]
    state=run(pkg,a.run_dir.resolve(),__import__('paths').ledger(pkg),a.jobs)
    print(json.dumps({k:v for k,v in state.items() if k!='commands'},ensure_ascii=False))
    raise SystemExit(3)
