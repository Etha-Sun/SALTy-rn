"""Public caller proof relative to canonical strong kernel declarations.
This component cannot establish whole-call closure: both kernel bodies and
every ordinary helper must be independently checked by the final entrypoint.
"""
from pathlib import Path
import argparse
import json
import hashlib
import re
import shutil
import subprocess
import time
from bridge.kernel_contract import header,caller


def run(pkg,rd,ledger,model_run=None,prepare_only=False,vlen=128):
    pkg,rd=Path(pkg),Path(rd)
    assert not rd.exists()or not any(rd.iterdir());rd.mkdir(parents=True,exist_ok=True)
    assert vlen in [128,256,512]
    p=ledger['pinned_tools'];s=dict(VLEN=vlen,scope='public_equivalent_body_relative_to_kernel_contracts',
        partial=True,whole_kernel_verified=False,whole_call_closure=False,commands=[],
        caller_body_verified_with_contracts=False,ordinary_callees=['test_neon','test_rvv'])
    def execute(label,cmd):
        cmd=list(map(str,cmd));t=time.monotonic()
        with (rd/(label+'.stdout')).open('w')as out,(rd/(label+'.stderr')).open('w')as err:
            try:q=subprocess.run(cmd,cwd=rd,stdout=out,stderr=err,timeout=120);rc=q.returncode
            except subprocess.TimeoutExpired:rc=124
        s['commands'].append(dict(label=label,argv=cmd,cwd=str(rd),returncode=rc,
            timeout_seconds=120,seconds=time.monotonic()-t))
        assert rc==0,label+': '+(rd/(label+'.stderr')).read_text()[-1600:]
    try:
        for item in p.values():
            assert hashlib.sha256(Path(item['path']).read_bytes()).hexdigest()==item['sha256']
        assert (pkg/'proof/bridge/kernel_contract.h').read_text()==header()
        assert (pkg/'spec.c').read_text()==caller()
        s['canonical_contract_and_caller_exact']=True
        bridge=rd/'proof/bridge';bridge.mkdir(parents=True)
        (bridge/'kernel_contract.h').write_text(header(vlen))
        (rd/'spec.in.c').write_text(caller(vlen))
        execute('cpp',[p['gcc']['path'],'-E','-P','-CC','-nostdinc','-I',rd,
            rd/'spec.in.c','-o',rd/'spec.c'])
        d=rd/'PublicSpec';d.mkdir()
        execute('qcp',[p['env_exec']['path'],'qcp','--arch=64','--endian=little',
            '--no-float-finite-vc','--no-exec-info','--input-file='+str(rd/'spec.c'),
            '--coq-output-dir='+str(d),'--coq-logic-path=PublicSpec'])
        interface=(d/'spec_goal.v').read_text().split('Module Type VC_Correct.',1)[1]
        fields=re.findall(r'Axiom (proof_of_\w+) : (\w+)\.',interface)
        s.update(caller_VCs_generated=True,VC_fields=len(fields))
        if prepare_only:return s
        assert model_run is not None;model_run=Path(model_run)
        flags=json.loads(Path(p['coq_flags']['path']).read_text())['flags']
        for n in ['NeonLib','VektoRvv','MaxPool']:flags+=['-Q',str(model_run/n),n]
        flags+=['-Q',str(d),'PublicSpec']
        shutil.copyfile(pkg/'proof/PublicSpec/Checked.v',d/'Checked.v')
        for n in ['spec_goal','Checked']:
            execute(n,[p['env_exec']['path'],p['prlimit']['path'],'--as=34359738368','--',*flags,d/(n+'.v')])
        proved=re.findall(r'Lemma (proof_of_\w+) : (\w+)\.',(d/'Checked.v').read_text())
        assert fields==proved
        log=(rd/'Checked.stdout').read_text();assert 'addr_of_arrow_field_inv' not in log
        allow=[x.split('#')[0].strip()for x in (pkg/'proof/assumptions-allowlist.txt').read_text().splitlines()]
        axioms=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',log,re.M))-{'Axioms'}
        assert not [n for n in axioms if not any(a and(n==a or a.endswith('.'+n))for a in allow)]
        s.update(caller_body_verified_with_contracts=True,assumptions=sorted(axioms))
        return s
    finally:(rd/'status.json').write_text(json.dumps(s,ensure_ascii=False,indent=2)+'\n')


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--run-dir',type=Path,required=True);a.add_argument('--model-run',type=Path)
    a.add_argument('--vlen',type=int,default=128);a.add_argument('--prepare-only',action='store_true');a.add_argument('--jobs',type=int,default=32)
    args=a.parse_args();assert args.jobs==32;pkg=Path(__file__).resolve().parents[1]
    s=run(pkg,args.run_dir.resolve(),__import__('paths').ledger(pkg),
        args.model_run.resolve()if args.model_run else None,args.prepare_only,args.vlen)
    print(json.dumps({k:v for k,v in s.items()if k!='commands'},ensure_ascii=False))
    raise SystemExit(3)
