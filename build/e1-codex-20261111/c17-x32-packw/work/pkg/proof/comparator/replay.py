#!/usr/bin/env python3
"""Fresh portable comparator proofs; callee source proofs remain separate."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,as_completed
import argparse,json,re,shutil,sys
HERE=Path(__file__).resolve().parent;PKG=HERE.parents[1]
sys.path.insert(0,str(PKG/'proof/neon'));from replay import execute,audit_outputs
sys.path.insert(0,str(PKG/'proof'));import coq_models,gen_rvv,audit_contracts,b1_audit
sys.path.insert(0,str(HERE));import witness_gate
ROOT=coq_models.dt.ROOT

def run(rd,jobs=32):
    assert jobs==32;rd=Path(rd).resolve();rd.mkdir(parents=True,exist_ok=False)
    status=dict(argv=[sys.executable,*sys.argv],jobs=jobs,rc=1,partial=True,whole_kernel_proved=False,callees_proved=False,comparator_VC_Correct=False)
    try:
        coq_models.dt.execute=execute;coq_models.run(rd/'models',jobs=jobs)
        model=rd/'models';flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
        flags=[ROOT/'.local/qcp/env-exec.sh',*flags]
        for sub,logical in [('rvv','VektoRvv'),('neon','NeonLib'),('X32Packw','X32Packw'),('C17Packw','C17Packw')]:flags+=['-Q',model/sub,logical]
        obs=rd/'C17Observe';shutil.copytree(PKG/'proof/observe',obs);flags+=['-Q',obs,'C17Observe']
        execute([ROOT/'.local/qcp/env-exec.sh','StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(obs/'observe.strategies'),'--coq-output-dir='+str(obs),'--coq-logic-path=C17Observe'],rd,'observe-StrategyCheck')
        for name in ['observe_strategy_goal','observe_strategy_proof']:execute([*flags,obs/(name+'.v')],rd,name)
        for v in [128,256,512]:gen_rvv.generate(v,rd/'rvv-input'/f'v{v}')
        audit=audit_contracts.run(PKG/'proof/neon/kernel.c',rd/'rvv-input',HERE,rd/'contract-audit.json')
        selected=(HERE/'strategies/packw.strategies').read_text()
        current=(PKG/'proof/strategies/packw.strategies').read_text().split('\nid : 13\n',1)[0]
        assert selected.strip()==current.strip(),'comparator must use the same proved first twelve rules'
        status['strategy_rules_used']=12
        status['contract_audit_partial']=audit['partial'];status['contract_mutation_rejections']=audit['mutation_rejections']
        def one(v):
            out=rd/f'C17Spec{v}';out.mkdir();shutil.copy2(HERE/f'v{v}/spec.c',out)
            closed=(HERE/f'v{v}/Closed.v').read_text().replace('From C17Spec Require Import','From C17Spec'+str(v)+' Require Import')
            (out/'Closed.v').write_text(closed)
            execute([ROOT/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(out/'spec.c'),'--coq-output-dir='+str(out),'--coq-logic-path=C17Spec'+str(v),'-slp',HERE/'strategies','C17Packw','-slp',obs,'C17Observe'],out,'qcp')
            b1_audit.run([out/'spec_goal.v'],out/'b1.json')
            fields=re.findall(r'^Axiom (proof_of_\w+)\s*:\s*(\w+)\.',(out/'spec_goal.v').read_text(),re.M);assert len(fields)==12
            f=[*flags,'-Q',out,'C17Spec'+str(v)]
            execute([*f,out/'spec_goal.v'],out,'goal');execute([*f,out/'Closed.v'],out,'proof')
            return dict(vlen=v,compiled_fields=len(fields),VC_Correct=True)
        records=[]
        with ThreadPoolExecutor(max_workers=jobs)as pool:
            for future in as_completed([pool.submit(one,v)for v in [128,256,512]]):records.append(future.result())
        shutil.copy2(HERE/'SpecWitness.v',model/'C17Packw')
        execute([*flags,model/'C17Packw/SpecWitness.v'],rd,'SpecWitness')
        shutil.copy2(HERE/'HeapWitness.v',model/'C17Packw')
        execute([*flags,model/'C17Packw/HeapWitness.v'],rd,'HeapWitness')
        status['witness_require_link']=witness_gate.run(HERE)
        status.update(comparator_VC_Correct=True,profiles=records,parameter_model_witness=True,heap_satisfiability_proved=True,full_actual_precondition_witness=True,assumptions=audit_outputs(rd),rc=3)
    except Exception as e:status['error']=str(e)
    status['commands']={str(p.relative_to(rd)):json.loads(p.read_text())for p in rd.rglob('*.command.json')}
    (rd/'status.json').write_text(json.dumps(status,indent=2)+'\n');return status

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',required=True);a=ap.parse_args()
    s=run(a.run_dir,a.jobs);print(json.dumps(s,indent=2));raise SystemExit(s['rc'])
