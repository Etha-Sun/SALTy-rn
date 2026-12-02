"""Bounded development compilation of each actual VC interface field.

Failed fields remain failed, with their ordinary coqc logs. This is not a
whole-kernel success gate; the typed final module is built only after all fields
have checked implementations.
"""
import concurrent.futures
import json
from pathlib import Path
import re
import resource
import subprocess
import sys
import time


def run(generation, out, profiles, ledger, jobs=32, timeout=180):
    generation=Path(generation).resolve();out=Path(out).resolve()
    out.mkdir(parents=True,exist_ok=False)
    root=Path(ledger['repo_root']); base=Path('dev/coq-work').resolve()
    strategy=Path('dev/strategy04').resolve()
    flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
    common=[str(root/'.local/qcp/env-exec.sh')]+flags+[
        '-Q',str(base/'neon'),'NeonLib','-Q',str(base/'rvv'),'VektoRvv',
        '-Q',str(base/'qlr'),'Qlr','-Q',str(strategy),'QlrStrat']
    for profile in profiles:
        ns='QlrNeon'if profile=='neon'else'QlrRvv'+profile[3:]
        common+=['-Q',str(generation/profile/'coq'),ns]
    commands=[]
    def execute(source,cmd):
        def limits():resource.setrlimit(resource.RLIMIT_AS,(16*2**30,16*2**30))
        start=time.time()
        try:
            p=subprocess.run(cmd,cwd=out,capture_output=True,text=True,timeout=timeout,preexec_fn=limits)
            rc=p.returncode; txt=p.stdout+p.stderr
        except subprocess.TimeoutExpired as e:
            rc=124;txt='coqc outer timeout\n'+str(e)
        source.with_suffix('.log').write_text(txt)
        result=dict(file=str(source),argv=cmd,cwd=str(out),rc=rc,seconds=time.time()-start)
        commands.append(result)
        return result
    try:
        for typ in ['RvvTypes128','RvvTypes256','RvvTypes512']:
            result=execute(base/'qlr'/typ,common+[str(base/'qlr'/(typ+'.v'))])
            assert result['rc']==0,result
        for profile in profiles:
            source=generation/profile/'coq/unit_goal.v'
            result=execute(source,common+[str(source)])
            assert result['rc']==0,result
        tasks=[]
        for profile in profiles:
            ns='QlrNeon'if profile=='neon'else'QlrRvv'+profile[3:]
            text=(generation/profile/'coq/unit_goal.v').read_text()
            interface=text.split('Module Type VC_Correct.',1)[1]
            fields=re.findall(r'Axiom\s+(\w+)\s*:\s*(\w+)\.',interface)
            (out/(profile+'-fields.json')).write_text(json.dumps(fields,indent=2)+'\n')
            for i,(name,goal) in enumerate(fields):
                source=out/(profile+'_'+str(i).zfill(4)+'.v')
                unfold=', '.join([goal]+[q for q in [goal+'_pure',goal+'_aux']if 'Definition '+q+' :=' in text])
                tactic='pre_process_default; entailer!'
                if 'safety_wit' in goal:
                    tactic='intros; subst; repeat match goal with H:context[Z.land _ _] |- _ => progress (vm_compute in H) end; try contradiction; try discriminate; pre_process_default; entailer!'
                src=f'''From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qlr Require Import Model MemoryFacts.
From {ns} Require Import unit_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma {name} : {goal}.
Proof. unfold {unfold}; {tactic}. Qed.
Print Assumptions {name}.
'''
                source.write_text(src)
                tasks.append((source,common+[str(source)]))
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs)as pool:
            fs=[pool.submit(execute,*task)for task in tasks]
            for i,f in enumerate(fs):
                r=f.result()
                if i%32==0:print(i,len(fs),'last_rc',r['rc'],flush=True)
        result=dict(total=len(tasks),passed=sum(c['rc']==0 for c in commands[-len(tasks):]),
                    failed=[c['file']for c in commands[-len(tasks):]if c['rc']])
        (out/'summary.json').write_text(json.dumps(result,indent=2)+'\n')
        return result
    finally:
        (out/'commands.json').write_text(json.dumps(commands,indent=2)+'\n')


if __name__=='__main__':
    pkg=Path(__file__).resolve().parents[2]
    r=run(sys.argv[1],sys.argv[2],sys.argv[3:],json.loads((pkg/'ledger.json').read_text()),32)
    print({k:v for k,v in r.items() if k!='failed'})
