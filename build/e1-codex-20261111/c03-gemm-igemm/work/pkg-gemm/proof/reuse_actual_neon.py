#!/usr/bin/env python3
"""Check actual new NEON obligations by Coq conversion to recompiled proofs."""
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

P=Path(__file__).resolve().parents[1]


def definitions(text):
    starts=list(re.finditer(r'^Definition (\w+)\s*:=\s*',text,re.M))
    result={}
    for i,m in enumerate(starts):
        end=starts[i+1].start()if i+1<len(starts)else text.find('Module Type',m.end())
        if end<0:end=len(text)
        result[m[1]]=text[m.end():end].strip().removesuffix('.').strip()
    return result


def fingerprint(name,defs):
    text=defs[name]
    # Expand generated local helper propositions, not the semantic library.
    for _ in range(5):
        changed=False
        def expand(m):
            nonlocal changed
            n=m[0]
            if n in defs and n!=name:
                changed=True;return '('+defs[n]+')'
            return n
        text=re.sub(r'\btest_neon_\w+\b',expand,text)
        if not changed:break
    bound=re.findall(r'\(\s*([A-Za-z_]\w*)\s*:',text)
    bound+=re.findall(r'\b(?:EX|ALL|forall|exists)\s+([A-Za-z_]\w*)',text)
    bound+=re.findall(r'\b__default_\w*',text)
    names={v:'bound'+str(i)for i,v in enumerate(dict.fromkeys(bound))}
    tokens=re.findall(r'"[^"]*"|[A-Za-z_]\w*|[^\s]',text)
    normalized=' '.join(names.get(t,t)for t in tokens)
    return hashlib.sha256(normalized.encode()).hexdigest()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--generation-dir',type=Path,required=True)
    ap.add_argument('--replay-dir',type=Path,required=True)
    ap.add_argument('--run-dir',type=Path,required=True)
    ap.add_argument('--jobs',type=int,default=32)
    a=ap.parse_args();assert a.jobs==32
    gen=a.generation_dir.resolve();replay=a.replay_dir.resolve();d=a.run_dir.resolve();d.mkdir(parents=True,exist_ok=False)
    generated=json.loads((gen/'generation-status.json').read_text());assert generated['qcp_rc']==0
    unit_sha=hashlib.sha256((gen/'unit.c').read_bytes()).hexdigest()
    target=json.loads((P/'proof/generation-targets.json').read_text())['neon-gemm']
    assert unit_sha==generated['unit_sha256']==target['unit_sha256']
    old=json.loads((replay/'status.json').read_text());assert old['replay_passed'] and not old['failed']
    actual=gen/'goal/unit_goal.v';text=actual.read_text();oldgoal=replay/'coq/C03GemmFunctionalSnapshot/unit_goal.v'
    oldtext=oldgoal.read_text();olddefs=definitions(oldtext);newdefs=definitions(text)
    fields=re.findall(r'^Axiom (proof_of_\w+) : (test_neon_\w+)\.',text,re.M)
    oldfields=re.findall(r'^Axiom (proof_of_\w+) : (test_neon_\w+)\.',oldtext,re.M)
    assert fields and len(fields)==len(set(p for _,p in fields))
    index={}
    for proof,prop in oldfields:index.setdefault(fingerprint(prop,olddefs),[]).append((proof,prop))
    mapping={}
    for proof,prop in fields:
        candidates=index.get(fingerprint(prop,newdefs),[])
        if candidates:
            match=next((c for c in candidates if c[1]==prop),candidates[0])
            mapping[prop]=dict(new_proof=proof,old_proof=match[0],old_prop=match[1])
    # Derive uninitialized struct predicates from the pinned current type header.
    layouts='From Coq Require Import ZArith String List.\nFrom SimpleC.SL Require Export Mem SeparationLogic.\nImport Snaive_C_Rules64.\nLocal Open Scope string_scope.\nLocal Open Scope sac.\n'
    typetext=(P/'vendor/intrinsics-v1.6.6/neon/neon_types.h').read_text()
    types=re.findall(r'typedef struct (\w+)\s*\{\s*unsigned (char|short|int|long long) s\[(\d+)\];\s*\}\s*\1;',typetext)
    assert {'float32x4_t','float32x2_t'}<=set(t[0]for t in types)
    for name,kind,length in types:
        array={'char':'UCharArray','short':'UShortArray','int':'UIntArray','long long':'UInt64Array'}[kind]
        layouts+=f'Definition UndefStructPred{name} (p:Z) : Assertion := {array}.undef_full &(p # "{name}" ->ₛ "s") {length}.\n'
    (d/'Layouts.v').write_text(layouts)
    namespace='C03ActualNeon'
    marker='(*----- Function test_neon -----*)';assert marker in text
    adapted=text.replace(marker,'From '+namespace+' Require Import Layouts.\n'+marker,1)
    assert adapted.replace('From '+namespace+' Require Import Layouts.\n','',1)==text
    (d/'unit_goal.v').write_text(adapted)
    base=old['base_argv'][:]+['-Q',str(d),namespace]
    state=dict(argv=[sys.executable,*sys.argv],jobs=32,rc=3,partial=True,formal_complete=False,
        manual_patch_unsigned=False,scope='actual new internal NEON C-body VC checks',unit_sha256=unit_sha,
        original_goal_sha256=hashlib.sha256(actual.read_bytes()).hexdigest(),
        adapted_goal_sha256=hashlib.sha256(adapted.encode()).hexdigest(),only_layout_import_added=True,
        fields=len(fields),mapping=mapping,compiled=[],failed=[],unmapped=sorted(set(p for _,p in fields)-mapping.keys()),commands=[])
    start=time.monotonic()
    def run(cmd,label,limit=270):
        tick=time.monotonic()
        try:
            r=subprocess.run(cmd,cwd=d,capture_output=True,text=True,timeout=limit)
            rc,log=r.returncode,r.stdout+r.stderr
        except subprocess.TimeoutExpired as exc:
            rc=124;log=(exc.stdout or b'').decode(errors='replace')+(exc.stderr or b'').decode(errors='replace')
        (d/(label+'.log')).write_text(log)
        return dict(argv=cmd,rc=rc,seconds=time.monotonic()-tick,log=label+'.log')
    def save():
        state['seconds']=time.monotonic()-start
        (d/'status.json').write_text(json.dumps(state,indent=2)+'\n')
    try:
        for f in ['Layouts.v','unit_goal.v']:
            cmd=base[:];cmd[cmd.index('/usr/bin/timeout')+2]='600';cmd+=[str(d/f)]
            r=run(cmd,f,630);state['commands'].append(r);assert r['rc']==0,r
        root=old['roots'][0]
        def one(prop):
            m=mapping[prop];f=d/('VC_'+prop+'.v')
            f.write_text('Require Import '+namespace+'.unit_goal.\nRequire '+root+'.\n'+
                'Definition '+m['new_proof']+' : '+namespace+'.unit_goal.'+prop+' := '+
                root+'.VC_Correctness.'+m['old_proof']+'.\n')
            return prop,run(base+[str(f)],f.stem)
        with cf.ThreadPoolExecutor(max_workers=32)as pool:
            for prop,r in pool.map(one,sorted(mapping)):
                state['commands'].append(r);state['compiled'if r['rc']==0 else'failed'].append(prop);save()
        state['internal_body_fields_closed']=not state['failed'] and not state['unmapped']
        if state['internal_body_fields_closed']:
            imports='Require Import '+namespace+'.unit_goal.\nRequire C03Memory.exact_array_strategy_proof neon_array.neon_array_strategy_proof.\n'
            imports+=''.join('Require '+namespace+'.VC_'+prop+'.\n'for _,prop in fields)
            complete=imports+'Module VC_Correctness <: '+namespace+'.unit_goal.VC_Correct.\nInclude C03Memory.exact_array_strategy_proof.CheckedExact.\nInclude neon_array.neon_array_strategy_proof.\n'
            for proof,prop in fields:complete+='Definition '+proof+' : '+namespace+'.unit_goal.'+prop+' := '+namespace+'.VC_'+prop+'.'+proof+'.\n'
            complete+='End VC_Correctness.\n';(d/'Complete.v').write_text(complete)
            r=run(base+[str(d/'Complete.v')],'Complete');state['commands'].append(r)
            state['complete_instance_compiled']=r['rc']==0
        else:state['complete_instance_compiled']=False
    except Exception as exc:state.update(rc=1,error=repr(exc))
    save();print('actual fields',len(fields),'compiled',len(state['compiled']),'unmapped',len(state['unmapped']),'failed',len(state['failed']));return state['rc']


if __name__=='__main__':sys.exit(main())
