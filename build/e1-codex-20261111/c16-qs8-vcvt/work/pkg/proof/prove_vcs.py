#!/usr/bin/env python3
"""Compile actual generated VC fields independently, recording every pending field."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from rvv_vcs import BODIES as RVV_BODIES
from neon_vcs import BODIES as NEON_BODIES
from helper_vcs import BODIES as HELPER_BODIES

PKG=Path(__file__).resolve().parents[1]

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--unit-dir',type=Path,required=True)
    ap.add_argument('--support-dir',type=Path,required=True);ap.add_argument('--strategy-dir',type=Path,required=True)
    ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--select',default='.*');a=ap.parse_args();assert a.jobs==32
    rd=a.run_dir.resolve();rd.mkdir(parents=True,exist_ok=True)
    sup=a.support_dir.resolve();stp=a.strategy_dir.resolve();unit=a.unit_dir.resolve()
    root=Path(json.loads((PKG/'ledger.json').read_text())['tools']['repo_root'])
    g=(unit/'flat_goal.v').read_text();auto=(unit/'flat_proof_auto.v').read_text()
    ns=re.search(r'From (\w+) Require Import flat_goal',auto)[1]
    vlen=int(re.search(r'(128|256|512)$',ns)[1])
    lib=Path(json.loads((PKG/'ledger.json').read_text())['library']['path'])
    types=(lib/('neon/neon_types.h' if 'neon' in ns else f'rvv/rvv_contracts_vlen{vlen}.h')).read_text()
    layouts='''From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
'''
    for ty,cell,n in re.findall(r'typedef struct (\w+)\s*\{\s*(unsigned char|unsigned short|unsigned int) s\[(\d+)\];\s*\}\s*\1;',types):
        arr={'unsigned char':'UCharArray','unsigned short':'UShortArray','unsigned int':'UIntArray'}[cell]
        layouts+='Definition UndefStructPred%s (p:Z) : Assertion := %s.undef_full &(p # "%s" ->ₛ "s") %s.\n'%(ty,arr,ty,n)
    (rd/'Layout.v').write_text(layouts)
    g='From '+ns+' Require Import Layout.\n'+g
    (rd/'flat_goal.v').write_text(g)
    flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
    common=[root/'.local/qcp/env-exec.sh',*flags,'-Q',sup,'','-Q',sup/'neon','NeonLib','-Q',sup/'rvv','VektoRvv','-Q',stp,'qs8_array','-Q',rd,ns]
    st=dict(argv=[sys.executable]+sys.argv,jobs=32,commands=[],closed=[],pending=[],passed=False,goal_sha256=hashlib.sha256(g.encode()).hexdigest())
    def compile(f,seconds=180):
        cmd=list(map(str,['timeout',str(seconds),'prlimit','--as=34359738368',*common,f]));t=time.time()
        r=subprocess.run(cmd,capture_output=True,timeout=seconds+10,cwd=rd)
        (rd/(f.stem+'.log')).write_bytes(r.stdout+r.stderr)
        return dict(argv=cmd,rc=r.returncode,seconds=time.time()-t)
    fields=re.findall(r'^Axiom (proof_of_\w+) : (\w+)\.',g,re.M)
    assert fields,'no actual VC fields found'
    st['required']=[n for n,_ in fields]
    try:
        for dependency in ['Layout.v','flat_goal.v']:
            cr=compile(rd/dependency,300);st['commands'].append(cr);assert cr['rc']==0,dependency+' compilation failed'
        layout_names=re.findall(r'Definition (UndefStructPred\w+)',layouts)
        head=auto[:auto.index('Lemma ')]+('From '+ns+' Require Import Layout.\n')+'''\nRequire Import CvtModel Arithmetic AddressFacts ListFacts observation.
Ltac cvt_abs1 F := match goal with |- context[F ?p ?n ?l] =>
  tryif is_var l then fail else let X:=fresh "Xs" in set (X:=l) in *; clearbody X end.
Ltac cvt_abs := repeat first [cvt_abs1 CharArray.full | cvt_abs1 UCharArray.full | cvt_abs1 UShortArray.full | cvt_abs1 UIntArray.full].
Ltac cvt_norm := repeat rewrite sizeof_char in *; repeat rewrite sizeof_uchar in *; repeat rewrite sizeof_ushort in *; repeat rewrite sizeof_uint in *; repeat rewrite Z.mul_1_r in *;
  repeat rewrite Z.add_0_r in *; repeat rewrite Z.sub_0_r in *;
  try unfold cvt_domain in *; try unfold outputs_related in *.
Ltac cvt_words := repeat rewrite Z.quot_1_r in *;
  repeat rewrite Z.rem_1_r in *; repeat rewrite Z.mod_1_r in *;
  repeat match goal with
  | |- context[unsigned_last_nbits ?z 64] => rewrite (unsigned_last_nbits_eq z 64) by (change (0<=z<18446744073709551616); lia)
  | H:context[unsigned_last_nbits ?z 64] |- _ => rewrite (unsigned_last_nbits_eq z 64) in H by (change (0<=z<18446744073709551616); lia)
  end.
Ltac cvt_layout := cbv beta delta [@LAYOUTS@] in *.
Ltac cvt_addresses := repeat multimatch goal with
 | |-context[RE_const (eval_addr_expr ?R) ?T] => progress rewrite (eval_addr R T)
 end.
Ltac cvt_fast := intros; pre_process_default; subst; cvt_norm; cvt_words; cvt_layout; register_addresses; cvt_abs;
  entailer_with ltac:(first [reflexivity|assumption|lia]); try lia; try tauto; try apply UCharArray.full_to_undef_full; try apply UShortArray.full_to_undef_full; try apply UIntArray.full_to_undef_full; try apply CharArray.full_to_undef_full.
'''.replace('@LAYOUTS@',' '.join(layout_names))
        head+=(PKG/'proof/fsep.v').read_text()+'\n'+(PKG/'proof/vc_functional.v').read_text()+'\n'
        tasks=[]
        for i,(name,prop) in enumerate(fields):
            if not re.search(a.select,name):continue
            aux='Definition '+prop+'_aux :=' in g
            unfold=prop+(', '+prop+'_aux' if aux else '')
            intro='intro Hpart; clear Hpart;' if aux else 'lazymatch goal with |-or _ _=>left | _=>idtac end;'
            body='unfold '+unfold+'. '+intro+' cvt_fast.'
            if prop in HELPER_BODIES:body='unfold '+unfold+'.\n'+HELPER_BODIES[prop]
            if prop in NEON_BODIES:body='unfold '+unfold+'.\n'+NEON_BODIES[prop]
            if prop in RVV_BODIES:body='unfold '+unfold+'.\n'+RVV_BODIES[prop]
            f=rd/(name+'.v');f.write_text(head+'\nLemma '+name+' : '+prop+'.\nProof. '+body+' Qed.\nPrint Assumptions '+name+'.\n')
            tasks.append((name,f))
        def task(item):
            name,f=item;result=compile(f)
            return name,result
        with ThreadPoolExecutor(max_workers=a.jobs) as pool:
            for name,result in pool.map(task,tasks):
                st['commands'].append(result)
                if result['rc']==0:st['closed'].append(name)
                else:st['pending'].append(name)
        st['passed']=len(st['closed'])==len(fields)
        if st['passed']:
            assembly='From '+ns+' Require Import flat_goal.\nFrom qs8_array Require Import qs8_array_strategy_goal qs8_array_strategy_proof.\n'
            assembly+='From '+ns+' Require Import '+' '.join(n for n,_ in fields)+'.\n'
            assembly+='Module Checked <: VC_Correct.\n'
            sg=(stp/'qs8_array_strategy_goal.v').read_text()
            for n,ty in re.findall(r'^\s*Axiom (\w+) : (\w+)\.',sg,re.M):
                assembly+='Definition '+n+' : '+ty+' := qs8_array_strategy_proof.'+n+'.\n'
            for n,ty in fields:assembly+='Definition '+n+' : '+ty+' := '+n+'.'+n+'.\n'
            assembly+='End Checked.\n'
            for n,_ in fields:assembly+='Print Assumptions Checked.'+n+'.\n'
            (rd/'FinalCheck.v').write_text(assembly)
            cr=compile(rd/'FinalCheck.v',300);st['commands'].append(cr);st['passed']=cr['rc']==0
        print('CLOSED',len(st['closed']),'/',len(fields),'attempted',len(tasks))
    except Exception as e:st['error']=repr(e);print(repr(e))
    (rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
    return 0 if st['passed'] else 3

if __name__=='__main__':sys.exit(main())
