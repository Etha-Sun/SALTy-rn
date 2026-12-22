#!/usr/bin/env python3
"""Concrete memory witnesses extracted from entry goals; the opaque slope address is ps.
The field-address abstraction is explicit, as in the approved W02 witness generator.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import resource
import time
PKG=Path(__file__).resolve().parents[1]
SLOPE=re.compile(r'\(&\(\(params_pre\)\s*# "xnn_f32_lrelu_params" ->ₛ "scalar" \.ₛ "slope"\)\)')
HELPERS='''
Definition Wvf (N a:Z) := Z.min N a.
Lemma witness_vsl_ok : forall N, 0 < N -> vsl_ok N (Wvf N).
Proof.
 intros N HN a Ha. unfold Wvf, vsetvl_rel.
 destruct (Z_le_dec a N).
 - rewrite Z.min_r by lia. left. auto.
 - rewrite Z.min_l by lia. destruct (Z_lt_dec a (2*N)); [right;left|right;right];lia.
Qed.
Lemma witness_len : Zlength (ZS 1) = 4 ÷ 4.
Proof. rewrite zs_len by lia. reflexivity. Qed.
'''
def binders(t):
    i=t.index('forall')+6;out=[]
    while True:
        while t[i].isspace():i+=1
        if t[i]==',':return out,i+1
        assert t[i]=='('
        depth=1;j=i+1
        while depth:
            if t[j]=='(':depth+=1
            if t[j]==')':depth-=1
            j+=1
        out.append(t[i+1:j-1]);i=j
def build(unit,N):
    goal=(unit/'qcp/kernel_goal.v').read_text()
    fn='test_neon' if unit.name=='neon' else 'equivalent' if unit.name.startswith('spec') else 'test_rvv'
    name=fn+'_safety_wit_1' if fn!='equivalent' else fn+'_partial_solve_wit_1_aux'
    start=goal.index('Definition '+name+' :=');text=goal[start:goal.index('|--',start)]
    bs,pos=binders(text);variables=[b.split(':',1) for b in bs if not b.startswith('PreH')]
    pure=[b.split(':',1)[1].strip() for b in bs if b.startswith('PreH')]
    spatial=[l.strip().lstrip('*').strip() for l in text[pos:].splitlines()]
    spatial=[l for l in spatial if l.startswith('(') and not l.startswith('((( &(')]
    expected=5 if fn=='equivalent' else 4
    assert len(spatial)==expected,(fn,len(spatial))
    assert sum(len(SLOPE.findall(l)) for l in spatial)==1
    spatial=[SLOPE.sub('ps',l) for l in spatial]
    choices={'params_pre':'8','output_pre':'28','input_pre':'12','batch_pre':'4',
             'out_neon_pre':'28','out_rvv_pre':'32','vf':f'(Wvf {N})','c':'snan','X':'(ZS 1)','ps':'8'}
    assert all(n.strip() in choices for n,_ in variables),variables
    stmt='Definition kernel_pre_satisfiable : Prop :=\n exists '+ ' '.join(f'({n.strip()}:{ty.strip()})' for n,ty in variables)+' (ps:Z) (s:model),\n '+' /\\\n '.join(pure)+' /\\\n ('+' **\n '.join(spatial)+') s.\n'
    raw=' **\n '.join(spatial)
    for n in sorted(choices,key=len,reverse=True):raw=re.sub(r'\b'+n+r'\b',choices[n],raw)
    atoms=['store_float 8 snan','FloatArray.full 12 1 (ZS 1)','FloatArray.undef_full 16 3','FloatArray.undef_full 28 1']
    if fn=='equivalent':atoms.append('FloatArray.undef_full 32 1')
    canon=' ** '.join(atoms)
    perm=f'''Lemma witness_heap_permutation : ({canon}) |-- ({raw}).
Proof.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size].
 replace (4 ÷ 4) with 1 by reflexivity.
 replace (12+1*4) with 16 by reflexivity. cancel.
Qed.
'''
    hi=36 if fn=='equivalent' else 32
    proof='Theorem kernel_pre_nonempty : kernel_pre_satisfiable.\nProof.\n'
    proof+=f' pose proof (witness_vsl_ok {N} ltac:(lia)) as WV.\n'
    proof+=' exists '+', '.join(choices[n.strip()] for n,_ in variables)+f', 8, (stt (M0 1) 8 {hi}).\n'
    for _ in pure:
        proof+=' split; [first [exact witness_len | exact WV | lia | vm_compute; reflexivity] | ].\n'
    proof+=' apply witness_heap_permutation.\n'
    if fn=='equivalent':proof+=' eapply sepcon_rng with (mid:=32);[lia|lia| |apply (output_ok 1);lia || reflexivity].\n'
    proof+=' eapply sepcon_rng with (mid:=28);[lia|lia| |apply (output_ok 1);lia || reflexivity].\n'
    proof+=' eapply sepcon_rng with (mid:=16);[lia|lia| |apply (output_ok 1);lia || reflexivity].\n'
    proof+=' eapply sepcon_rng with (mid:=12);[lia|lia|apply (slope_ok 1)|apply (input_ok 1);lia].\nQed.\n'
    prefix='''From Coq Require Import ZArith Lia List.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem CommonAssertion ConAssertion SeparationLogic FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From C27 Require Import Model.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac. Local Open Scope sets.
'''
    common='\n'.join((PKG/'proof/witness'/f).read_text() for f in ['Base.v','Arrays.v','Lrelu.v'])
    proof+='Theorem kernel_pre_witness_has_nan : isnan32 (bits32 xnan) = true /\\ isnan32 (bits32 snan) = true /\\ ZS 1 = [xnan].\nProof. destruct witness_has_nan as [A B]. split; [exact A|]. split; [exact B|]. reflexivity. Qed.\n'
    return prefix+stmt+common+HELPERS+perm+proof,{'goal':name,'variables':variables,'pure':pure,'spatial':spatial,'slope_address_abstraction':'ps','params_value':8,'slope_cell':8}
def main():
    p=argparse.ArgumentParser();p.add_argument('--run-dir',type=Path,required=True);p.add_argument('--qcp-home',type=Path,required=True);p.add_argument('--out-dir',type=Path);a=p.parse_args()
    rd=a.run_dir.resolve();qh=a.qcp_home.resolve();out=a.out_dir.resolve() if a.out_dir else rd/'witness';out.mkdir()
    flags=json.loads((qh/'runtime/coq-flags.json').read_text())['flags'];extra=[x for ns in ['VektoRvv','NeonLib','C27'] for x in ['-Q',str(rd/'base'/ns),ns]]
    allowed={l.split('#')[0].strip() for l in (PKG/'proof/assumptions-allowlist.txt').read_text().splitlines() if l.split('#')[0].strip()}
    status={'passed':False,'commands':[],'witnesses':{}}
    try:
        for name in ['neon','rvv128','rvv256','rvv512','spec128','spec256','spec512']:
            N=32 if name=='neon' else int(re.search(r'\d+',name)[0])//4
            code,metadata=build(rd/name,N);path=out/(name+'.v');path.write_text(code)
            cmd=['timeout','300','prlimit','--as=34359738368','--',str(qh/'env-exec.sh'),*flags,*extra,'-Q',str(out),'C27Witness',str(path)]
            start=time.monotonic()
            r=subprocess.run(cmd,cwd=out,capture_output=True,text=True);(out/(name+'.log')).write_text(r.stdout+r.stderr)
            status['commands'].append({'argv':cmd[:],'rc':r.returncode,'seconds':time.monotonic()-start,'child_usage':list(resource.getrusage(resource.RUSAGE_CHILDREN))})
            assert r.returncode==0,(name,r.stderr[-1000:])
            audit=out/(name+'Audit.v')
            audit.write_text(f'Require C27Witness.{name}.\nPrint Assumptions C27Witness.{name}.kernel_pre_nonempty.\nPrint Assumptions C27Witness.{name}.kernel_pre_witness_has_nan.\n')
            cmd[-1]=str(audit);start=time.monotonic()
            r=subprocess.run(cmd,cwd=out,capture_output=True,text=True);(out/(name+'Audit.log')).write_text(r.stdout+r.stderr)
            found=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',r.stdout,re.M))-{'Axioms'}
            status['commands'].append({'argv':cmd,'rc':r.returncode,'seconds':time.monotonic()-start,'child_usage':list(resource.getrusage(resource.RUSAGE_CHILDREN)),'unknown_assumptions':sorted(found-allowed)})
            status['witnesses'][name]=metadata
            assert r.returncode==0,(name,r.stderr[-1000:])
            assert not found-allowed,(name,found-allowed)
            assert 'addr_of_arrow_field_inv' not in r.stdout+r.stderr
        status['passed']=True
    finally:(out/'status.json').write_text(json.dumps(status,indent=2)+'\n')
    print('all public precondition memory witnesses compiled and audited')
if __name__=='__main__':main()
