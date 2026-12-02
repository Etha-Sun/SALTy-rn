#!/usr/bin/env python3
"""Compile the generated RVV goals and try every actual VC independently.
Diagnostic: a failed/unfinished collection returns 3, never a whole-kernel PASS.
"""
import argparse
from coq_pool import slot
from assumptions import audit
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT=Path('/srv/home/yuechunsun/tools/lean')
PKG=Path(__file__).resolve().parents[1]

def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--jobs',type=int,default=32)
    ap.add_argument('--model-dir',type=Path,required=True)
    ap.add_argument('--qcp-dir',type=Path,required=True)
    ap.add_argument('--strategy-goal',type=Path,required=True)
    ap.add_argument('--run-dir',type=Path,required=True)
    ap.add_argument('--vlen',type=int,default=128)
    ap.add_argument('--side',choices=['rvv','neon','spec'],default='rvv')
    ap.add_argument('--strategy-only',action='store_true')
    ap.add_argument('--complete-unit',action='store_true')
    ap.add_argument('--only',nargs='*')
    a=ap.parse_args()
    if a.jobs!=32:ap.error('--jobs 32 is required')
    d=a.run_dir.resolve()
    if d.exists() and any(d.iterdir()):ap.error('empty run directory required')
    d.mkdir(parents=True,exist_ok=True);m=a.model_dir.resolve();q=a.qcp_dir.resolve()
    nspace='C08Neon' if a.side=='neon' else ('C08Spec' if a.side=='spec' else 'C08Rvv')+str(a.vlen)
    for src in [a.strategy_goal,PKG/'proof/qs8_array_strategy_proof.v',q/'Model.v',q/'out/unit_goal.v']:
        shutil.copyfile(src,d/src.name)
    cd=d/'case';cd.mkdir()
    shutil.copyfile(PKG/'proof/Qs8Spec.v',cd/'Qs8Spec.v')
    shutil.copyfile(PKG/'proof/ByteBridge.v',cd/'ByteBridge.v')
    shutil.copyfile(PKG/'proof/Qs8Neon.v',cd/'Qs8Neon.v')
    for f in ['FixedBridge.v','RvvChunk.v','CharRange.v','HeapReflect.v']+(['Qs8NeonFacts.v','NeonTail.v'] if a.side=='neon' else []):
        shutil.copyfile(PKG/'proof'/f,cd/f)
    flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
    flags+=['-Q',str(m/'neon'),'NeonLib','-Q',str(m/'rvv'),'VektoRvv',
            '-Q',str(d),nspace,'-Q',str(cd),'C08','-Q',str(d),'C08Strat']
    # Shared physical dir has two logical prefixes only for independent files;
    # explicit -load paths below use the final prefix. Keep distinct dirs instead.
    sd=d/'strategy';sd.mkdir()
    for f in ['qs8_array_strategy_goal.v','qs8_array_strategy_proof.v']:
        (d/f).rename(sd/f)
    flags=flags[:-3]+['-Q',str(sd),'']
    sf=sd/'qs8_array_strategy_proof.v'
    sp=sf.read_text().replace('From C08Strat Require Import qs8_array_strategy_goal.',
                              'Require Import qs8_array_strategy_goal.')
    ids=set(re.findall(r'Definition (qs8_array_strategy\d+) :=',(sd/'qs8_array_strategy_goal.v').read_text()))
    sp=sp[:sp.index('Lemma ')]+''.join(x.group()+'\n' for x in re.finditer(r'Lemma (qs8_array_strategy\d+)_correctness.*?Qed\.',sp,re.S) if x.group(1) in ids)
    sp+='\n'.join('Print Assumptions '+i+'_correctness.' for i in sorted(ids))+'\n'
    sf.write_text(sp)
    records=[];st={'argv':[sys.executable,*sys.argv],'jobs':a.jobs,'partial':True,'passed':False,
        'c_kernel_proved':False,'complete_unit_requested':a.complete_unit,'records':records,'finished':False,'rc':None}
    def save():(d/'status.json').write_text(json.dumps(st,indent=2)+'\n')
    def coq(f,seconds=600):
        cmd=['timeout',str(seconds),'prlimit','--as=34359738368','--',str(ROOT/'.local/qcp/env-exec.sh'),*flags,str(f)]
        t=time.monotonic();r=None
        with slot():r=subprocess.run(cmd,cwd=d,capture_output=True,text=True,timeout=seconds+10)
        (d/(f.stem+'.log')).write_text(r.stdout+r.stderr)
        item={'file':str(f),'argv':cmd,'rc':r.returncode,'seconds':round(time.monotonic()-t,3)}
        records.append(item);return item
    save()
    try:
        for f in [cd/'Qs8Spec.v',cd/'ByteBridge.v',cd/'Qs8Neon.v',cd/'FixedBridge.v',cd/'RvvChunk.v',cd/'CharRange.v',cd/'HeapReflect.v',*([cd/'Qs8NeonFacts.v',cd/'NeonTail.v'] if a.side=='neon' else []),sd/'qs8_array_strategy_goal.v',sd/'qs8_array_strategy_proof.v',d/'Model.v',d/'unit_goal.v']:
            r=coq(f,900)
            if r['rc']:raise RuntimeError('dependency failed: '+str(f))
        if a.strategy_only:
            st.update(finished=True,rc=3,strategy_proof_compiled=True)
            save();return 3
        goal=(d/'unit_goal.v').read_text()
        fields=re.findall(r'Axiom proof_of_(\w+) : (\w+)\.',goal[goal.index('Module Type VC_Correct'):])
        header=(q/'out/unit_proof_auto.v').read_text().split('Lemma ')[0]
        header=header.replace(f'From {nspace} Require Import unit_goal.',f'From {nspace} Require Import unit_goal Model.')
        header+='From NeonLib Require Import NeonLibFacts.\n'
        header+='From C08 Require Import RvvChunk CharRange HeapReflect.\n'
        if a.side=='neon':header+='From C08 Require Import Qs8NeonFacts NeonTail.\n'
        pre=r'''Ltac gl := repeat first [
  match goal with |- context [UIntArray.full _ _ ?l] => assert_fails (is_var l); generalize l; intro end |
  match goal with |- context [UCharArray.full _ _ ?l] => assert_fails (is_var l); generalize l; intro end |
  match goal with |- context [UShortArray.full _ _ ?l] => assert_fails (is_var l); generalize l; intro end].
Ltac qa := intros; rewrite ?sizeof_char, ?sizeof_int, ?sizeof_short, ?Z.mul_1_r, ?Z.mul_1_l, ?Z.rem_1_r, ?Z.mod_1_r in *; gl; entailer_with ltac:(lia);
  try (rewrite ?sizeof_char, ?sizeof_int, ?sizeof_short, ?sizeof_int64 in *; nia).
Ltac qb := intros; rewrite ?sizeof_char, ?sizeof_int, ?sizeof_short, ?Z.mul_1_r, ?Z.mul_1_l, ?Z.rem_1_r, ?Z.mod_1_r in *;
  unfold Model.UndefStructPredvint32m8_t, Model.UndefStructPredvint16m4_t, Model.UndefStructPredvint8m2_t;
  gl; entailer_with ltac:(lia);
  try (csimpl; entailer_with ltac:(lia));
  try (match goal with |- UIntArray.full _ _ _ |-- UIntArray.undef_full _ _ => apply UIntArray.full_to_undef_full end);
  try (match goal with |- UShortArray.full _ _ _ |-- UShortArray.undef_full _ _ => apply UShortArray.full_to_undef_full end);
  try (match goal with |- UCharArray.full _ _ _ |-- UCharArray.undef_full _ _ => apply UCharArray.full_to_undef_full end);
  try (repeat rewrite Z.add_0_r; cancel).
'''
        pre+=r'''Ltac weaken_live := repeat multimatch goal with |- ?L |-- ?R =>
  multimatch L with
  | context [UIntArray.full ?p ?n ?l] =>
    lazymatch R with context [UIntArray.undef_full p n] => sep_apply (UIntArray.full_to_undef_full p n l) end
  | context [UShortArray.full ?p ?n ?l] =>
    lazymatch R with context [UShortArray.undef_full p n] => sep_apply (UShortArray.full_to_undef_full p n l) end
  | context [UCharArray.full ?p ?n ?l] =>
    lazymatch R with context [UCharArray.undef_full p n] => sep_apply (UCharArray.full_to_undef_full p n l) end
  end end.
Ltac front_pures R := lazymatch R with
  | “ ?P ” => let H := fresh in assert (H:P) by (first [assumption|reflexivity|lia]); clear H
  | ?A && ?B => front_pures A; front_pures B
  | _ => idtac end.
Ltac spatial_part R := lazymatch R with
 | ?A || ?B => spatial_part A
 | ?A && ?B => spatial_part B
 | _ => constr:(R) end.
Ltac choose_or := first [
  match goal with |- _ |-- _ || _ => first [solve [apply or_left; choose_or] | solve [apply or_right; choose_or]] end |
  solve [match goal with |- _ |-- ?R => front_pures R end; gl; weaken_live; entailer_with ltac:(lia)]].
'''
        pre+='Ltac choose_common := first [\n match goal with |- _ |-- _ || _ => first [solve [apply or_left;choose_common] | solve [apply or_right;choose_common]] end |\n solve [entailer_with ltac:(lia)]].\n'
        if a.side=='neon':
            undef=['int8x8_t','int8x16_t','int16x4_t','int16x8_t','int32x4_t','uint16x4_t','uint32x2_t']
            pre=pre.replace('unfold Model.UndefStructPredvint32m8_t, Model.UndefStructPredvint16m4_t, Model.UndefStructPredvint8m2_t;',
                 'unfold '+', '.join('Model.UndefStructPred'+t for t in undef)+';')
        files=[]
        for name,typ in fields:
            if a.only and name not in a.only:continue
            f=d/(name+'.v')
            body=f'unfold {typ}; '
            if typ=='test_neon_entail_wit_1':
                body+='''right; intros; rewrite Z.sub_diag.
  assert (EA : sublist 0 0 A = nil) by (apply Zlength_nil_inv; rewrite Zlength_sublist; lia).
  assert (EB : sublist 0 0 B = nil) by (apply Zlength_nil_inv; rewrite Zlength_sublist; lia).
  rewrite EA, EB; unfold qs8_list; simpl; entailer!.'''
            elif typ in ['test_neon_return_wit_1','test_neon_return_wit_2']:
                body+='right; intros; rewrite Z.sub_0_r; entailer!.'
            elif typ in ['test_neon_entail_wit_2','test_neon_entail_wit_10','test_neon_entail_wit_12_1']:
                width=16 if typ=='test_neon_entail_wit_2' else 8
                body+=('left; ' if width==16 else '')+'''intros.
  prop_apply (char_full_range input_a_pre (batch_pre+7) A). Intros_p RA.
  prop_apply (char_full_range input_b_pre (batch_pre+7) B). Intros_p RB.
  rewrite sizeof_char, ?Z.mul_1_r in *.
  try subst input_a; try subst input_b; try subst output.
  replace (batch_pre-(batch-'''+str(width)+''')) with (batch_pre-batch+'''+str(width)+''') by ring.
  pose proof (neon_prefix_step'''+str(width)+''' (batch_pre-batch) (batch_pre+7) (batch_pre+7)
   azp bzp am bm sh ozp omin omax A B
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) RA RB) as E.
  unfold qs8_neon_block'''+str(width)+''' in E.
'''
                if width==16:body+='''  unfold qs8_neon_raw8 in E.
  rewrite !win_get_nested in E by lia.
'''
                body+='''  rewrite ?Z.add_0_r, ?Z.add_0_l in *.
  rewrite <- E.
  lazymatch type of E with ?L ++ ?V = _ =>
   pose proof (CharArray.full_merge_to_full output_pre (batch_pre-batch)
    (batch_pre-batch+'''+str(width)+''') L V ltac:(lia)) as HM end.
  replace (batch_pre-batch+'''+str(width)+'''-(batch_pre-batch)) with '''+str(width)+''' in HM by ring.
  rewrite sizeof_char, Z.mul_1_r in HM.
  sep_apply HM. '''
                body+=('entailer_with ltac:(lia).' if width==16 else 'destruct (Z.eq_dec batch 8); choose_or.')
            elif typ.startswith('test_neon_partial_solve_wit_') and typ.rsplit('_',1)[1].isdigit() and int(typ.rsplit('_',1)[1]) in [112,113,114,115,132,133,134,135,148,149,150,151]:
                num=int(typ.rsplit('_',1)[1])
                body+='intros _; unfold '+typ+'_aux; intros; rewrite sizeof_char, ?Z.mul_1_r in *; subst batch; gl.\n'
                if num<=115:
                    body+='  sep_apply (CharArray.undef_full_split_to_undef_full output 4 '+str({112:7,113:6,114:5,115:4}[num])+' ltac:(lia)).\n'
                elif num in [132,133]:
                    body+='  sep_apply (CharArray.undef_full_split_to_undef_full (output+4) 2 '+str({132:3,133:2}[num])+' ltac:(lia)).\n'
                elif num in [134,135]:
                    body+='  sep_apply (CharArray.undef_full_split_to_undef_full output 2 '+str({134:3,135:2}[num])+' ltac:(lia)).\n'
                body+='  rewrite ?sizeof_char, ?Z.mul_1_r in *; entailer_with ltac:(lia).'
                if num<=135:body+=' all: try (replace (output+4+2) with (output+6) by ring); apply derivable1_refl.'
            elif re.fullmatch(r'test_neon_entail_wit_12_[2-8]',typ):
                number=int(typ.rsplit('_',1)[1]);bval={2:7,3:3,4:5,5:1,6:6,7:2,8:4}[number]
                body+='''left; intros.
  prop_apply (char_full_range input_a_pre (batch_pre+7) A). Intros_p RA.
  prop_apply (char_full_range input_b_pre (batch_pre+7) B). Intros_p RB.
  rewrite sizeof_char, ?Z.mul_1_r, ?Z.sub_0_r in *.
  subst batch.
  repeat multimatch goal with |- ?L |-- _ =>
   multimatch L with context [UCharArray.full output ?n ?xs] =>
    sep_apply (ByteBridge.byte_array_unsigned_signed output n xs) end end.
  repeat multimatch goal with |- ?L |-- _ =>
   multimatch L with context [UCharArray.full (output+4) ?n ?xs] =>
    sep_apply (ByteBridge.byte_array_unsigned_signed (output+4) n xs) end end.
  assert (RA1:forall j,0<=j<Zlength A -> -128<=Znth j A 0<=127) by (intros;apply RA;lia).
  assert (RB1:forall j,0<=j<Zlength B -> -128<=Znth j B 0<=127) by (intros;apply RB;lia).
  pose proof (neon_tail_prefix_step (batch_pre-'''+str(bval)+') '+str(bval)+''' azp bzp am bm sh ozp omin omax A B
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) RA1 RB1) as E.
  unfold tail_bytes in E; cbn zeta in E.
  unfold store4,store2,store1 in E.
  replace (batch_pre-'''+str(bval)+'+'+str(bval)+''') with batch_pre in E by ring.
  merge_prefix output_pre.
  lazymatch type of E with ?Expected = _ =>
   lazymatch goal with |- ?L |-- _ =>
    multimatch L with context [CharArray.full output_pre ?nn ?Actual] =>
     assert (EA:Actual=Expected) by (repeat rewrite app_assoc; reflexivity);
     assert (EN:nn=batch_pre) by lia;
     try rewrite EN; try rewrite EA; rewrite E
    end end end.
  rewrite ?CharArray.undef_full_empty.
  gl; entailer_with ltac:(lia).'''
            elif typ in ['test_neon_entail_wit_3','test_neon_entail_wit_11']:
                body+='''intros; rewrite sizeof_char, ?Z.mul_1_r, ?Z.add_0_r in *.
  unfold qs8_neon_block8 in *.
  lazymatch goal with |- ?L |-- ?R => let M := spatial_part R in
    apply (derivable1_trans L M R);
    [ gl; reflective_weaken
    | generalize M; intro common_heap;
      assert (batch=1 \/ batch=2 \/ batch=3 \/ batch=4 \/ batch=5 \/ batch=6 \/ batch=7) as EC by lia;
      destruct EC as [EC|[EC|[EC|[EC|[EC|[EC|EC]]]]]]; subst batch;
      try solve [exfalso;lia]; choose_common ] end.'''
            elif re.fullmatch(r'test_neon_entail_wit_[4-9]_\d+',typ):
                body+='''intros; rewrite sizeof_char, ?Z.mul_1_r, ?Z.add_0_r in *.
  unfold qs8_neon_block8 in *.
  assert (batch=1 \/ batch=2 \/ batch=3 \/ batch=4 \/ batch=5 \/ batch=6 \/ batch=7) as EC by lia.
  destruct EC as [EC|[EC|[EC|[EC|[EC|[EC|EC]]]]]]; subst batch;
  try solve [exfalso; lia]; choose_or.'''
            elif typ in ['equivalent_partial_solve_wit_3','equivalent_partial_solve_wit_4']:
                definition=goal[goal.index('Definition '+typ+' :='):]
                definition=definition.split('\nDefinition ',1)[0]
                ptr='out_a' if typ.endswith('_3') else 'out_b'
                if '('+ptr+': Z)' not in definition:ptr+='_pre'
                batchname='batch' if '(batch: Z)' in definition else 'batch_pre'
                body+='''intros; rewrite sizeof_char in *.
  sep_apply (CharArray.full_split_to_missing_i '''+ptr+' i '+batchname+'''
   (qs8_list azp bzp am bm sh ozp omin omax (sublist 0 '''+batchname+''' A) (sublist 0 '''+batchname+''' B)) 0 ltac:(lia)).
  rewrite sizeof_char. entailer_with ltac:(lia).'''
            elif typ=='test_rvv_return_wit_1':
                body+='right; intros; assert (batch=0) by lia; subst batch; rewrite Z.sub_0_r; entailer!.'
            elif typ=='test_rvv_entail_wit_2':
                args=str(a.vlen//4)+' (batch_pre-batch) retval_2 (batch_pre+7) (batch_pre+7) azp bzp am bm sh ozp omin omax A B T_2 T_3 T_4 T_5 T_6 T_7 T_8 T_9 T_10 T_11 T_12'
                body+='''left; intros.
  prop_apply (char_full_range input_a_pre (batch_pre+7) A). Intros_p RA.
  prop_apply (char_full_range input_b_pre (batch_pre+7) B). Intros_p RB.
  rewrite sizeof_char in *.
  try subst input_a; try subst input_b; try subst output.
  replace (input_a_pre + (batch_pre-batch)*1-input_a_pre) with (batch_pre-batch) by ring.
  replace (input_b_pre + (batch_pre-batch)*1-input_b_pre) with (batch_pre-batch) by ring.
  replace (batch_pre-(batch-retval_2)) with (batch_pre-batch+retval_2) by ring.
  pose proof (rvv_prefix_step '''+args+''' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) RA RB) as E.
  unfold rvv_chunk in E. rewrite <- E.
  pose proof (CharArray.full_merge_to_full output_pre (batch_pre-batch)
    (batch_pre-batch+retval_2)
    (qs8_list azp bzp am bm sh ozp omin omax (sublist 0 (batch_pre-batch) A) (sublist 0 (batch_pre-batch) B))
    (rvv_chunk '''+str(a.vlen//4)+''' retval_2 azp bzp am bm sh ozp omin omax
      (sublist (batch_pre-batch) (batch_pre+7) A) (sublist (batch_pre-batch) (batch_pre+7) B)
      T_2 T_3 T_4 T_5 T_6 T_7 T_8 T_9 T_10 T_11 T_12) ltac:(lia)) as HM.
  replace (batch_pre-batch+retval_2-(batch_pre-batch)) with retval_2 in HM by ring.
  rewrite sizeof_char in HM. unfold rvv_chunk in HM.
  sep_apply HM.
  entailer_with ltac:(lia).
  apply store_uint64_undef_store_uint64.'''
            elif typ=='test_rvv_entail_wit_1':
                body+='''right; intros; assert (T=nil) by (apply Zlength_nil_inv; lia); subst T retval;
  rewrite app_nil_r, Z.sub_diag;
  replace ((-azp)*am-bzp*bm) with (-(azp*am)-bzp*bm) by ring;
  assert (EA : sublist 0 0 A = nil) by (apply Zlength_nil_inv; rewrite Zlength_sublist; lia);
  assert (EB : sublist 0 0 B = nil) by (apply Zlength_nil_inv; rewrite Zlength_sublist; lia);
  rewrite EA, EB; unfold qs8_list; simpl; entailer!; ring.'''
            elif typ.endswith('_pure'):
                body+='first [solve [right; qa] | solve [left; qa] | solve [qa]].'
            elif typ.endswith('_safety_wit_1') or '_safety_wit_' in typ:
                body+='qa.'
            elif typ=='test_rvv_partial_solve_wit_23':
                body+='''intros _; unfold test_rvv_partial_solve_wit_23_aux; intros.
  gl.
  sep_apply (CharArray.undef_full_split_to_undef_full output retval batch ltac:(lia)).
  rewrite sizeof_char in *. entailer_with ltac:(lia).'''
            elif typ+'_aux' in goal:
                body+=f'intros _; unfold {typ}_aux; qb.'
            else:body+='first [solve [right; qb] | solve [left; qb] | solve [qb]].'
            f.write_text(header+pre+f'Lemma checked_{name} : {typ}.\nProof. {body}\nQed.\nPrint Assumptions checked_{name}.\n')
            files.append(f)
        with ThreadPoolExecutor(max_workers=a.jobs) as pool:results=list(pool.map(coq,files))
        st.update(finished=True,rc=3,actual_fields=len(fields),compiled=sum(r['rc']==0 for r in results),
                  failed=[Path(r['file']).stem for r in results if r['rc']])
        st['strategy_assumptions']=audit((d/'qs8_array_strategy_proof.log').read_text(),len(ids))
        st['field_assumptions']={Path(r['file']).stem:audit((d/(Path(r['file']).stem+'.log')).read_text(),1)
            for r in results if r['rc']==0}
        if a.complete_unit and len(results)==len(fields) and not st['failed']:
            text=header+'Require Import qs8_array_strategy_proof.\n'
            text+='From '+nspace+' Require Import '+' '.join(n for n,t in fields)+'.\n'
            text+='Module Checked <: VC_Correct.\n'
            for i in sorted(ids):text+='Definition '+i+'_correctness := qs8_array_strategy_proof.'+i+'_correctness.\n'
            for n,t in fields:text+='Definition proof_of_'+n+' := checked_'+n+'.\n'
            text+='End Checked.\n'
            text+='\n'.join('Print Assumptions Checked.proof_of_'+n+'.' for n,t in fields)+'\n'
            final=d/'FinalCheck.v';final.write_text(text)
            r=coq(final,900)
            if r['rc']:raise RuntimeError('typed VC_Correct assembly failed')
            st['final_assumptions']=audit((d/'FinalCheck.log').read_text(),len(fields))
            st.update(rc=0,partial=False,passed=True,c_kernel_proved=True)
        print('VC probe:',st['compiled'],'/',st['actual_fields'],'compiled;', 'complete' if st['rc']==0 else 'partial',flush=True)
    except Exception as e:
        st.update(finished=True,rc=1,error=repr(e));print(repr(e),file=sys.stderr)
    save();return st['rc']

if __name__=='__main__':raise SystemExit(main())
