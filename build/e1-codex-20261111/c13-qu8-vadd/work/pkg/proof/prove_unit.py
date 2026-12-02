#!/usr/bin/env python3
"""Compile individual actual QCP VC fields, with explicit final interface closure.
Development runner: missing fields remain missing; no Admitted or timeout tactics.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import time
PKG=Path(__file__).resolve().parents[1]; REPO=Path('/srv/home/yuechunsun/tools/lean')
ENV=REPO/'.local/qcp/env-exec.sh'

def limit(): resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,16*1024**3))

def main():
 p=argparse.ArgumentParser();p.add_argument('--goal',type=Path,required=True);p.add_argument('--namespace',required=True)
 p.add_argument('--models-dir',type=Path,required=True);p.add_argument('--out-dir',type=Path,required=True)
 p.add_argument('--strategy-dir',type=Path)
 p.add_argument('--c-unit',type=Path,help='actual C type declarations for generated undefined-struct predicates')
 p.add_argument('--only',nargs='+',help='development selection; never produces a complete VC_Correct verdict')
 p.add_argument('--jobs',type=int,default=32);p.add_argument('--coqc-timeout',type=int,default=180)
 a=p.parse_args();rd=a.out_dir.resolve();rd.mkdir(parents=True,exist_ok=True);m=a.models_dir.resolve();ns=a.namespace
 if a.strategy_dir:
  for source in a.strategy_dir.resolve().iterdir():
   if source.suffix in ('.v','.vo','.vos','.vok','.glob'): shutil.copyfile(source,rd/source.name)
 flags=json.loads((REPO/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
 maps=['-Q',str(m/'neon'),'NeonLib','-Q',str(m/'rvv'),'VektoRvv','-Q',str(m/'spec'),'C13','-Q',str(rd),ns]
 original=a.goal.read_text();g=rd/a.goal.name;stem=g.stem
 cell_names=sorted(set(re.findall(r'\bUndefStructPred(\w+)\b',original)))
 if cell_names:
  assert a.c_unit,'undefined-struct predicates require --c-unit'
  c=a.c_unit.read_text();layouts={}
  for tag,kind,n,name in re.findall(r'typedef struct (\w+) \{ (unsigned (?:char|short|int)) s\[(\d+)\]; \} (\w+);',c):
   assert tag==name;layouts[name]=(kind,int(n))
  shutil.copyfile(PKG/'proof/FieldAddr.v',rd/'FieldAddr.v')
  cells='From Coq Require Import ZArith String List.\nFrom SimpleC.SL Require Export Mem SeparationLogic.\n'+f'Require Export {ns}.FieldAddr.\n'+'Import Snaive_C_Rules64.\nLocal Open Scope string_scope.\nLocal Open Scope sac.\n'
  for name in cell_names:
   kind,n=layouts[name];arr={'unsigned char':'UCharArray','unsigned short':'UShortArray','unsigned int':'UIntArray'}[kind]
   cells+=f'Definition UndefStructPred{name} (p:Z) : Assertion := {arr}.undef_full &(p # "{name}" ->ₛ "s") {n}.\n'
  (rd/'Cells.v').write_text(cells)
  raw=f'Require Import {ns}.Cells.\n'+original
 else:raw=original
 g.write_text(raw)
 fields=re.findall(r'^Axiom (proof_of_\w+) : (\w+)\.',raw[raw.index('Module Type VC_Correct'):],re.M)
 all_fields=list(fields)
 if a.only:fields=[f for f in fields if f[1] in a.only]
 status={'kind':'actual-QCP-VC-compilation','argv':[sys.executable]+sys.argv,'cwd':str(Path.cwd()),'jobs':a.jobs,'process_memory_GiB':16,'coqc_timeout_seconds':a.coqc_timeout,
         'goal_sha256':hashlib.sha256(a.goal.read_bytes()).hexdigest(),'compiled_goal_sha256':hashlib.sha256(g.read_bytes()).hexdigest(),
         'additive_cell_import_only':g.read_text().endswith(original),'goal':str(a.goal.resolve()),'fields':len(fields),'complete_field_count':len(all_fields),
         'commands':[],'results':[],'partial':True,'passed':False,'started':time.time()}
 def compile(f):
  cmd=list(map(str,[ENV]+flags+maps+[f]));start=time.time()
  try:
   r=subprocess.run(cmd,cwd=rd,capture_output=True,text=True,timeout=a.coqc_timeout,preexec_fn=limit)
   rc=r.returncode;output=r.stdout+r.stderr
  except subprocess.TimeoutExpired: rc=124;output='outer coqc timeout\n'
  (rd/(f.stem+'.log')).write_text(output)
  status['commands'].append({'argv':cmd,'rc':rc,'seconds':time.time()-start})
  return rc
 rc=1
 try:
  if cell_names:
   assert compile(rd/'FieldAddr.v')==0,'forward field-address lemma failed'
   assert compile(rd/'Cells.v')==0,'generated cell definitions failed'
  helpers=['RvvFunctional','RvvBlock'] if ns.startswith('C13Rvv') else (['RvvFunctional','NeonFunctional','NeonPacking','NeonBlock'] if ns.startswith('C13Neon') else [])
  for helper in helpers:
   h=(PKG/'proof'/f'{helper}.v').read_text().replace('From C13Functional Require Import RvvFunctional.',f'From {ns} Require Import RvvFunctional.').replace('From C13NeonFunctional Require Import NeonFunctional.',f'From {ns} Require Import NeonFunctional.').replace('From C13Packing Require Import NeonPacking.',f'From {ns} Require Import NeonPacking.')
   (rd/f'{helper}.v').write_text(h)
   assert compile(rd/f'{helper}.v')==0,helper+' failed'
  assert compile(g)==0,'goal did not typecheck (see goal log)'
  head=raw[:raw.index('(*----- Function')]+f'\nRequire Import {ns}.{stem}.\n'
  head+='Require Import C13.Casts.\n'
  if helpers:head+=''.join(f'Require Import {ns}.{h}.\n' for h in helpers)+'Require Import C13.MemoryFacts.\n'
  if ns.startswith('C13Neon'):head+='Module N := NeonLib.NeonLib.\n'
  head+='''Ltac abs1 F := match goal with |- context[F _ _ ?l] =>
    tryif is_var l then fail else (let X := fresh "gl" in set (X:=l) in *; clearbody X) end.
Ltac abs_lists := repeat first [abs1 UIntArray.full | abs1 UShortArray.full | abs1 UCharArray.full].
Ltac c13_strip := repeat (apply _derivable1_andp_intros).
Ltac c13_bits b :=
 let H := fresh "Hsmall" in
 assert (H:b=0 \/ b=1 \/ b=2 \/ b=3 \/ b=4 \/ b=5 \/ b=6 \/ b=7) by lia;
 destruct H as [H|[H|[H|[H|[H|[H|[H|H]]]]]]]; subst b; cbn in *; lia.
Ltac c13_arith := first [lia | match goal with b:Z |- _ => c13_bits b end].
Ltac c13_pure := apply dump_spatial_left; first [assumption | c13_arith].
Ltac c13_forget F U lem := match goal with |- ?L |-- ?R =>
 match R with context[U ?p ?n] => match L with context[F p n ?xs] => sep_apply (lem p n xs) end end end.
Ltac c13_splits := repeat match goal with |- ?L |-- ?R =>
 match R with context[UCharArray.undef_full ?p ?n] =>
 match L with context[UCharArray.undef_full p ?m] =>
 tryif unify n m then fail else sep_apply (UCharArray.undef_full_split_to_undef_full p n m ltac:(c13_arith))
 end end end.
Ltac c13_forgets := repeat first
 [c13_forget UIntArray.full UIntArray.undef_full UIntArray.full_to_undef_full
 |c13_forget UShortArray.full UShortArray.undef_full UShortArray.full_to_undef_full
 |c13_forget UCharArray.full UCharArray.undef_full UCharArray.full_to_undef_full].
'''
  def one(item):
   j,(name,ty)=item;file=rd/f'vc{j:03d}.v'
   body=re.search(r'^Definition '+re.escape(ty)+r' :=(.*?)(?=^Definition|^Module)',raw,re.S|re.M)[1]
   branch='right; ' if body.lstrip().startswith('(') and '\\/' in body else ''
   norm='rewrite ?sizeof_uchar, ?sizeof_ushort, ?sizeof_uint in *; '
   tactic=f'unfold {ty}; {branch}intros; {norm}entailer!.'
   if ty in ('compare_outputs_partial_solve_wit_1','compare_outputs_partial_solve_wit_2'):
    ptr='left_pre' if ty.endswith('_1') else 'right_pre'
    tactic=f'unfold {ty}; intros right_pre left_pre n_pre V i; intros; sep_apply (UCharArray.full_split_to_missing_i {ptr} i n_pre V 0 ltac:(lia)); entailer!.'
   elif ty.endswith('_pure'):
    tactic=f'unfold {ty}; {branch}intros; {norm}abs_lists; c13_strip. all: c13_pure.'
   elif re.search(r'^Definition '+re.escape(ty)+r'_aux\b',raw,re.M) or '_partial_solve_' in ty:
    unfoldcells=('unfold '+', '.join('Cells.UndefStructPred'+n for n in cell_names)+' in *; ') if cell_names else ''
    aux=bool(re.search(r'^Definition '+re.escape(ty)+r'_aux\b',raw,re.M))
    beginning=f'unfold {ty}, {ty}_aux; intros _; intros; ' if aux else f'unfold {ty}; {branch}intros; '
    modelnorm='unfold rv_vreinterpret in *; ' if ns.startswith('C13Rvv') else ''
    fieldnorm='rewrite ?c13_field_eval in *; ' if cell_names else ''
    if ty=='test_neon_partial_solve_wit_85':fieldnorm+='replace (output+4*1+2*1) with (output+(4+2)*1) by ring; '
    tactic=beginning+f'{norm}{unfoldcells}{fieldnorm}{modelnorm}abs_lists; c13_strip. all: first [c13_pure | c13_forgets; c13_splits; rewrite ?sizeof_uchar; sepcon_assoc_change; cancel].'
   if ty=='test_rvv_safety_wit_7':
    tactic=f'unfold {ty}; right; intros; pose proof (signed_Lastnbits_range (1*2^(Sh-1)) 32 ltac:(lia)); entailer!.'
   if ty=='test_rvv_safety_wit_13':
    tactic=f'''unfold {ty}; right; intros;
      rewrite c13_bias_decoder_casts by lia; rewrite c13_shift_decoder by lia;
      pose proof (c13_fused_bound Az Bz Ma Mb Sh ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
      unfold c13_bias in *; entailer!.'''
   if ty.startswith('test_rvv_return_wit_'):
    tactic=f'''unfold {ty}; {branch}intros;
      assert (batch=0) by lia; subst batch;
      assert (k=batch_pre) by lia; subst k;
      rewrite ?Z.sub_0_r, ?UCharArray.undef_full_empty; entailer!.'''
   if ty in ('test_rvv_entail_wit_1','test_rvv_entail_wit_3'):
    tactic=f'''unfold {ty}; {branch}intros;
      rewrite c13_bias_decoder_casts in * by lia; rewrite c13_shift_decoder in * by lia;
      assert (T=nil) by (apply Zlength_nil_inv; lia); subst T;
      rewrite ?app_nil_r, ?Z.sub_diag in *;
      unfold c13_bias; cbn [c13_values]; entailer!; try reflexivity.'''
   if ty in ('test_rvv_entail_wit_2','test_rvv_entail_wit_4'):
    eq=ty.endswith('_2');last=12 if eq else 13
    tails=' '.join('T_'+str(j) for j in range(2,last+1))
    cap=int(re.search(r'(\d+)$',ns)[1])//4
    lemma='c13_rvv_equal_block' if eq else 'c13_rvv_general_block'
    premises=' '.join(['ltac:(lia)']*6)+' HAb HBb Hparams'+(' ltac:(lia)' if eq else '')
    tactic=f'''unfold {ty}; left; intros.
      {norm}rewrite ?Z.mul_1_r in *.
      subst input_a input_b output fused_bias.
      replace (input_a_pre+k_2-input_a_pre) with k_2 in * by ring.
      replace (input_b_pre+k_2-input_b_pre) with k_2 in * by ring.
      sep_apply (c13_uchar_keep_bytes input_a_pre (batch_pre+7) A); Intros.
      match goal with H:Forall _ A |- _ => pose proof H as HAb end.
      sep_apply (c13_uchar_keep_bytes input_b_pre (batch_pre+7) B); Intros.
      match goal with H:Forall _ B |- _ => pose proof H as HBb end.
      assert (Hparams:c13_params Az Bz Ma Mb Sh Oz Lo Hi)
        by (unfold c13_params; repeat split; lia).
      pose proof ({lemma} batch_pre k_2 retval_2 {cap} Az Bz Ma Mb Sh Oz Lo Hi
         A B {tails} {premises}) as Hvalues.
      match goal with |- ?L |-- ?R =>
        match L with context[UCharArray.full (output_pre+k_2) retval_2 ?V] =>
          sep_apply (c13_uchar_prefix_join output_pre k_2 retval_2
            (c13_values k_2 Az Bz Ma Mb Sh Oz Lo Hi A B) V ltac:(lia) ltac:(lia))
        end end.
      rewrite Hvalues.
      Exists (k_2+retval_2).
      replace (output_pre+k_2+retval_2) with (output_pre+(k_2+retval_2)) by ring.
      abs_lists; c13_strip. all: first [c13_pure | sepcon_assoc_change; cancel].'''
   if ty=='test_neon_entail_wit_1':
    tactic=f'''unfold {ty}; left; intros.
      {norm}
      sep_apply (c13_uchar_keep_bytes input_a_pre (batch_pre+7) A); Intros.
      sep_apply (c13_uchar_keep_bytes input_b_pre (batch_pre+7) B); Intros.
      Exists 0. unfold c13_bytes. cbn [c13_values].
      rewrite ?UCharArray.full_empty, ?Z.add_0_r, ?Z.mul_0_l.
      entailer!.'''
   if ty=='test_neon_return_wit_9':
    tactic=f'unfold {ty}; right; intros; assert (batch=0) by lia; subst batch; rewrite Z.sub_0_r; entailer!.'
   if ty=='test_neon_entail_wit_2':
    tactic=f'''unfold {ty}; left; intros.
      {norm}rewrite ?Z.mul_1_r in *.
      subst input_a input_b output.
      replace (input_a_pre+k_2-input_a_pre) with k_2 in * by ring.
      replace (input_b_pre+k_2-input_b_pre) with k_2 in * by ring.
      unfold c13_bytes in *.
      match goal with H:Forall _ A |- _ => pose proof H as HAb end.
      unfold c13_bytes in *.
      match goal with H:Forall _ B |- _ => pose proof H as HBb end.
      assert (Hparams:c13_params Az Bz Ma Mb Sh Oz Lo Hi)
        by (unfold c13_params; repeat split; lia).
      pose proof (c13_neon_prefix A B k_2 Az Bz Ma Mb Sh Oz Lo Hi
        HAb HBb ltac:(lia) ltac:(lia) ltac:(lia) Hparams) as Hvalues.
      unfold c13_neon8 in Hvalues.
      replace (batch_pre-batch) with k_2 by lia.
      match goal with |- ?L |-- ?R =>
        match L with context[UCharArray.full (output_pre+k_2) 8 ?V] =>
          sep_apply (c13_uchar_prefix_join output_pre k_2 8
            (c13_values k_2 Az Bz Ma Mb Sh Oz Lo Hi A B) V ltac:(lia) ltac:(lia))
        end end.
      rewrite Hvalues.
      assert (Hmod:Z.rem (k_2+8) 8=0).
      {{ rewrite Z.rem_mod_nonneg by lia. rewrite Z.add_mod by lia. change ((k_2 mod 8+0) mod 8=0).
         rewrite Z.add_0_r, Z.mod_mod by lia. rewrite <- Z.rem_mod_nonneg by lia. assumption. }}
      Exists (k_2+8).
      replace (output_pre+k_2+8) with (output_pre+(k_2+8)) by ring.
      abs_lists; c13_strip. all: first [c13_pure | sepcon_assoc_change; cancel].'''
   if ty=='test_neon_return_wit_8':
    tactic=f'unfold {ty}; right; intros; {norm}exfalso; c13_bits batch.'
   if ty.startswith('test_neon_return_wit_') and int(ty.rsplit('_',1)[1])<=7:
    rem={1:7,2:3,3:5,4:1,5:6,6:2,7:4}[int(ty.rsplit('_',1)[1])]
    parts=[];prefix='c13_values k Az Bz Ma Mb Sh Oz Lo Hi A B';m='k';reg='V';offset=0
    for width in (4,2,1):
     if not rem & width:continue
     if offset:
      rawpos='(4+2)' if offset==6 else str(offset)
      parts.append(f'replace (output_pre+k+{rawpos}) with (output_pre+({m})) by ring.')
     if width==4:Y=f'N.n_vst1_lane_u32 (N.n_vreinterpret_u32_u8 {reg}) 0'
     elif width==2:Y=f'N.n_vst1_lane_u16 (N.n_vreinterpret_u16_u8 {reg}) 0'
     else:Y=f'N.n_vst1_lane_u8 {reg} 0'
     parts.append(f'sep_apply (c13_uchar_prefix_join output_pre ({m}) {width} ({prefix}) ({Y}) ltac:(lia) ltac:(lia)).')
     prefix=f'({prefix} ++ {Y})';m+=f'+{width}';offset+=width
     if width in (4,2):reg=f'(N.n_vext_u8 {reg} {reg} {width})'
    joins='\n      '.join(parts)
    tactic=f'''unfold {ty}; left; intros.
      {norm}rewrite ?Z.mul_1_r in *.
      assert (Hbatch:batch={rem}) by c13_arith. subst batch.
      subst input_a input_b output.
      replace (input_a_pre+k-input_a_pre) with k in * by ring.
      replace (input_b_pre+k-input_b_pre) with k in * by ring.
      replace (batch_pre-{rem}) with k by lia.
      rewrite ?UCharArray.undef_full_empty.
      fold (c13_neon8 (N.n_vld1_u8 (N.win_get k 8 A))
        (N.n_vld1_u8 (N.win_get k 8 B)) Az Bz Ma Mb Sh Oz Lo Hi).
      remember (c13_neon8 (N.n_vld1_u8 (N.win_get k 8 A))
        (N.n_vld1_u8 (N.win_get k 8 B)) Az Bz Ma Mb Sh Oz Lo Hi) as V eqn:HV.
      unfold c13_bytes in *.
      match goal with H:Forall _ A |- _ => pose proof H as HAb end.
      unfold c13_bytes in *.
      match goal with H:Forall _ B |- _ => pose proof H as HBb end.
      assert (Hparams:c13_params Az Bz Ma Mb Sh Oz Lo Hi)
        by (unfold c13_params; repeat split; lia).
      pose proof (c13_neon_tail_prefix A B k {rem} Az Bz Ma Mb Sh Oz Lo Hi
        HAb HBb ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hparams) as Hvalues.
      unfold c13_neon_tail_bytes in Hvalues.
      cbn -[c13_neon8 c13_values N.n_vld1_u8 N.win_get
        N.n_vst1_lane_u32 N.n_vst1_lane_u16 N.n_vst1_lane_u8
        N.n_vreinterpret_u32_u8 N.n_vreinterpret_u16_u8 N.n_vext_u8] in Hvalues.
      rewrite ?app_nil_r in Hvalues.
      rewrite <- HV in Hvalues.
      assert (Hend:k+{rem}=batch_pre) by lia. rewrite Hend in Hvalues.
      {joins}
      rewrite ?app_assoc in Hvalues.
      rewrite Hvalues.
      match goal with |- ?L |-- ?R =>
        match L with context[UCharArray.full output_pre ?m ?X] =>
          replace m with batch_pre by lia
        end end.
      abs_lists; c13_strip. all: first [c13_pure | sepcon_assoc_change; cancel].'''
   file.write_text(head+f'Lemma proved : {ty}.\nProof. {tactic}\nQed.\n')
   code=compile(file)
   return {'field':name,'type':ty,'file':file.name,'rc':code}
  with ThreadPoolExecutor(max_workers=a.jobs) as pool: status['results']=list(pool.map(one,enumerate(fields)))
  if all(x['rc']==0 for x in status['results']) and not a.only:
   code=f'Require Import {ns}.{stem}.\n'+''.join(f'Require {ns}.vc{j:03d}.\n' for j in range(len(fields)))
   code+=f'Module Checked : {ns}.{stem}.VC_Correct.\n'
   if a.strategy_dir:code+=f'Include {ns}.c13_strategy_proof.Checked.\n'
   for j,(name,ty) in enumerate(fields): code+=f'Definition {name} : {ty} := {ns}.vc{j:03d}.proved.\n'
   code+='End Checked.\n'+''.join('Print Assumptions Checked.'+name+'.\n' for name,_ in fields)
   (rd/'Final.v').write_text(code)
   assert compile(rd/'Final.v')==0,'final interface failed'
   log=(rd/'Final.log').read_text()
   allow={l.split('#')[0].strip().split()[0] for l in (REPO/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if l.split('#')[0].strip()}
   seen=set(re.findall(r'^(\S+)\s*:',log,re.M))-{'Axioms'}
   assert seen<=allow,'assumptions outside allowlist: '+str(seen-allow)
   assert not any(n.rsplit('.',1)[-1]=='addr_of_arrow_field_inv' for n in seen)
   assert log.count('Axioms:')+log.count('Closed under the global context')==len(fields)
   status['assumptions_checked']=True
   status['interface_compiled']=True;status['passed']=True;status['partial']=False;rc=0
  else: rc=3
 except Exception as e: status['error']=str(e)
 finally:
  status['rc']=rc;status['seconds']=time.time()-status['started']
  (rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
  print('actual fields',len(fields),'proved',sum(x['rc']==0 for x in status['results']),'rc',rc)
 return rc
if __name__=='__main__': sys.exit(main())
