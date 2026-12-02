From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel.
From XtRvv Require Import NeonModel Arith RvvState RvvArithmetic RvvFacts Memory GridPhase WordValues RvvValues RvvPhase.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Ltac xt_rvv_prepare :=
 try match goal with H:xt_rdomain _ _ _ _ _ _ _ _ _ _ |- _ =>
  let K:=fresh "Hdomain_facts" in pose proof H as K;
  unfold xt_rdomain in K;
  repeat match type of K with _ /\ _ => destruct K as [? K] end
 end;
 unfold xt_rstrides,xt_rptr,xt_rcursor in *;
 repeat match goal with H:_ /\ _ |- _ => destruct H end;
 vc_sz;vc_quot.

Ltac xt_rvv_guard W H Si :=
 let HW:=fresh "Hwidth_bound" in
 pose proof(xt_rwidth_bound W H Si ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as HW;
 repeat match goal with E:context[unsigned_last_nbits (?c+8) 64] |- _ =>
  let K:=fresh "Hguard_bits" in
  assert(K:unsigned_last_nbits(c+8)64=c+8) by
   (unfold unsigned_last_nbits;change(2^64) with 18446744073709551616;apply Z.mod_small;lia);
  rewrite K in E;clear K
 end.

Ltac xt_rvv_offsets :=
 repeat match goal with
 | |- context[rv_ustrided_tuple _ _ _ ?off _ _ _] => progress(ring_simplify off)
 | K:context[rv_ustrided_tuple _ _ _ ?off _ _ _] |- _ => progress(ring_simplify off in K)
 end.

Ltac xt_rvv_bits W H Si So Pi Po :=
 repeat match goal with
 | |- context[unsigned_last_nbits (?c*(So/4)) 64] =>
  let E:=fresh "Houtput_bits" in
  assert(E:unsigned_last_nbits(c*(So/4))64=c*(So/4)) by
   (apply(xt_rcolumn_offset_64 W H So Po c);lia);
  rewrite E
 | |- context[unsigned_last_nbits (?r*(Si/4)) 64] =>
  let E:=fresh "Hinput_bits" in
  assert(E:unsigned_last_nbits(r*(Si/4))64=r*(Si/4)) by
   (apply(xt_rrow_offset_64 W H Si r);lia);
  rewrite E
 end.

Ltac xt_rvv_extract W H So Po m :=
 match goal with
 | |- context[UIntArray.mixed_full Po ?k (sublist 0 ?k ?L)] =>
  let n:=constr:(xt_nout W H So) in
  let HL:=fresh "Houtput_length" in
  assert(HL:Zlength L=n) by (rewrite ?xt_mput_length,?xt_rpart_length;lia);
  match k with ?r+?c*(So/4) =>
   let HB:=fresh "Houtput_window" in
   pose proof(xt_routput_bounds W H So r m c ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as HB;
   destruct HB as [? ?]
  end;
  match goal with |- context[UIntArray.undef_full ?dest m] =>
   let E:=fresh "Hstore_address" in assert(E:dest=Po+k*4) by ring; rewrite E
  end;
  match goal with |- context[UIntArray.mixed_full ?suf _ (sublist (k+m) n L)] =>
   let E:=fresh "Hsuffix_address" in assert(E:suf=Po+(k+m)*4) by ring; rewrite E
  end;
  sep_apply(xt_mix_extract Po n L k m HL ltac:(lia) ltac:(lia))
 end.

Ltac xt_rvv_merge W H So Po m :=
 match goal with
 | |- context[UIntArray.mixed_full Po ?k (sublist 0 ?k ?L)] =>
  let n:=constr:(xt_nout W H So) in
  let HL:=fresh "Houtput_length" in
  assert(HL:Zlength L=n) by (rewrite ?xt_mput_length,?xt_rpart_length;lia);
  match goal with |- context[UIntArray.full ?dest m ?V] =>
   let E:=fresh "Hstore_address" in assert(E:dest=Po+k*4) by ring;rewrite E;
   match goal with |- context[UIntArray.mixed_full ?suf _ (sublist (k+m) n L)] =>
    let ES:=fresh "Hsuffix_address" in assert(ES:suf=Po+(k+m)*4) by ring;rewrite ES
   end;
   let HV:=fresh "Hstore_length" in
   assert(HV:Zlength V=m) by (apply Zlength_vse_u32;lia);
   eapply derivable1_trans;
   [ | exact(xt_mix_merge Po n L k m V HL HV ltac:(lia) ltac:(lia))];cancel;
   try match goal with |- ?A ** ?B |-- ?B ** ?A =>
    rewrite(logic_equiv_sepcon_comm A B) at 1;apply derivable1_refl
   end
  end
 end.

Ltac xt_rvv_phase_step W H Si So Pi Po vf I old :=
 match goal with
 | |- context[xt_mput (xt_rpart I old W H Si So ?r ?vl ?c) ?D
       (rv_vse_u32_list ?vl (rv_vget_list ?N ?k
         (rv_ustrided_tuple ?nf ?N ?vl ?off Si I ?T)))] =>
   let E:=fresh "Hcolumn_phase" in
   assert(E:xt_mput (xt_rpart I old W H Si So r vl c) D
       (rv_vse_u32_list vl (rv_vget_list N k (rv_ustrided_tuple nf N vl off Si I T)))
       =xt_rpart I old W H Si So r vl (c+1)) by
    (apply(xt_rvv_store_component N W H Si So Pi Po vf I old nf vl r c T k off D);
     first[assumption|lia|ring]);
   rewrite E
 | |- context[xt_mput (xt_rpart I old W H Si So ?r ?vl ?c) ?D
       (rv_vse_u32_list ?vl (rv_ustrided_tuple 1 ?N ?vl ?off Si I ?T))] =>
   let E:=fresh "Hcolumn_phase" in
   assert(E:xt_mput (xt_rpart I old W H Si So r vl c) D
       (rv_vse_u32_list vl (rv_ustrided_tuple 1 N vl off Si I T))
       =xt_rpart I old W H Si So r vl (c+1)) by
    (apply(xt_rvv_store_raw N W H Si So Pi Po vf I old vl r c T off D);
     first[assumption|lia|ring]);
   rewrite E
 end.
