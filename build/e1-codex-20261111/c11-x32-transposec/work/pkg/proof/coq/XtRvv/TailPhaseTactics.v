From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From XtRvv Require Import NeonModel Geometry Memory Arith WordValues GridPhase TailValues RowTactics Phases.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Ltac xt_tail_data W H Si So Pi IN OLD w :=
  assert(0<=xt_ok 1 w So) by (unfold xt_ok;destruct(Z.ltb_spec 1 w);lia);vc_quot;
  let c:=constr:(2*((W+1)/2-(w+1)/2)) in
  let r:=constr:(H-1) in
  let Hcol:=fresh "Hcolumn" in
  assert(Hcol:w=W-c) by (apply xt_remaining_columns;assumption);
  let G:=fresh "Htail_load" in
  pose proof(xt_input_geometry W H Si w 1 Pi
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as G;
  cbn zeta in G;
  let L:=fresh "Htail_load_lo" in let U:=fresh "Htail_load_hi" in let Hp:=fresh "Htail_load_ptr" in
  destruct G as [L [U Hp]];
  refine (derivable1_trans _ _ _ (xt_normalized_frame Pi (xt_nin W H Si) IN _) _);Intros;
  let Hnorm:=fresh "Hnormalized" in
  match goal with Hn:forall k,w32(Znth k IN 0)=Znth k IN 0 |- _ => pose proof Hn as Hnorm end;
  unfold xt_lane0;
  replace (r+0) with r by ring;
  match goal with
  | |- context [xt_mput (xt_mput (xt_mpart IN OLD W H Si So c r) ?D1 ?V1) ?D0 ?V0] =>
    let E1:=fresh "Htail_value1" in let E0:=fresh "Htail_value0" in
    assert(E1:V1=[lane 0(n_tuple_get_uint32x2x2_t(xt_loaded_tail IN Si c r) 1)]) by reflexivity;
    assert(E0:V0=[lane 0(n_tuple_get_uint32x2x2_t(xt_loaded_tail IN Si c r) 0)]) by reflexivity;
    let GP:=fresh "Htail_phase" in
    pose proof(xt_loaded_tail_phase IN OLD W H Si So c r D0 D1
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(apply xt_strideok_cases;assumption)
      ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(lia) ltac:(lia) Hnorm ltac:(ring) ltac:(rewrite <- Hcol;reflexivity)) as GP;
    let HE:=fresh "Hactual_tail_phase" in
    assert(HE:xt_mput (xt_mput (xt_mpart IN OLD W H Si So c r) D1 V1) D0 V0
      =xt_mpart IN OLD W H Si So c (r+1)) by exact GP;
    rewrite HE in *
  end;
  repeat match goal with Hn:forall k,w32(Znth k IN 0)=Znth k IN 0 |- _ => clear Hn end;
  replace (H-1+1) with H in * by ring;
  rewrite xt_mpart_advance in * by lia.
