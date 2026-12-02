From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From XtRvv Require Import NeonModel Geometry Memory Arith WordValues GridPhase TileValues.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma xt_height_word_bound : forall w h os p,
  1<=w -> 1<=h -> 0<=os -> 0<=p ->
  p+4*xt_nout w h os<=18446744073709551615 -> h<=18446744073709551615.
Proof.
  intros w h os p Hw Hh Hs Hp Halloc.
  assert(HD:0<=os/4) by (apply Z.div_pos;lia).
  assert(Hprod:0<=(w-1)*(os/4)) by (apply Z.mul_nonneg_nonneg;lia).
  unfold xt_nout in Halloc. lia.
Qed.

Lemma xt_normalized_input_frame : forall p n IN,
  UIntArray.full p n IN |--
  “ forall j,w32(Znth j IN 0)=Znth j IN 0 ” && UIntArray.full p n IN.
Proof.
  intros. apply _derivable1_andp_intros.
  - apply xt_uint_words_normalized.
  - apply derivable1_refl.
Qed.
Lemma xt_remaining_columns : forall W w c,
  0<w -> w*(W-w-c)=0 -> w=W-c.
Proof. intros. apply Z.mul_eq_0 in H0. destruct H0;lia. Qed.

Lemma xt_normalized_frame : forall p n IN Q,
  UIntArray.full p n IN ** Q |--
  “ forall j,w32(Znth j IN 0)=Znth j IN 0 ” && (UIntArray.full p n IN ** Q).
Proof.
  intros. rewrite <- logic_equiv_coq_prop_andp_sepcon.
  apply derivable1_sepcon_mono; [apply xt_normalized_input_frame|apply derivable1_refl].
Qed.

Ltac xt_row_data W H Si So Pi Po IN OLD w h :=
  assert(0<=xt_ok 1 w So) by (unfold xt_ok;destruct(Z.ltb_spec 1 w);lia);vc_quot;
  let c:=constr:(2*((W+1)/2-(w+1)/2)) in
  let r:=constr:(H-h) in
  let Hcol:=fresh "Hcolumn" in
  assert(Hcol:w=W-c) by (apply xt_remaining_columns;assumption);
  let G0:=fresh "Ginput0" in let G1:=fresh "Ginput1" in
  pose proof(xt_input_geometry W H Si w h Pi
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as G0;
  pose proof(xt_input_geometry W H Si w (h-1) Pi
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as G1;
  cbn zeta in G0,G1;
  replace (H-(h-1)) with (r+1) in G1 by ring;
  let L0:=fresh "Hload0_lo" in let U0:=fresh "Hload0_hi" in let P0:=fresh "Hload0_ptr" in
  let L1:=fresh "Hload1_lo" in let U1:=fresh "Hload1_hi" in let P1:=fresh "Hload1_ptr" in
  destruct G0 as [L0 [U0 P0]];destruct G1 as [L1 [U1 P1]];
  refine (derivable1_trans _ _ _ (xt_normalized_frame Pi (xt_nin W H Si) IN _) _);Intros;
  let Hnorm:=fresh "Hnormalized" in
  match goal with Hn:forall k,w32(Znth k IN 0)=Znth k IN 0 |- _ => pose proof Hn as Hnorm end;
  replace (r+0) with r by ring;
  match goal with
  | |- context [xt_mput (xt_mput (xt_mpart IN OLD W H Si So c r) ?D1 ?V1) ?D0 ?V0] =>
    let GP:=fresh "Htile_phase" in
    pose proof(xt_loaded_tile_phase IN OLD W H Si So c r D0 D1
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(apply xt_strideok_cases;assumption)
      ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hnorm
      ltac:(ring) ltac:(rewrite <- Hcol;reflexivity)) as GP;
    unfold xt_loaded_tile in GP;rewrite GP
  end;
  repeat match goal with Hn:forall k,w32(Znth k IN 0)=Znth k IN 0 |- _ => clear Hn end;
  let HH:=fresh "Hheight_bound" in
  pose proof(xt_height_word_bound W H So Po ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as HH;
  let Eh:=fresh "Hheight_step" in
  assert(Eh:unsigned_last_nbits (h-2) 64=h-2) by
    (unfold unsigned_last_nbits;change (2^64) with 18446744073709551616;apply Z.mod_small;lia);
  try rewrite Eh;
  replace (H-(h-2)) with (r+2) by ring.

Ltac xt_root_left := lazymatch goal with |- ?P |-- orp ?Q ?R =>
 refine (derivable1_trans _ _ _ _ (derivable1_orp_intros1 Q R)) end.
Ltac xt_root_right := lazymatch goal with |- ?P |-- orp ?Q ?R =>
 refine (derivable1_trans _ _ _ _ (derivable1_orp_intros2 Q R)) end.

Lemma xt_sub2_mod : forall h,(h-2) mod 2=h mod 2.
Proof. intros. replace(h-2) with (h+(-1)*2) by ring. rewrite Z.mod_add by lia. reflexivity. Qed.
