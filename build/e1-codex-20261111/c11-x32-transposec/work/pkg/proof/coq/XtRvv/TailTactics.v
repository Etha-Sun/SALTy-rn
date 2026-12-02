From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From XtRvv Require Import NeonModel Geometry Memory Arith Bits StoreTactics WordValues ByteBridge.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Ltac xt_output_align W H S P :=
  let Hpos:=fresh "Houtput_nonempty" in
  assert(Hpos:0<xt_nout W H S) by
    (unfold xt_nout;assert(0<=S/4) by (apply Z.div_pos;lia);nia);
  match goal with |- context [UIntArray.mixed_full P ?n ?L] =>
    prop_apply (xt_mixed_uint_alignment P n L Hpos)
  end.
Ltac xt_tail_height h :=
  let Hstep:=fresh "Htail_height" in
  assert(Hstep:h=1) by
    (match goal with Hb:Z.land h 1<>0 |- _ =>
      rewrite (xt_land1 h ltac:(lia)) in Hb;
      pose proof (Z.mod_pos_bound h 2 ltac:(lia));
      pose proof (Z.div_mod h 2 ltac:(lia));lia end).

Ltac xt_tail_address W H S w h P q lane :=
  assert(0<=xt_ok 1 w S) by (unfold xt_ok;destruct(Z.ltb_spec 1 w);lia);
  vc_quot;
  let c:=constr:(2*((W+1)/2-(w+1)/2)) in
  let d:=lazymatch lane with 0=>constr:(0) | 1=>constr:(xt_ok 1 w S) end in
  let k:=lazymatch lane with 0=>constr:(c*(S/4)+(H-h)) | 1=>constr:(c*(S/4)+(H-h)+d/4) end in
  let G:=fresh "Htail_geometry" in
  pose proof(xt_neon_store_geometry W H S w h P lane 1
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as G;
  cbn zeta in G;cbn[Z.eqb] in G;
  let L:=fresh "Htail_lo" in let U:=fresh "Htail_hi" in let Hp:=fresh "Htail_ptr" in
  destruct G as [L [U Hp]];rewrite ?Zdiv_0_l,?Z.add_0_r in L,U;
  let E:=fresh "Htail_address" in
  assert(E:q=P+k*4) by
    (match goal with Hq:q=unsigned_last_nbits ?e 64 |- _ =>
       replace e with (P+c*S+4*(H-h)+d) in Hq by ring;
       rewrite Hp in Hq;rewrite ?Zdiv_0_l,?Z.add_0_r in Hq;rewrite Hq;ring end);
  let Ha:=fresh "Htail_aligned" in
  assert(Ha:q mod 4=0) by
    (rewrite E;rewrite Z.mod_add by lia;assumption).

Ltac xt_tail_word q :=
  match goal with |- context [UCharArray.full q 4 (n_vst1_lane_u32 ?V 0)] =>
    match goal with |- context [UIntArray.full ?a 2 V] =>
      prop_apply (xt_uint_word_range a 2 V 0 ltac:(lia));Intros;
      unfold n_vst1_lane_u32;
      sep_apply(xt_bytes_to_uint q (lane 0 V) ltac:(unfold lane;assumption) ltac:(assumption))
    end
  end.
