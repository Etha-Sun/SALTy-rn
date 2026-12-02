From Coq Require Import ZArith Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From XtRvv Require Import NeonModel Geometry Memory Arith.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma xt_vst1_length : forall V, Zlength(n_vst1_u32 V)=2.
Proof. intros. unfold n_vst1_u32. apply Zlength_ngen. lia. Qed.


Ltac xt_store_bounds W H S w h P lane m :=
  assert (0<=xt_ok 1 w S) by (unfold xt_ok;destruct (Z.ltb_spec 1 w);lia);
  vc_quot;
  let G:=fresh "Hstore_geometry" in
  pose proof (xt_neon_store_geometry W H S w h P lane m
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as G;
  cbn zeta in G;cbn [Z.eqb] in G;
  let Hlo:=fresh "Hstore_lo" in let Hhi:=fresh "Hstore_hi" in let Hp:=fresh "Hstore_ptr" in
  destruct G as [Hlo [Hhi Hp]];rewrite ?Zdiv_0_l,?Z.add_0_r in Hlo,Hhi.

Ltac xt_extract_store W H S w h P q lane m :=
  assert (0<=xt_ok 1 w S) by (unfold xt_ok;destruct (Z.ltb_spec 1 w);lia);
  vc_quot;
  let c := constr:(2*((W+1)/2-(w+1)/2)) in
  let delta := lazymatch lane with
    | 0 => constr:(0)
    | 1 => constr:(xt_ok 1 w S)
    end in
  let k := lazymatch lane with
    | 0 => constr:(c*(S/4)+(H-h))
    | 1 => constr:(c*(S/4)+(H-h)+delta/4)
    end in
  let G := fresh "Hgeometry" in
  pose proof (xt_neon_store_geometry W H S w h P lane m
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change UINT64_MAX with 18446744073709551615 in *;lia)
    ltac:(lia)) as G;
  cbn zeta in G; cbn [Z.eqb] in G;
  let Hlo := fresh "Hlo" in let Hhi := fresh "Hhi" in let Hptr := fresh "Hptr" in
  destruct G as [Hlo [Hhi Hptr]];rewrite ?Zdiv_0_l,?Z.add_0_r in Hlo,Hhi;
  let Eq := fresh "Hq" in
  assert(Eq:q=P+k*4) by
    (match goal with
    | Hq:q=unsigned_last_nbits ?e 64 |- _ =>
      replace e with (P+c*S+4*(H-h)+delta) in Hq by ring;
      rewrite Hptr in Hq;rewrite ?Zdiv_0_l,?Z.add_0_r in Hq;rewrite Hq;ring
    end);
  rewrite Eq;
  rewrite ?sizeof_uint;
  replace (P+k*4+m*4) with (P+(k+m)*4) by ring;
  lazymatch goal with |- ?A |-- _ =>
  lazymatch A with context[UIntArray.mixed_full P ?n ?L] =>
    sep_apply (xt_mix_extract P n L k m
      ltac:(repeat first [rewrite xt_mpart_length | rewrite xt_mput_length];lia)
      ltac:(lia) ltac:(lia)); entailer!
  end end.

Ltac xt_merge_store W H S w h P q lane m :=
  assert (0<=xt_ok 1 w S) by (unfold xt_ok;destruct (Z.ltb_spec 1 w);lia);
  vc_quot;
  let c := constr:(2*((W+1)/2-(w+1)/2)) in
  let delta := lazymatch lane with
    | 0 => constr:(0)
    | 1 => constr:(xt_ok 1 w S)
    end in
  let k := lazymatch lane with
    | 0 => constr:(c*(S/4)+(H-h))
    | 1 => constr:(c*(S/4)+(H-h)+delta/4)
    end in
  let G := fresh "Hgeometry" in
  pose proof (xt_neon_store_geometry W H S w h P lane m
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change UINT64_MAX with 18446744073709551615 in *;lia)
    ltac:(lia)) as G;
  cbn zeta in G; cbn [Z.eqb] in G;
  let Hlo := fresh "Hlo" in let Hhi := fresh "Hhi" in let Hptr := fresh "Hptr" in
  destruct G as [Hlo [Hhi Hptr]];rewrite ?Zdiv_0_l,?Z.add_0_r in Hlo,Hhi;
  let Eq := fresh "Hq" in
  assert(Eq:q=P+k*4) by
    (match goal with
    | Hq:q=unsigned_last_nbits ?e 64 |- _ =>
      replace e with (P+c*S+4*(H-h)+delta) in Hq by ring;
      rewrite Hptr in Hq;rewrite ?Zdiv_0_l,?Z.add_0_r in Hq;rewrite Hq;ring
    end);
  rewrite Eq;
  rewrite ?sizeof_uint;
  replace (P+k*4+m*4) with (P+(k+m)*4) by ring;

  repeat progress rewrite logic_equiv_sepcon_assoc;
  rewrite ?UIntArray.undef_full_empty,?UCharArray.undef_full_empty;
  rewrite ?logic_equiv_sepcon_emp;
  match goal with
  | |- context [UIntArray.full ?q m ?V ** UIntArray.mixed_full P ?j ?prefix] =>
    rewrite (logic_equiv_sepcon_comm (UIntArray.full q m V) (UIntArray.mixed_full P j prefix)) at 1
  end;
  match goal with
  | |- _ |-- UIntArray.mixed_full P ?n (xt_mput ?L ?j ?V) =>
    apply (xt_mix_merge P n L k m V);
      [repeat first [rewrite xt_mpart_length | rewrite xt_mput_length];lia | first [apply xt_vst1_length | reflexivity] | lia | lia]
  end.

Ltac xt_merge_window :=
  rewrite ?sizeof_uint,?sizeof_uchar;
  match goal with |- context [UCharArray.undef_full ?q (4-4)] =>
    rewrite (UCharArray.undef_full_empty q) at 1
  end;
  match goal with |- _ |-- UIntArray.mixed_full ?P ?n (xt_mput ?L ?k ?V) =>
    replace (P+k*4+1*4) with (P+(k+1)*4) by ring;
    let LM:=fresh "Hword_merge" in
    pose proof(xt_mix_merge P n L k 1 V
      ltac:(repeat first [rewrite xt_mpart_length | rewrite xt_mput_length];lia)
      ltac:(reflexivity) ltac:(lia) ltac:(lia)) as LM;
    sep_apply LM;entailer!
  end.
