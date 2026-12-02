From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From XtRvv Require Import NeonModel WordValues GridPhase TileValues.
Import ListNotations.
Local Open Scope Z_scope.

Definition xt_loaded_tail I is_ c r :=
  n_vzip_u32 (n_vld1_u32(win_get (c+r*(is_/4)) 2 I)) (n_vmov_n_u32 0).
Lemma xt_tail_component : forall I is_ c r a,
  0<=c+r*(is_/4) -> c+r*(is_/4)+2<=Zlength I ->
  (forall k,w32(Znth k I 0)=Znth k I 0) -> a=0 \/ a=1 ->
  [lane 0 (n_tuple_get_uint32x2x2_t (xt_loaded_tail I is_ c r) a)]
  =ngen 1(fun m=>xt_grid_value I is_ (c+a) (r+m)).
Proof.
  intros I is_ c r a Hlo Hhi Hnorm Ha.
  unfold xt_loaded_tail.
  rewrite (xt_load2_words I (c+r*(is_/4)) Hlo Hhi Hnorm).
  destruct Ha as [E|E];subst a.
  - change ([Znth(c+r*(is_/4)) I 0]=[Znth((r+0)*(is_/4)+(c+0)) I 0]).
    f_equal. f_equal. ring.
  - change ([Znth(c+r*(is_/4)+1) I 0]=[Znth((r+0)*(is_/4)+(c+1)) I 0]).
    f_equal. f_equal. ring.
Qed.
Lemma xt_loaded_tail_phase : forall I old w h is_ os c r D0 D1,
  1<=w -> 1<=h -> 0<=os -> (w=1 \/ 4*h<=os) -> Zlength old=xt_nout w h os ->
  0<=c -> c<w -> 0<=r -> r+1<=h ->
  0<=c+r*(is_/4) -> c+r*(is_/4)+2<=Zlength I ->
  (forall k,w32(Znth k I 0)=Znth k I 0) ->
  D0=c*(os/4)+r -> D1=D0+xt_ok 1 (w-c) os/4 ->
  xt_mput (xt_mput (xt_mpart I old w h is_ os c r)
    D1 [lane 0(n_tuple_get_uint32x2x2_t(xt_loaded_tail I is_ c r) 1)])
    D0 [lane 0(n_tuple_get_uint32x2x2_t(xt_loaded_tail I is_ c r) 0)]
  =xt_mpart I old w h is_ os c (r+1).
Proof.
  intros I old w h is_ os c r D0 D1 Hw Hh Hs Hos Hl Hc Hcw Hr Hcap H0 H0b Hnorm HD0 HD1.
  rewrite (xt_tail_component I is_ c r 1 H0 H0b Hnorm ltac:(lia)).
  rewrite (xt_tail_component I is_ c r 0 H0 H0b Hnorm ltac:(lia)).
  apply xt_grid_phase2;first [assumption | lia].
Qed.
Print Assumptions xt_loaded_tail_phase.

Lemma xt_lane0_unfold : forall V,xt_lane0 V=[lane 0 V].
Proof. reflexivity. Qed.
Print Assumptions xt_lane0_unfold.
