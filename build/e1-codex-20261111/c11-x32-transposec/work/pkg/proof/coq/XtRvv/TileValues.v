From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From XtRvv Require Import NeonModel Memory WordValues GridPhase.
Import ListNotations.
Local Open Scope Z_scope.

Definition xt_loaded_tile I is_ c r :=
  n_vzip_u32 (n_vld1_u32(win_get (c+r*(is_/4)) 2 I))
            (n_vld1_u32(win_get (c+(r+1)*(is_/4)) 2 I)).
Lemma xt_grid_vec2 : forall I is_ c r a,
  [Znth(c+r*(is_/4)+a) I 0;Znth(c+(r+1)*(is_/4)+a) I 0]
  =ngen 2(fun m=>xt_grid_value I is_ (c+a) (r+m)).
Proof.
  intros. unfold ngen,xt_grid_value.
  change ([Znth(c+r*(is_/4)+a) I 0;Znth(c+(r+1)*(is_/4)+a) I 0]
    =[Znth((r+0)*(is_/4)+(c+a)) I 0;Znth((r+1)*(is_/4)+(c+a)) I 0]).
  replace (c+r*(is_/4)+a) with ((r+0)*(is_/4)+(c+a)) by ring.
  replace (c+(r+1)*(is_/4)+a) with ((r+1)*(is_/4)+(c+a)) by ring.
  reflexivity.
Qed.
Lemma xt_tile_component : forall I is_ c r a,
  0<=c+r*(is_/4) -> c+r*(is_/4)+2<=Zlength I ->
  0<=c+(r+1)*(is_/4) -> c+(r+1)*(is_/4)+2<=Zlength I ->
  (forall k,w32(Znth k I 0)=Znth k I 0) -> a=0 \/ a=1 ->
  n_vst1_u32(n_tuple_get_uint32x2x2_t (xt_loaded_tile I is_ c r) a)
  =ngen 2(fun m=>xt_grid_value I is_ (c+a) (r+m)).
Proof.
  intros I is_ c r a H0 H0b H1 H1b Hnorm Ha. unfold xt_loaded_tile.
  rewrite (xt_load2_words I (c+r*(is_/4)) H0 H0b Hnorm).
  rewrite (xt_load2_words I (c+(r+1)*(is_/4)) H1 H1b Hnorm).
  destruct Ha as [E|E];subst a.
  - rewrite xt_zip_store0. pose proof(xt_grid_vec2 I is_ c r 0) as G.
    rewrite !Z.add_0_r in *. exact G.
  - rewrite xt_zip_store1. apply xt_grid_vec2.
Qed.
Lemma xt_loaded_tile_phase : forall I old w h is_ os c r D0 D1,
  1<=w -> 1<=h -> 0<=os -> (w=1 \/ 4*h<=os) -> Zlength old=xt_nout w h os ->
  0<=c -> c<w -> 0<=r -> r+2<=h ->
  0<=c+r*(is_/4) -> c+r*(is_/4)+2<=Zlength I ->
  0<=c+(r+1)*(is_/4) -> c+(r+1)*(is_/4)+2<=Zlength I ->
  (forall k,w32(Znth k I 0)=Znth k I 0) ->
  D0=c*(os/4)+r -> D1=D0+xt_ok 1 (w-c) os/4 ->
  xt_mput (xt_mput (xt_mpart I old w h is_ os c r)
    D1 (n_vst1_u32(n_tuple_get_uint32x2x2_t(xt_loaded_tile I is_ c r) 1)))
    D0 (n_vst1_u32(n_tuple_get_uint32x2x2_t(xt_loaded_tile I is_ c r) 0))
  =xt_mpart I old w h is_ os c (r+2).
Proof.
  intros I old w h is_ os c r D0 D1 Hw Hh Hs Hos Hl Hc Hcw Hr Hcap H0 H0b H1 H1b Hnorm HD0 HD1.
  rewrite (xt_tile_component I is_ c r 1 H0 H0b H1 H1b Hnorm ltac:(lia)).
  rewrite (xt_tile_component I is_ c r 0 H0 H0b H1 H1b Hnorm ltac:(lia)).
  apply xt_grid_phase2;first [assumption | lia].
Qed.
Print Assumptions xt_loaded_tile_phase.
