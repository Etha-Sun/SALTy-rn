From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
From C28 Require Import Model Numeric.
Import ListNotations.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma Znth_vgen_tail : forall A n (g:Z->A) T j d,
 0<=j<n -> Znth j (vgen n g ++ T) d = g j.
Proof. intros;rewrite app_Znth1;[rewrite Znth_vgen by lia;reflexivity|rewrite Zlength_vgen by lia;lia]. Qed.
Definition cm_load k c (X:list fp32) T := rv_vle_f32_list c (sublist k (Zlength X) X) ++ T.
Lemma cm_load_lane : forall k c X T j,
 0<=k -> 0<=j<c -> k+c<=Zlength X ->
 Znth j (cm_load k c X T) 0=bits32(Znth(k+j)X(of32 0)).
Proof.
 intros;unfold cm_load,rv_vle_f32_list;rewrite Znth_vgen_tail by lia.
 rewrite Znth_sublist by lia. replace(j+k)with(k+j)by lia;reflexivity.
Qed.
Lemma rvv_real_block : forall k c n X Y Ta Ti Tb Tu Tp Tq Tr,
 0<=k -> 0<=c -> 0<=n -> k+c<=n -> 2*n<=Zlength X -> 2*n<=Zlength Y ->
 rv_vse_f32_list c
 (rv_vfsub_vv_list c
  (rv_vfmul_vv_list c (cm_load k c X Ta) (cm_load k c Y Tb) ++ Tp)
  (rv_vfmul_vv_list c (cm_load(n+k)c X Ti) (cm_load(n+k)c Y Tu) ++ Tq) ++ Tr)
 =cm_piece 0 k c n X Y.
Proof.
 intros. unfold rv_vse_f32_list,rv_vfsub_vv_list,rv_vfmul_vv_list,vmap2,cm_piece.
 apply (proj2(list_eq_ext _ _ (of32 0))). split.
 - rewrite !Zlength_vgen by lia;reflexivity.
 - intros j Hj. rewrite Zlength_vgen in Hj by lia.
   rewrite !Znth_vgen by lia. repeat rewrite Znth_vgen_tail by lia.
   repeat rewrite cm_load_lane by lia.
   unfold cm_lane. destruct(Z.eq_dec 0 0);[|congruence].
   replace(n+k+j)with(n+(k+j))by lia;reflexivity.
Qed.
Lemma rvv_imag_block : forall k c n X Y Ta Ti Tb Tu Tp Tq Tr,
 0<=k -> 0<=c -> 0<=n -> k+c<=n -> 2*n<=Zlength X -> 2*n<=Zlength Y ->
 rv_vse_f32_list c
 (rv_vfadd_vv_list c
  (rv_vfmul_vv_list c (cm_load k c X Ta) (cm_load(n+k)c Y Tu) ++ Tp)
  (rv_vfmul_vv_list c (cm_load(n+k)c X Ti) (cm_load k c Y Tb) ++ Tq) ++ Tr)
 =cm_piece 1 k c n X Y.
Proof.
 intros. unfold rv_vse_f32_list,rv_vfadd_vv_list,rv_vfmul_vv_list,vmap2,cm_piece.
 apply (proj2(list_eq_ext _ _ (of32 0))). split.
 - rewrite !Zlength_vgen by lia;reflexivity.
 - intros j Hj. rewrite Zlength_vgen in Hj by lia.
   rewrite !Znth_vgen by lia. repeat rewrite Znth_vgen_tail by lia.
   repeat rewrite cm_load_lane by lia.
   unfold cm_lane. destruct(Z.eq_dec 1 0);[congruence|].
   replace(n+k+j)with(n+(k+j))by lia;reflexivity.
Qed.
Lemma join_cm_block : forall p m k c n X Y,
 0<=k -> 0<=c ->
 FloatArray.full p k (cm_piece m 0 k n X Y) **
 FloatArray.full(p+k*4) c (cm_piece m k c n X Y) |--
 FloatArray.full p (k+c) (cm_piece m 0 (k+c) n X Y).
Proof.
 intros. pose proof(FloatArray.full_merge_to_full p k (k+c)
 (cm_piece m 0 k n X Y)(cm_piece m k c n X Y) ltac:(lia))as Hm.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in Hm.
 replace(k+c-k)with c in Hm by lia.
 replace k with (0+k) in Hm at 2 by lia.
 rewrite cm_piece_append in Hm by lia. exact Hm.
Qed.
Print Assumptions rvv_real_block.
Print Assumptions rvv_imag_block.
Print Assumptions join_cm_block.
