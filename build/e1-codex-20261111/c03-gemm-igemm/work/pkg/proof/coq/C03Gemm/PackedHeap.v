(* NR8 groups retain their initialized prefix and readable padding separately.
   The ghost W supplies active values; undefined padding is never observed. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From C03Gemm Require Import RowsHeap GemmModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Definition group_count (n k:Z) := panel_count n*(k+1).
Definition group_active (n k g:Z) := Z.min 8 (n-8*(g/(k+1))).
Definition packed_wf (n k:Z) (W:list fp32) (M:list Z) : Prop :=
  Zlength W=8*group_count n k /\ Zlength M=group_count n k /\
  forall g, 0<=g<group_count n k -> group_active n k g<=Znth g M 0<=8.
Definition packed_cell (w:Z) (W:list fp32) (M:list Z) (g:Z) : Assertion :=
  FloatArray.full (w+32*g) (Znth g M 0) (sublist (8*g) (8*g+Znth g M 0) W) **
  FloatArray.undef_full (w+32*g+4*Znth g M 0) (8-Znth g M 0).
Definition packed_heap (w n k:Z) (W:list fp32) (M:list Z) : Assertion :=
  iter_sepcon (map (packed_cell w W M) (row_indices (group_count n k))).
Definition packed_except (w n k:Z) (W:list fp32) (M:list Z) (g:Z) : Assertion :=
  iter_sepcon (map (packed_cell w W M)
    (CharPtrArray2.remove_Znth g (row_indices (group_count n k)))).
Theorem packed_open : forall w n k W M g, 0<=g<group_count n k ->
  packed_heap w n k W M |-- packed_cell w W M g ** packed_except w n k W M g.
Proof.
  intros w n k W M g H. unfold packed_heap,packed_except.
  pose proof (CharPtrArray2.iter_sepcon_split_remove_Znth (packed_cell w W M)
    g (row_indices (group_count n k)) 0 ltac:(rewrite row_indices_length;lia)) as Hs.
  rewrite row_indices_nth in Hs by assumption. exact Hs.
Qed.
Theorem packed_close : forall w n k W M g, 0<=g<group_count n k ->
  packed_cell w W M g ** packed_except w n k W M g |-- packed_heap w n k W M.
Proof.
  intros w n k W M g H. unfold packed_heap,packed_except.
  pose proof (CharPtrArray2.iter_sepcon_merge_remove_Znth (packed_cell w W M)
    g (row_indices (group_count n k)) (Znth g (row_indices (group_count n k)) 0)
    ltac:(rewrite row_indices_length;lia)) as Hs.
  rewrite replace_Znth_Znth in Hs by (rewrite row_indices_length;lia).
  rewrite row_indices_nth in Hs by assumption. exact Hs.
Qed.
(* Unlike ld1q_part_lane, this only needs this lane to be initialized. *)
Theorem partial_active_lane : forall idx m L R j,
  0<=j<4 -> 0<=idx+j<m -> n_vld1q_f32_part_rel idx m L R ->
  lane j R=bits32 (Znth (idx+j) L (of32 0)).
Proof.
  intros idx m L R j Hj Hm H. unfold n_vld1q_f32_part_rel,relb_ld1q_part in H.
  apply andb_true_iff in H. destruct H as [_ H].
  rewrite forall_lanes_iff in H. specialize (H j Hj).
  assert (E : (idx+j <? m)=true) by (apply Z.ltb_lt;lia).
  rewrite E in H. apply andb_true_iff in H.
  destruct H as [_ H]. now apply Z.eqb_eq in H.
Qed.
Set Printing All.
Print Assumptions packed_open.
Print Assumptions packed_close.
Print Assumptions partial_active_lane.
