(* Construct a mathematical witness of the unified library relation, including
   arbitrary undefined lanes. This is not a new intrinsic contract. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
Local Open Scope Z_scope.
Lemma partial_load_witness : forall idx m (L:list fp32),0<=idx ->
 n_vld1q_f32_part_rel idx m L (n_vld1q_f32(win_get idx 4 L)).
Proof.
 intros idx m L Hi. unfold n_vld1q_f32_part_rel,relb_ld1q_part.
 apply andb_true_iff. split.
 - apply Z.eqb_eq. unfold n_vld1q_f32. rewrite Zlength_ngen by lia. reflexivity.
 - rewrite forall_lanes_iff. intros j Hj.
   unfold lane,n_vld1q_f32,win_get. rewrite Znth_ngen by lia.
   rewrite Znth_sublist by lia. replace(j+idx) with(idx+j) by lia.
   pose proof(bits32_range(Znth(idx+j)L(of32 0))) as HB. unfold M32 in HB.
   apply andb_true_iff. split.
   + apply andb_true_iff. split;[apply Z.leb_le|apply Z.ltb_lt];lia.
   + destruct(Z.ltb (idx+j) m);[apply Z.eqb_eq;reflexivity|reflexivity].
Qed.
Set Printing All.
Print Assumptions partial_load_witness.
