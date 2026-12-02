Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From VekLib Require Import Vspec RvvLanes.
From VekRvv Require Import rvv_uchar_strategy_goal rvv_uchar_strategy_proof mod1_strategy_goal mod1_strategy_proof.
From VekRvv512 Require Import kernel_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Module Checked_kernel : kernel_goal.VC_Correct.
Include CheckedRvvUChar.
Include CheckedMod1.
Ltac kvsl := match goal with H : vsetvl_rel _ _ _ |- _ => unfold vsetvl_rel in H; destruct H as [H|[H|H]]; lia end.
Ltac ksub := match goal with |- _ |-- UCharArray.full _ ?n (sublist (Zlength ?A - ?n) (Zlength ?A) ?A) => match goal with H : Zlength A = ?bp, H2 : ?k = ?bp - n |- _ => rewrite H; replace (bp - n) with k by lia; entailer! end end.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_1 : xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_1.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_1; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_2 : xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_2.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_2; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_3 : xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_3.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_3; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_4 : xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_4.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_4; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_5 : xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_5.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_5; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_6 : xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_6.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_6; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_7 : xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_7.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_7; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_8 : xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_8.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_8; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_9 : xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_9.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_9; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_10 : xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_10.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_10; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_11 : xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_11.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_11; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_12 : xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_12.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_12; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_13 : xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_13.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_13; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_14 : xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_14.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_14; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_15 : xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_15.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_safety_wit_15; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_entail_wit_1 : xnn_u8_rminmax_ukernel__rvv_u8v_entail_wit_1.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_entail_wit_1; left; intros.
  zl_of A. Intros.
  sep_apply (UCharArray.full_split_to_full input_pre retval batch_pre A).
  Exists (sublist 0 retval A ++ T) (sublist 0 retval A ++ T) retval.
  entailer!.
  all: first
    [ (apply rv_mn_base; lia)
    | (apply rv_mx_base; lia)
    | (rewrite Zlength_app, Zlength_sublist by lia; lia)
    | (apply (rv_room_init 512 batch_pre retval); assumption)
    | (apply (rv_vsetvl_le 512 batch_pre retval); [lia|assumption])
    | lia ].
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_entail_wit_2 : xnn_u8_rminmax_ukernel__rvv_u8v_entail_wit_2.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_entail_wit_2; right; intros.
  subst k_2.
  assert (Hle : retval_2 <= 512) by (apply (rv_vsetvl_le 512 batch retval_2); [lia|assumption]).
  assert (Hv : retval_2 <= vlmax) by (apply (rv_room_le 512 batch vlmax retval_2); [assumption|lia|lia]).
  entailer!.
  all: first
    [ (replace (batch_pre - (batch - retval_2)) with (batch_pre - batch + retval_2) by lia;
       replace (batch - (batch - retval_2)) with retval_2 by lia;
       apply rv_chunk; try lia; assumption)
    | (replace (batch - (batch - retval_2)) with retval_2 by lia;
       rewrite (rv_sub_sub A retval_2 batch (batch_pre - batch) batch_pre) by lia;
       f_equal; lia)
    | (apply (rv_room_step 512 batch vlmax retval_2); [assumption|lia])
    | (rewrite rv_vmin_Zlength; assumption)
    | (rewrite rv_vmax_Zlength; assumption)
    | (replace (batch_pre - (batch - retval_2)) with ((batch_pre - batch) + retval_2) by lia;
       apply (rv_mn_step A V_2 _ (batch_pre - batch) retval_2 vlmax 512); try lia; try assumption;
       intros j Hj;
       rewrite app_Znth1 by (rewrite Zlength_sublist by (try rewrite Zlength_sublist; lia); lia);
       rewrite Znth_sublist0 by lia;
       rewrite Znth_sublist by (try rewrite Zlength_sublist; lia);
       f_equal; lia)
    | (replace (batch_pre - (batch - retval_2)) with ((batch_pre - batch) + retval_2) by lia;
       apply (rv_mx_step A W_2 _ (batch_pre - batch) retval_2 vlmax 512); try lia; try assumption;
       intros j Hj;
       rewrite app_Znth1 by (rewrite Zlength_sublist by (try rewrite Zlength_sublist; lia); lia);
       rewrite Znth_sublist0 by lia;
       rewrite Znth_sublist by (try rewrite Zlength_sublist; lia);
       f_equal; lia) ].
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_return_wit_1 : xnn_u8_rminmax_ukernel__rvv_u8v_return_wit_1.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_return_wit_1; left; intros.
  assert (Hb : batch = 0) by lia. subst batch.
  rewrite Z.sub_0_r in PreH13. subst k.
  rewrite !Znth0_cons in PreH1, PreH3.
  assert (Hr2 : retval_2 = rmin_values Imin batch_pre A).
  { rewrite PreH3. rewrite (rv_rmin_values_all A Imin batch_pre) by assumption.
    rewrite (rv_mn_fold (sublist 0 batch_pre A) V vlmax Imin) by (try lia; assumption).
    rewrite sublist_self by lia. reflexivity. }
  assert (Hr3 : retval_3 = rmax_values Imax batch_pre A).
  { rewrite PreH1. rewrite (rv_rmax_values_all A Imax batch_pre) by assumption.
    rewrite (rv_mx_fold (sublist 0 batch_pre A) W vlmax Imax) by (try lia; assumption).
    rewrite sublist_self by lia. reflexivity. }
  rewrite (rv_sublist_end A batch_pre) by assumption.
  rewrite (sublist_self A batch_pre) by lia.
  replace (output_pre + 0 * sizeof (UCHAR)) with output_pre by lia.
  rewrite Hr2, Hr3.
  rewrite UCharArray.full_empty.
  entailer!.
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_1_pure : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_1_pure.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_1_pure; intros; entailer!. all: try kvsl.
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_1 : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_1.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_1; intros _; unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_1_aux; intros; entailer!.
  all: try apply Z.rem_1_r.
  all: try (rewrite sizeof_uchar; apply Z.rem_1_r).
  all: try kvsl.
  all: try (unfold Model.UndefStructPredvuint8m8_t, Model.UndefStructPredvuint8m1_t; csimpl; entailer!).
  all: try ksub.
  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_2_pure : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_2_pure.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_2_pure; intros; entailer!. all: try kvsl.
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_2 : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_2.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_2; intros _; unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_2_aux; intros; entailer!.
  all: try apply Z.rem_1_r.
  all: try (rewrite sizeof_uchar; apply Z.rem_1_r).
  all: try kvsl.
  all: try (unfold Model.UndefStructPredvuint8m8_t, Model.UndefStructPredvuint8m1_t; csimpl; entailer!).
  all: try ksub.
  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_3_pure : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_3_pure.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_3_pure; intros; entailer!. all: try kvsl.
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_3 : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_3.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_3; intros _; unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_3_aux; intros; entailer!.
  all: try apply Z.rem_1_r.
  all: try (rewrite sizeof_uchar; apply Z.rem_1_r).
  all: try kvsl.
  all: try (unfold Model.UndefStructPredvuint8m8_t, Model.UndefStructPredvuint8m1_t; csimpl; entailer!).
  all: try ksub.
  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_4_pure : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_4_pure.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_4_pure; intros; entailer!. all: try kvsl.
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_4 : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_4.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_4; intros _; unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_4_aux; intros; entailer!.
  all: try apply Z.rem_1_r.
  all: try (rewrite sizeof_uchar; apply Z.rem_1_r).
  all: try kvsl.
  all: try (unfold Model.UndefStructPredvuint8m8_t, Model.UndefStructPredvuint8m1_t; csimpl; entailer!).
  all: try ksub.
  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_5_pure : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_5_pure.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_5_pure; intros; entailer!. all: try kvsl.
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_5 : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_5.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_5; intros _; unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_5_aux; intros; entailer!.
  all: try apply Z.rem_1_r.
  all: try (rewrite sizeof_uchar; apply Z.rem_1_r).
  all: try kvsl.
  all: try (unfold Model.UndefStructPredvuint8m8_t, Model.UndefStructPredvuint8m1_t; csimpl; entailer!).
  all: try ksub.
  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_6_pure : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_6_pure.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_6_pure; right; intros; entailer!. all: try kvsl.
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_6 : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_6.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_6; intros _; unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_6_aux; intros; entailer!.
  all: try apply Z.rem_1_r.
  all: try (rewrite sizeof_uchar; apply Z.rem_1_r).
  all: try kvsl.
  all: try (unfold Model.UndefStructPredvuint8m8_t, Model.UndefStructPredvuint8m1_t; csimpl; entailer!).
  all: try ksub.
  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_7 : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_7.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_7; intros; entailer!. all: try kvsl.
  all: try (replace (output_pre + 0 * sizeof (UCHAR)) with output_pre by (rewrite sizeof_uchar; lia); apply store_uchar_undef_store_uchar).
  all: try apply UCharArray.full_to_undef_full.
  all: try (unfold Model.UndefStructPredvuint8m8_t, Model.UndefStructPredvuint8m1_t; csimpl; entailer!).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_8_pure : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_8_pure.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_8_pure; intros; entailer!. all: try kvsl.
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_8 : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_8.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_8; intros _; unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_8_aux; intros; entailer!.
  all: try apply Z.rem_1_r.
  all: try (rewrite sizeof_uchar; apply Z.rem_1_r).
  all: try kvsl.
  all: try (unfold Model.UndefStructPredvuint8m8_t, Model.UndefStructPredvuint8m1_t; csimpl; entailer!).
  all: try ksub.
  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_9_pure : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_9_pure.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_9_pure; right; intros; entailer!. all: try kvsl.
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_9 : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_9.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_9; intros _; unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_9_aux; intros; entailer!.
  all: try apply Z.rem_1_r.
  all: try (rewrite sizeof_uchar; apply Z.rem_1_r).
  all: try kvsl.
  all: try (unfold Model.UndefStructPredvuint8m8_t, Model.UndefStructPredvuint8m1_t; csimpl; entailer!).
  all: try ksub.
  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_10_pure : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_10_pure.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_10_pure; right; intros; entailer!. all: try kvsl.
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_10 : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_10.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_10; intros _; unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_10_aux; intros; entailer!.
  all: try apply Z.rem_1_r.
  all: try (rewrite sizeof_uchar; apply Z.rem_1_r).
  all: try kvsl.
  all: try (unfold Model.UndefStructPredvuint8m8_t, Model.UndefStructPredvuint8m1_t; csimpl; entailer!).
  all: try ksub.
  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_11 : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_11.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_11; intros; entailer!. all: try kvsl.
  all: try (replace (output_pre + 0 * sizeof (UCHAR)) with output_pre by (rewrite sizeof_uchar; lia); apply store_uchar_undef_store_uchar).
  all: try apply UCharArray.full_to_undef_full.
  all: try (unfold Model.UndefStructPredvuint8m8_t, Model.UndefStructPredvuint8m1_t; csimpl; entailer!).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_12_pure : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_12_pure.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_12_pure; right; intros; entailer!. all: try kvsl.
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_12 : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_12.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_12; intros _; unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_12_aux; intros; entailer!.
  all: try apply Z.rem_1_r.
  all: try (rewrite sizeof_uchar; apply Z.rem_1_r).
  all: try kvsl.
  all: try (unfold Model.UndefStructPredvuint8m8_t, Model.UndefStructPredvuint8m1_t; csimpl; entailer!).
  all: try ksub.
  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_13 : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_13.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_13; intros; entailer!. all: try kvsl.
  all: try (replace (output_pre + 0 * sizeof (UCHAR)) with output_pre by (rewrite sizeof_uchar; lia); apply store_uchar_undef_store_uchar).
  all: try apply UCharArray.full_to_undef_full.
  all: try (unfold Model.UndefStructPredvuint8m8_t, Model.UndefStructPredvuint8m1_t; csimpl; entailer!).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_14_pure : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_14_pure.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_14_pure; intros; entailer!. all: try kvsl.
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_14 : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_14.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_14; intros _; unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_14_aux; intros; entailer!.
  all: try apply Z.rem_1_r.
  all: try (rewrite sizeof_uchar; apply Z.rem_1_r).
  all: try kvsl.
  all: try (unfold Model.UndefStructPredvuint8m8_t, Model.UndefStructPredvuint8m1_t; csimpl; entailer!).
  all: try ksub.
  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_15_pure : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_15_pure.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_15_pure; intros; entailer!. all: try kvsl.
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_15 : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_15.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_15; intros _; unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_15_aux; intros; entailer!.
  all: try apply Z.rem_1_r.
  all: try (rewrite sizeof_uchar; apply Z.rem_1_r).
  all: try kvsl.
  all: try (unfold Model.UndefStructPredvuint8m8_t, Model.UndefStructPredvuint8m1_t; csimpl; entailer!).
  all: try ksub.
  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_16_pure : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_16_pure.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_16_pure; intros; entailer!. all: try kvsl.
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_16 : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_16.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_16; intros _; unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_16_aux; intros; entailer!.
  all: try apply Z.rem_1_r.
  all: try (rewrite sizeof_uchar; apply Z.rem_1_r).
  all: try kvsl.
  all: try (unfold Model.UndefStructPredvuint8m8_t, Model.UndefStructPredvuint8m1_t; csimpl; entailer!).
  all: try ksub.
  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_17 : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_17.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_17; intros; entailer!. all: try kvsl.
  all: try (replace (output_pre + 0 * sizeof (UCHAR)) with output_pre by (rewrite sizeof_uchar; lia); apply store_uchar_undef_store_uchar).
  all: try apply UCharArray.full_to_undef_full.
  all: try (unfold Model.UndefStructPredvuint8m8_t, Model.UndefStructPredvuint8m1_t; csimpl; entailer!).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_18 : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_18.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_18; intros; entailer!. all: try kvsl.
  all: try (replace (output_pre + 0 * sizeof (UCHAR)) with output_pre by (rewrite sizeof_uchar; lia); apply store_uchar_undef_store_uchar).
  all: try apply UCharArray.full_to_undef_full.
  all: try (unfold Model.UndefStructPredvuint8m8_t, Model.UndefStructPredvuint8m1_t; csimpl; entailer!).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_19_pure : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_19_pure.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_19_pure; intros; entailer!. all: try kvsl.
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_19 : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_19.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_19; intros _; unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_19_aux; intros; entailer!.
  all: try apply Z.rem_1_r.
  all: try (rewrite sizeof_uchar; apply Z.rem_1_r).
  all: try kvsl.
  all: try (unfold Model.UndefStructPredvuint8m8_t, Model.UndefStructPredvuint8m1_t; csimpl; entailer!).
  all: try ksub.
  all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.
Lemma proof_of_xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_20 : xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_20.
Proof.
  unfold xnn_u8_rminmax_ukernel__rvv_u8v_partial_solve_wit_20; intros; entailer!. all: try kvsl.
  all: try (replace (output_pre + 0 * sizeof (UCHAR)) with output_pre by (rewrite sizeof_uchar; lia); apply store_uchar_undef_store_uchar).
  all: try apply UCharArray.full_to_undef_full.
  all: try (unfold Model.UndefStructPredvuint8m8_t, Model.UndefStructPredvuint8m1_t; csimpl; entailer!).
Qed.
End Checked_kernel.
