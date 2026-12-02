Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From HvxU Require Import hvx_kernel_exp_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import LutSpec.LutSpec.
From HvxStrat Require Import hvx_strategy_goal hvx_strategy_proof mod1_strategy_goal mod1_strategy_proof.
Require Import HvxL.HvxModel.
Require Import HvxL.HvxStructModel.
Local Open Scope sac.

Ltac hsub := try subst; try (rewrite sizeof_uchar in *).

Ltac gA :=
  match goal with
  | |- UCharArray.full ?p ?n ?L |-- _ ** UCharArray.missing_i _ ?i _ _ _ =>
      sep_apply (UCharArray.full_split_to_missing_i p i n L 0);
      [ rewrite ?sizeof_uchar, ?Z.mul_0_l, ?Z.add_0_r, ?Z.mul_1_r; entailer!
      | lia ]
  end.

Ltac gB :=
  match goal with
  | |- UCharArray.undef_full ?p ?n |-- _ ** UCharArray.undef_full _ _ =>
      sep_apply (UCharArray.undef_full_split_to_undef_full p 1 n);
      [ sep_apply (UCharArray.undef_full_to_undef_seg p 1);
        pose proof (UCharArray.undef_seg_unfold p 0 1 ltac:(lia)) as [Hu _];
        sep_apply Hu;
        pose proof (UCharArray.undef_seg_empty p 1) as [Hu2 _];
        sep_apply Hu2;
        replace (p + 0 * sizeof (UCHAR)) with p by (rewrite sizeof_uchar; lia);
        replace (p + 1 * sizeof (UCHAR)) with (p + 1) by (rewrite sizeof_uchar; lia);
        rewrite ?sizeof_uchar, ?Z.mul_1_r; entailer!
      | lia ]
  end.

From HvxP Require Import HvxLutCore HvxLoop.

Ltac hZA := match goal with H : Zlength ?A = ?N |- _ => rewrite H in * end.

Ltac hent := entailer!.

Ltac hv_drop0 n := match goal with |- context [UCharArray.full ?a n ?l] => sep_apply (hv_emp_uc a n l ltac:(lia)) end.

Module Checked : hvx_kernel_exp_goal.VC_Correct.
Include CheckedHvx.
Include CheckedMod1.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_1 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_1.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_1; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_2 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_2.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_2; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_3 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_3.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_3; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_4 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_4.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_4; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_5 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_5.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_5; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_6 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_6.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_6; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_7 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_7.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_7; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_8 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_8.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_8; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_9 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_9.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_9; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_10 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_10.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_10; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_11 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_11.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_11; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_12 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_12.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_12; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_13 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_13.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_13; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_14 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_14.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_14; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_15 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_15.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_15; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_16 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_16.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_16; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_17 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_17.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_17; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_18 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_18.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_18; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_19 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_19.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_19; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_20 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_20.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_20; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_21 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_21.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_21; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_22 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_22.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_22; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_23 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_23.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_23; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_24 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_24.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_24; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_25 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_25.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_25; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_26 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_26.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_26; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_27 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_27.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_27; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_28 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_28.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_28; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_29 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_29.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_29; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_30 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_30.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_30; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_31 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_31.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_31; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_32 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_32.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_32; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_33 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_33.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_33; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_34 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_34.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_34; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_35 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_35.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_35; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_36 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_36.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_36; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_37 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_37.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_37; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_38 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_38.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_38; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_39 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_39.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_39; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_40 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_40.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_40; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_41 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_41.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_41; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_42 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_42.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_42; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_43 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_43.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_43; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_44 : xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_44.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_safety_wit_44; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try (rewrite sizeof_uchar; lia).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_1_pure : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_1_pure.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_1_pure; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_1 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_1.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_1; intros _; unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_1_aux; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_2_pure : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_2_pure.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_2_pure; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_2 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_2.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_2; intros _; unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_2_aux; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_3_pure : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_3_pure.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_3_pure; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_3 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_3.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_3; intros _; unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_3_aux; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_4_pure : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_4_pure.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_4_pure; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_4 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_4.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_4; intros _; unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_4_aux; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_5_pure : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_5_pure.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_5_pure; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_5 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_5.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_5; intros _; unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_5_aux; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_6_pure : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_6_pure.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_6_pure; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_6 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_6.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_6; intros _; unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_6_aux; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_7 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_7.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_7; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_8 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_8.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_8; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_9 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_9.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_9; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_10 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_10.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_10; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_11 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_11.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_11; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_12 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_12.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_12; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_13_pure : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_13_pure.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_13_pure; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_13 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_13.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_13; intros _; unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_13_aux; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_14 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_14.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_14; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_15 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_15.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_15; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_16 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_16.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_16; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_17 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_17.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_17; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_18 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_18.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_18; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_19 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_19.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_19; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_20 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_20.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_20; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_21 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_21.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_21; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_22 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_22.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_22; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_23 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_23.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_23; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_24 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_24.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_24; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_25 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_25.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_25; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_26 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_26.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_26; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_27 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_27.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_27; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_28 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_28.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_28; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_29_pure : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_29_pure.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_29_pure; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_29 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_29.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_29; intros _; unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_29_aux; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_30_pure : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_30_pure.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_30_pure; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_30 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_30.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_30; intros _; unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_30_aux; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_31 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_31.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_31; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_32 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_32.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_32; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_33 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_33.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_33; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_34 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_34.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_34; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_35 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_35.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_35; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_36 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_36.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_36; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_37 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_37.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_37; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_38 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_38.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_38; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_39 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_39.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_39; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_40 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_40.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_40; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_41 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_41.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_41; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_42 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_42.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_42; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_43 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_43.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_43; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_44 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_44.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_44; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_45 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_45.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_45; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_46 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_46.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_46; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_47 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_47.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_47; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_48 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_48.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_48; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_49 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_49.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_49; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_50 : xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_50.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_partial_solve_wit_50; intros; entailer!. all: try apply UCharArray.full_to_undef_full. all: try apply Z.rem_1_r. all: try (rewrite sizeof_uchar; apply Z.rem_1_r). all: try (unfold UndefStructPredHVX_Vector; csimpl; entailer!). all: try (unfold UndefStructPredHVX_VectorPair; csimpl; entailer!). all: try (hsub; entailer!; try lia). all: try gA. all: try gB. all: try (rewrite sizeof_uchar; lia). all: try lia. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!).
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_entail_wit_1 : xnn_x8_lut_ukernel__hvx_vlut32_u128_entail_wit_1.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_entail_wit_1. left; intros. unfold UndefStructPredHVX_Vector; csimpl; prop_apply (hv_full_facts table_pre 256 TB); prop_apply (hv_full_facts input_pre N A); Intros; sep_apply (UCharArray.full_split_to_full table_pre 128 256 TB); [ replace (256 - 128) with 128 by lia; entailer! | lia ].
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_entail_wit_2 : xnn_x8_lut_ukernel__hvx_vlut32_u128_entail_wit_2.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_entail_wit_2. right; intros. entailer!. all: rewrite ?Z.sub_diag, ?Z.sub_0_r. all: first [ (symmetry; apply sublist_self; lia) | (rewrite hv_sublist_nil by lia; reflexivity) | reflexivity | lia ].
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_entail_wit_3 : xnn_x8_lut_ukernel__hvx_vlut32_u128_entail_wit_3.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_entail_wit_3. left; intros. subst k_2; hsub; Exists D_qcpv_t4_2; Exists D_qcpv_t3_2; Exists D_qcpv_t2_2; Exists D_qcpv_t1_2; Exists D_vt_hi_2; Exists D_vt_lo_2; Exists (batch_pre - batch + 128); match goal with |- context [UCharArray.full ?p (Zlength A - (batch_pre - batch)) (sublist (batch_pre - batch) (Zlength A) A)] => prop_apply (hv_full_range p (Zlength A - (batch_pre - batch)) (sublist (batch_pre - batch) (Zlength A) A)) end; Intros; pose proof (hv_block TB A (Zlength A) (batch_pre - batch) ltac:(assumption) ltac:(reflexivity) ltac:(assumption) ltac:(lia) ltac:(lia)) as E; unfold hvx_lut_vy in E; cbv zeta in E; rewrite E; sep_apply (hv_out_step TB A output_pre (output_pre + (batch_pre - batch) * 1) (batch_pre - batch) ltac:(lia) ltac:(lia) ltac:(rewrite sizeof_uchar; lia)); sep_apply (hv_in_step A input_pre (input_pre + (batch_pre - batch) * 1) (batch_pre - batch) (Zlength A) ltac:(reflexivity) ltac:(lia) ltac:(lia) ltac:(rewrite sizeof_uchar; lia)); entailer!; rewrite Z.rem_mod_nonneg in PreH6 by lia; rewrite Z.rem_mod_nonneg by lia; rewrite Z.add_mod by lia; rewrite PreH6; reflexivity.
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_entail_wit_4 : xnn_x8_lut_ukernel__hvx_vlut32_u128_entail_wit_4.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_entail_wit_4. right; intros. rewrite ?sizeof_uchar in *; pose proof (hv_ceil_q batch_pre k_2 batch ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as [C1 C2]; rewrite C2 in *; sep_apply (hv_emp_uc (input_pre + (batch_pre - batch_pre + (N - (batch_pre - batch_pre))) * 1) (N - (N - (batch_pre - batch_pre))) (sublist (N - (batch_pre - batch_pre)) N A) ltac:(lia)); entailer!; try lia.
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_entail_wit_5 : xnn_x8_lut_ukernel__hvx_vlut32_u128_entail_wit_5.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_entail_wit_5. left; intros. rewrite ?sizeof_uchar in *; Exists D_qcpv_t18_2; Exists D_qcpv_t17_2; Exists D_qcpv_t16_2; Exists D_qcpv_t15_2; Exists D_qcpv_t14_2; Exists D_qcpv_t13_2; Exists D_qcpv_t12_2; Exists D_qcpv_t4_2; Exists D_qcpv_t3_2; Exists D_qcpv_t2_2; Exists D_qcpv_t1_2; Exists D_vt_hi_2; Exists D_vt_lo_2; Exists (m_2 + 1); Exists k_3; replace (m_2 + 1 - k_3) with (m_2 - k_3 + 1) by lia; rewrite hv_out_snoc by (try rewrite hv_vy_len; try apply hvx_vloadu_length; lia); entailer!; try lia.
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_entail_wit_6 : xnn_x8_lut_ukernel__hvx_vlut32_u128_entail_wit_6.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_entail_wit_6. right; intros. rewrite ?sizeof_uchar in *; entailer!. all: first [ (apply hv_sublist_nil; lia) | (hv_ylen; replace (batch_pre - (batch - 1) - batch_pre ÷ 128 * 128) with 1 by lia; rewrite hv_snoc0 by lia; reflexivity) ].
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_return_wit_1 : xnn_x8_lut_ukernel__hvx_vlut32_u128_return_wit_1.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_return_wit_1. left; intros. rewrite ?sizeof_uchar in *; subst batch_2; rewrite ?Z.sub_0_r in *; subst m; prop_apply (hv_full_range input_2 (N - k_2) (sublist k_2 N A)); Intros; pose proof (hv_block TB A N k_2 ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia)) as E; rewrite E; rewrite (hv_lut_prefix TB A k_2 batch_pre N) by lia; subst input_2; hv_drop0 (Zlength A - batch_pre ÷ 128 * 128 - (N - batch_pre ÷ 128 * 128)); hv_drop0 (128 - 128); pose proof (UCharArray.full_merge_to_full input_pre k_2 N (sublist 0 k_2 A) (sublist k_2 N A) ltac:(lia)) as M1; rewrite <- sublist_split in M1 by lia; rewrite (sublist_self A N) in M1 by lia; pose proof (UCharArray.full_merge_to_full table_pre 128 256 (sublist 0 128 TB) (sublist 128 256 TB) ltac:(lia)) as M2; replace (256 - 128) with 128 in M2 by lia; rewrite <- sublist_split in M2 by lia; rewrite (sublist_self TB 256) in M2 by lia; rewrite ?sizeof_uchar in M1; rewrite ?sizeof_uchar in M2; sep_apply M1; sep_apply M2; entailer!.
Qed.

Lemma proof_of_xnn_x8_lut_ukernel__hvx_vlut32_u128_return_wit_2 : xnn_x8_lut_ukernel__hvx_vlut32_u128_return_wit_2.
Proof. unfold xnn_x8_lut_ukernel__hvx_vlut32_u128_return_wit_2. left; intros. rewrite ?sizeof_uchar in *; subst batch; rewrite ?Z.sub_0_r in *; subst k; subst input; hv_drop0 (N - (N - (batch_pre - batch_pre))); pose proof (UCharArray.full_merge_to_full input_pre batch_pre N (sublist 0 batch_pre A) (sublist batch_pre N A) ltac:(lia)) as M1; rewrite <- sublist_split in M1 by lia; rewrite (sublist_self A N) in M1 by lia; pose proof (UCharArray.full_merge_to_full table_pre 128 256 (sublist 0 128 TB) (sublist 128 256 TB) ltac:(lia)) as M2; replace (256 - 128) with 128 in M2 by lia; rewrite <- sublist_split in M2 by lia; rewrite (sublist_self TB 256) in M2 by lia; rewrite ?sizeof_uchar in M1; rewrite ?sizeof_uchar in M2; sep_apply M1; sep_apply M2; entailer!.
Qed.

End Checked.
