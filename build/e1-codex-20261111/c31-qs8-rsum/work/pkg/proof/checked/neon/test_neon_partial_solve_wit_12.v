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
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import NeonLib.NeonLib.
Require Import Qs8Rsum.Model RsumNeon.Types.
Local Open Scope sac.
From RsumStrategies Require Import rsum_strategy_goal.
From RsumStrategies Require Import rsum_strategy_proof.

From RsumNeon Require Import flat_goal.
Lemma proof_of_test_neon_partial_solve_wit_12 : test_neon_partial_solve_wit_12.
Proof.
  unfold test_neon_partial_solve_wit_12, test_neon_partial_solve_wit_12_aux.
  pre_process; unfold UndefStructPredint8x16_t, UndefStructPredint16x8_t, UndefStructPredint32x4_t, rs_c004 in *;
  repeat match goal with H: _ /\ _ |- _ => destruct H end;
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;
  rewrite ?local_field_address;
  repeat rewrite Z.quot_1_r in *; entailer!; try lia.
Qed.
Print Assumptions proof_of_test_neon_partial_solve_wit_12.
