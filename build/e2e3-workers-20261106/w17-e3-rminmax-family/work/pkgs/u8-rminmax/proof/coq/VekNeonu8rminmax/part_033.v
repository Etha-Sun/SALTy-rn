Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From VekLib Require Import Vspec NeonModel NeonLanes.
From VekNeon Require Import neon_uchar_strategy_goal neon_uchar_strategy_proof.
From VekNeonu8rminmax Require Import kernel_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

From VekNeonu8rminmax Require Import kernel_pre.
Lemma proof_of_xnn_reduce_max_u8_partial_solve_wit_7 : xnn_reduce_max_u8_partial_solve_wit_7.
Proof. unfold xnn_reduce_max_u8_partial_solve_wit_7, xnn_reduce_max_u8_partial_solve_wit_7_aux; intros _; intros; szn; try (uchar_rng a0 Hr0); try (uchar_rng a1 Hr1); try (uchar_rng a2 Hr2); try (uchar_rng a3 Hr3); try (uchar_rng a4 Hr4); try (uchar_rng a5 Hr5); try (uchar_rng a6 Hr6); try (uchar_rng a7 Hr7); try (uchar_rng a8 Hr8); try (uchar_rng a9 Hr9); try (uchar_rng a10 Hr10); try (uchar_rng a11 Hr11); try (uchar_rng a12 Hr12); try (uchar_rng a13 Hr13); try (uchar_rng a14 Hr14); try (uchar_rng a15 Hr15); uchar_ranges_done; try (unfold UndefStructPreduint8x16_t; csimpl); entailer!; try (unfold zmax in *); try (unfold zmin in *); try lia. Qed.
