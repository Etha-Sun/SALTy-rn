Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From VekLib Require Import Vspec NeonModel NeonLanes.
From VekNeon Require Import neon_char_strategy_goal neon_char_strategy_proof.
From VekNeons8rminmax Require Import kernel_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

From VekNeons8rminmax Require Import kernel_pre.
Lemma proof_of_xnn_reduce_max_s8_partial_solve_wit_7 : xnn_reduce_max_s8_partial_solve_wit_7.
Proof. unfold xnn_reduce_max_s8_partial_solve_wit_7, xnn_reduce_max_s8_partial_solve_wit_7_aux; intros _; intros; szn; try (char_rng a0 Hr0); try (char_rng a1 Hr1); try (char_rng a2 Hr2); try (char_rng a3 Hr3); try (char_rng a4 Hr4); try (char_rng a5 Hr5); try (char_rng a6 Hr6); try (char_rng a7 Hr7); try (char_rng a8 Hr8); try (char_rng a9 Hr9); try (char_rng a10 Hr10); try (char_rng a11 Hr11); try (char_rng a12 Hr12); try (char_rng a13 Hr13); try (char_rng a14 Hr14); try (char_rng a15 Hr15); char_ranges_done; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try (unfold zmin in *); try lia. Qed.
