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
Lemma proof_of_xnn_s8_rminmax_ukernel__neon_u32_acc2_partial_solve_wit_4 : xnn_s8_rminmax_ukernel__neon_u32_acc2_partial_solve_wit_4.
Proof. unfold xnn_s8_rminmax_ukernel__neon_u32_acc2_partial_solve_wit_4, xnn_s8_rminmax_ukernel__neon_u32_acc2_partial_solve_wit_4_aux; intros _; intros; sbst; szn; try (char_rng Imin Hr0); try (char_rng Imax Hr1); char_ranges_done; try (unfold UndefStructPredint8x16_t; csimpl); entailer!; try (unfold zmax in *); try (unfold zmin in *); try lia. Qed.
