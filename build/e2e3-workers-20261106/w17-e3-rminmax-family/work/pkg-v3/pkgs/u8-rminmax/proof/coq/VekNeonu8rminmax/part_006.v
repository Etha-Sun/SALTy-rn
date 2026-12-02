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
Lemma proof_of_xnn_loadu_u8_partial_solve_wit_1 : xnn_loadu_u8_partial_solve_wit_1.
Proof. unfold xnn_loadu_u8_partial_solve_wit_1, xnn_loadu_u8_partial_solve_wit_1_aux; intros _; intros; sbst; szn; try (uchar_rng idx Hr0); uchar_ranges_done; entailer!; try (unfold zmax in *); try (unfold zmin in *); try lia. Qed.
