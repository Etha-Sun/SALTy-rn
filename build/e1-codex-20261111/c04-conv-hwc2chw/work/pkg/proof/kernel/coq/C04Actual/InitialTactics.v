(* Modular address algebra and the initial row control state. *)
From Coq Require Import ZArith Lia Ring.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model Memory DomainFacts.
From C04Join Require Import JoinModel.
From C04Loop Require Import RowLoop.
From C04Actual Require Import InitialFacts ArithmeticTactics.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Ltac u64_algebra :=
 unfold unsigned_last_nbits,c04_u64;
 repeat first [rewrite Z.add_mod_idemp_l by lia | rewrite Z.add_mod_idemp_r by lia
 | rewrite Z.mul_mod_idemp_l by lia | rewrite Z.mul_mod_idemp_r by lia
 | rewrite Zminus_mod_idemp_l | rewrite Zminus_mod_idemp_r | rewrite Z.mod_mod by lia];
 first [reflexivity | f_equal; ring | rewrite Z.mod_small; [ring|split;nia]].
Ltac initial_condition :=
 first [assumption | reflexivity | apply prefix_self
 | unfold Z_min; rewrite Z.min_l by lia; apply progress_initial; lia
 | scalar_arithmetic
 | solve [u64_algebra]
 | solve [match goal with |- _ = row_base ?i ?z ?h ?n ?row =>
          unfold row_base; destruct (Z.ltb_spec row 0); try lia;
          destruct (Z.leb_spec h row); try lia; cbn; first [reflexivity|ring]
          end]].
