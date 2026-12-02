From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
Import ListNotations.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Local Open Scope list_scope.
Definition UndefStructPredfloat32x4_t (p:Z) : Assertion :=
 UIntArray.undef_full &(p # "float32x4_t" ->ₛ "s") 4.
Definition UndefStructPredfloat32x2_t (p:Z) : Assertion :=
 UIntArray.undef_full &(p # "float32x2_t" ->ₛ "s") 2.
Definition div_values (n:Z) (X Y:list fp32) : list fp32 :=
 vgen n (fun j => of32 (rv_fdiv (bits32 (Znth j X (of32 0))) (bits32 (Znth j Y (of32 0))))).
(* C-017b: the active inputs and their computed quotients contain no NaN. *)
Definition div_ok (n:Z) (X Y:list fp32) : Prop :=
 Zlength X = n+3 /\ Zlength Y = n+3 /\
 forall j, 0 <= j < n ->
 isnan (bits32 (Znth j X (of32 0))) = false /\
 isnan (bits32 (Znth j Y (of32 0))) = false /\
 isnan (bits32 (fp32_div (Znth j X (of32 0)) (Znth j Y (of32 0)))) = false.
Lemma div_values_zero : forall X Y, div_values 0 X Y = [].
Proof. reflexivity. Qed.
Lemma div_values_length : forall n X Y, 0<=n -> Zlength (div_values n X Y)=n.
Proof. intros. unfold div_values. apply Zlength_vgen; lia. Qed.
Lemma div_values_append : forall k n X Y,
 0<=k -> 0<=n -> k+n<=Zlength X -> k+n<=Zlength Y ->
 div_values k X Y ++ div_values n (sublist k (Zlength X) X) (sublist k (Zlength Y) Y) = div_values (k+n) X Y.
Proof.
 intros k n X Y Hk Hn HX HY. apply (proj2 (list_eq_ext _ _ (of32 0))). split.
 - rewrite Zlength_app, !div_values_length by lia. reflexivity.
 - intros j Hj. rewrite Zlength_app, !div_values_length in Hj by lia.
   destruct (Z_lt_dec j k).
   + rewrite app_Znth1 by (rewrite div_values_length by lia; lia).
     unfold div_values. rewrite !Znth_vgen by lia. reflexivity.
   + rewrite app_Znth2 by (rewrite div_values_length by lia; lia).
     rewrite div_values_length by lia. unfold div_values.
     rewrite !Znth_vgen by lia. rewrite !Znth_sublist by lia.
     replace (j-k+k) with j by lia. reflexivity.
Qed.
Print Assumptions div_values_append.
