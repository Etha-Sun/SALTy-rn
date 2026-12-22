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
Definition mul_values (n:Z) (X Y:list fp32) : list fp32 :=
 vgen n (fun j => of32 (rv_fmul (bits32 (Znth j X (of32 0))) (bits32 (Znth j Y (of32 0))))).
(* The only input-domain condition: buffer lengths (n active cells plus the 3 readable tail cells).
   No hypothesis on NaN, Inf, sign or magnitude of any input or product. *)
Definition mul_len (n:Z) (X Y:list fp32) : Prop := Zlength X = n+3 /\ Zlength Y = n+3.
(* NEON-side result: each lane equals the RVV lane value up to NaN payload/sign (nan_eqv). *)
Definition mul_related (n:Z) (X Y O:list fp32) : Prop :=
 Zlength O = n /\ forall j, 0 <= j < n ->
 nan_eqv (bits32 (Znth j O (of32 0)))
 (rv_fmul (bits32 (Znth j X (of32 0))) (bits32 (Znth j Y (of32 0)))).
Lemma mul_values_zero : forall X Y, mul_values 0 X Y = [].
Proof. reflexivity. Qed.
Lemma mul_values_length : forall n X Y, 0<=n -> Zlength (mul_values n X Y)=n.
Proof. intros. unfold mul_values. apply Zlength_vgen; lia. Qed.
Lemma mul_values_append : forall k n X Y,
 0<=k -> 0<=n -> k+n<=Zlength X -> k+n<=Zlength Y ->
 mul_values k X Y ++ mul_values n (sublist k (Zlength X) X) (sublist k (Zlength Y) Y) = mul_values (k+n) X Y.
Proof.
 intros k n X Y Hk Hn HX HY. apply (proj2 (list_eq_ext _ _ (of32 0))). split.
 - rewrite Zlength_app, !mul_values_length by lia. reflexivity.
 - intros j Hj. rewrite Zlength_app, !mul_values_length in Hj by lia.
   destruct (Z_lt_dec j k).
   + rewrite app_Znth1 by (rewrite mul_values_length by lia; lia).
     unfold mul_values. rewrite !Znth_vgen by lia. reflexivity.
   + rewrite app_Znth2 by (rewrite mul_values_length by lia; lia).
     rewrite mul_values_length by lia. unfold mul_values.
     rewrite !Znth_vgen by lia. rewrite !Znth_sublist by lia.
     replace (j-k+k) with j by lia. reflexivity.
Qed.
Print Assumptions mul_values_append.
Lemma mul_related_zero : forall X Y, mul_related 0 X Y [].
Proof. intros. split;[reflexivity|intros;lia]. Qed.
Lemma mul_related_self : forall n X Y, 0<=n -> mul_related n X Y (mul_values n X Y).
Proof.
 intros n X Y Hn. split;[apply mul_values_length;assumption|].
 intros j Hj. unfold mul_values. rewrite Znth_vgen by lia.
 rewrite bits32_of32 by (unfold rv_fmul;apply bits32_range). apply nan_eqv_refl.
Qed.
