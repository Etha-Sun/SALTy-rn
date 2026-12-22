From Coq Require Import ZArith List Lia String Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Local Open Scope list_scope.
Definition UndefStructPredfloat32x4_t (p:Z) : Assertion :=
 UIntArray.undef_full &(p # "float32x4_t" ->ₛ "s") 4.
Definition UndefStructPredfloat32x2_t (p:Z) : Assertion :=
 UIntArray.undef_full &(p # "float32x2_t" ->ₛ "s") 2.
Definition sqrt_values (n:Z) (X:list fp32) : list fp32 :=
 vgen n (fun j => of32 (rv_fsqrt (bits32 (Znth j X (of32 0))))).
(* NEON-side observation: Y agrees lane-wise with the RVV vfsqrt result up to NaN identity (R-000). *)
Definition sqrt_related (n:Z) (X Y:list fp32) : Prop :=
 Zlength Y=n /\ forall i, 0<=i<n ->
 nan_eqv (bits32 (Znth i Y (of32 0))) (rv_fsqrt (bits32 (Znth i X (of32 0)))).
Lemma sqrt_values_zero : forall X, sqrt_values 0 X=[].
Proof. reflexivity. Qed.
Lemma sqrt_values_length : forall n X, 0<=n -> Zlength(sqrt_values n X)=n.
Proof. intros. unfold sqrt_values. apply Zlength_vgen;lia. Qed.
Lemma sqrt_values_append : forall k n X,
 0<=k -> 0<=n -> k+n<=Zlength X ->
 sqrt_values k X ++ sqrt_values n (sublist k (Zlength X) X)=sqrt_values(k+n)X.
Proof.
 intros k n X Hk Hn HX. apply(proj2(list_eq_ext _ _ (of32 0))). split.
 - rewrite Zlength_app,!sqrt_values_length by lia;reflexivity.
 - intros j Hj. rewrite Zlength_app,!sqrt_values_length in Hj by lia.
   destruct(Z_lt_dec j k).
   + rewrite app_Znth1 by(rewrite sqrt_values_length by lia;lia).
     unfold sqrt_values;rewrite !Znth_vgen by lia;reflexivity.
   + rewrite app_Znth2 by(rewrite sqrt_values_length by lia;lia).
     rewrite sqrt_values_length by lia. unfold sqrt_values.
     rewrite !Znth_vgen by lia. rewrite Znth_sublist by lia.
     replace(j-k+k)with j by lia;reflexivity.
Qed.
