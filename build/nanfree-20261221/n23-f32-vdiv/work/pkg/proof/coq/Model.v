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
(* Shape only: both inputs hold n+3 readable cells. No NaN, finiteness or sign condition (C-017b removed). *)
Definition div_len (n:Z) (X Y:list fp32) : Prop := Zlength X = n+3 /\ Zlength Y = n+3.
(* NEON result list L agrees lane by lane with the exact RVV quotient, up to NaN payload (nan_eqv). *)
Definition div_related (n:Z) (X Y L:list fp32) : Prop :=
 Zlength L = n /\ forall j, 0 <= j < n ->
 nan_eqv (bits32 (Znth j L (of32 0)))
 (rv_fdiv (bits32 (Znth j X (of32 0))) (bits32 (Znth j Y (of32 0)))).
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
Lemma div_related_zero : forall X Y, div_related 0 X Y [].
Proof. intros. split;[reflexivity|intros;lia]. Qed.
Lemma div_values_related : forall n X Y, 0<=n -> div_related n X Y (div_values n X Y).
Proof.
 intros n X Y Hn. split;[apply div_values_length;assumption|].
 intros j Hj. unfold div_values. rewrite Znth_vgen by lia.
 rewrite bits32_of32 by (unfold rv_fdiv;apply bits32_range). apply nan_eqv_refl.
Qed.
Lemma div_related_app : forall k n X Y L B,
 0<=k -> 0<=n -> div_related k X Y L -> Zlength B = n ->
 (forall i, 0<=i<n -> nan_eqv (bits32 (Znth i B (of32 0)))
   (rv_fdiv (bits32 (Znth (k+i) X (of32 0))) (bits32 (Znth (k+i) Y (of32 0))))) ->
 div_related (k+n) X Y (L++B).
Proof.
 intros k n X Y L B Hk Hn [HL HP] HB HQ. split;[rewrite Zlength_app;lia|].
 intros j Hj. destruct (Z_lt_dec j k).
 - rewrite app_Znth1 by lia. apply HP;lia.
 - rewrite app_Znth2 by lia. rewrite HL.
   specialize (HQ (j-k) ltac:(lia)). replace (k+(j-k)) with j in HQ by lia. exact HQ.
Qed.
Print Assumptions div_related_app.
