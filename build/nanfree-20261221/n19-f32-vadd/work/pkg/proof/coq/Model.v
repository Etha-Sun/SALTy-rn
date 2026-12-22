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
Definition add_values (n:Z) (X Y:list fp32) : list fp32 :=
 vgen n (fun j => of32 (rv_fadd (bits32 (Znth j X (of32 0))) (bits32 (Znth j Y (of32 0))))).
(* Layout only: each input provides n+3 defined cells (covers NEON tail loads). No condition on the float values. *)
Definition add_len_ok (n:Z) (X Y:list fp32) : Prop := Zlength X = n+3 /\ Zlength Y = n+3.
(* NEON output list L equals the exact RVV lane list up to the NaN payload (nan_eqv: same bits, or both NaN). *)
Definition add_related (n:Z) (X Y L:list fp32) : Prop :=
 Zlength L = n /\ forall j, 0 <= j < n ->
 nan_eqv (bits32 (Znth j L (of32 0))) (rv_fadd (bits32 (Znth j X (of32 0))) (bits32 (Znth j Y (of32 0)))).
(* A block B starting at offset k of the output. *)
Definition add_rel_piece (k n:Z) (X Y B:list fp32) : Prop :=
 Zlength B = n /\ forall j, 0 <= j < n ->
 nan_eqv (bits32 (Znth j B (of32 0))) (rv_fadd (bits32 (Znth (k+j) X (of32 0))) (bits32 (Znth (k+j) Y (of32 0)))).
Lemma add_values_zero : forall X Y, add_values 0 X Y = [].
Proof. reflexivity. Qed.
Lemma add_values_length : forall n X Y, 0<=n -> Zlength (add_values n X Y)=n.
Proof. intros. unfold add_values. apply Zlength_vgen; lia. Qed.
Lemma add_values_append : forall k n X Y,
 0<=k -> 0<=n -> k+n<=Zlength X -> k+n<=Zlength Y ->
 add_values k X Y ++ add_values n (sublist k (Zlength X) X) (sublist k (Zlength Y) Y) = add_values (k+n) X Y.
Proof.
 intros k n X Y Hk Hn HX HY. apply (proj2 (list_eq_ext _ _ (of32 0))). split.
 - rewrite Zlength_app, !add_values_length by lia. reflexivity.
 - intros j Hj. rewrite Zlength_app, !add_values_length in Hj by lia.
   destruct (Z_lt_dec j k).
   + rewrite app_Znth1 by (rewrite add_values_length by lia; lia).
     unfold add_values. rewrite !Znth_vgen by lia. reflexivity.
   + rewrite app_Znth2 by (rewrite add_values_length by lia; lia).
     rewrite add_values_length by lia. unfold add_values.
     rewrite !Znth_vgen by lia. rewrite !Znth_sublist by lia.
     replace (j-k+k) with j by lia. reflexivity.
Qed.
Print Assumptions add_values_append.
Lemma add_related_zero : forall X Y, add_related 0 X Y [].
Proof. intros. split;[reflexivity|intros;lia]. Qed.
Lemma add_related_append : forall k n X Y L B,
 0<=k -> 0<=n -> add_related k X Y L -> add_rel_piece k n X Y B -> add_related (k+n) X Y (L++B).
Proof.
 intros k n X Y L B Hk Hn [HL HP] [HB HQ]. split.
 - rewrite Zlength_app. lia.
 - intros j Hj. destruct (Z_lt_dec j k).
   + rewrite app_Znth1 by lia. apply HP. lia.
   + rewrite app_Znth2 by lia. rewrite HL.
     replace j with (k+(j-k)) at 2 3 by lia. apply HQ. lia.
Qed.
Lemma add_values_related : forall n X Y, 0<=n -> add_related n X Y (add_values n X Y).
Proof.
 intros n X Y Hn. split;[apply add_values_length;assumption|].
 intros j Hj. unfold add_values. rewrite Znth_vgen by lia.
 rewrite bits32_of32 by (unfold rv_fadd;apply bits32_range). apply nan_eqv_refl.
Qed.
