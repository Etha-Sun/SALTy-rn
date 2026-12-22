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
Definition cm_lane (imag:Z) (ar ai br bi:fp32) : fp32 :=
 if Z.eq_dec imag 0 then
 of32 (rv_fsub (rv_fmul (bits32 ar) (bits32 br)) (rv_fmul (bits32 ai) (bits32 bi)))
 else of32 (rv_fadd (rv_fmul (bits32 ar) (bits32 bi)) (rv_fmul (bits32 ai) (bits32 br))).
Definition cm_piece (imag k count n:Z) (X Y:list fp32) : list fp32 :=
 vgen count (fun j => cm_lane imag (Znth (k+j) X (of32 0))
 (Znth (n+k+j) X (of32 0)) (Znth (k+j) Y (of32 0)) (Znth (n+k+j) Y (of32 0))).
(* The only requirement on the data: lengths (2n planar floats plus three readable tail cells).
   There is no condition on the values: NaN, Inf, zero, subnormal inputs are all allowed. *)
Definition cm_len (n:Z) (X Y:list fp32) : Prop := Zlength X = 2*n+3 /\ Zlength Y = 2*n+3.
(* Lane-wise nan_eqv (bit-identical, or both NaN) between two float lists. *)
Definition fp_eqv (A B:list fp32) : Prop :=
 Zlength A = Zlength B /\ forall j, 0<=j<Zlength A ->
 nan_eqv (bits32 (Znth j A (of32 0))) (bits32 (Znth j B (of32 0))).
Lemma fp_eqv_nil : fp_eqv [] [].
Proof. split;[reflexivity|intros j Hj;rewrite Zlength_nil in Hj;lia]. Qed.
Lemma fp_eqv_refl : forall A, fp_eqv A A.
Proof. intros;split;[reflexivity|intros;apply nan_eqv_refl]. Qed.
Lemma fp_eqv_app : forall A1 B1 A2 B2, fp_eqv A1 B1 -> fp_eqv A2 B2 -> fp_eqv (A1++A2) (B1++B2).
Proof.
 intros A1 B1 A2 B2 [H1 P1] [H2 P2]. split.
 - rewrite !Zlength_app;lia.
 - intros j Hj. rewrite Zlength_app in Hj.
   pose proof (Zlength_nonneg A1);pose proof (Zlength_nonneg A2).
   destruct (Z_lt_dec j (Zlength A1)).
   + rewrite !app_Znth1 by lia. apply P1;lia.
   + rewrite !app_Znth2 by lia. rewrite <-H1. apply P2;lia.
Qed.
Lemma cm_piece_length : forall m k c n X Y, 0<=c -> Zlength(cm_piece m k c n X Y)=c.
Proof. intros; unfold cm_piece; apply Zlength_vgen; lia. Qed.
Lemma cm_piece_zero : forall m k n X Y, cm_piece m k 0 n X Y=[].
Proof. reflexivity. Qed.
Lemma cm_piece_append : forall m k c d n X Y, 0<=c -> 0<=d ->
 cm_piece m k c n X Y ++ cm_piece m (k+c) d n X Y=cm_piece m k (c+d) n X Y.
Proof.
 intros. apply (proj2 (list_eq_ext _ _ (of32 0))). split.
 - rewrite Zlength_app, !cm_piece_length by lia; reflexivity.
 - intros j Hj. rewrite Zlength_app, !cm_piece_length in Hj by lia.
   destruct (Z_lt_dec j c).
   + rewrite app_Znth1 by (rewrite cm_piece_length by lia;lia).
     unfold cm_piece; rewrite !Znth_vgen by lia; reflexivity.
   + rewrite app_Znth2 by (rewrite cm_piece_length by lia;lia).
     rewrite cm_piece_length by lia. unfold cm_piece; rewrite !Znth_vgen by lia.
     replace (k+c+(j-c)) with (k+j) by lia.
     replace (n+(k+c)+(j-c)) with (n+k+j) by lia; reflexivity.
Qed.
Lemma fp_eqv_cm_app : forall m n X Y k c L A, 0<=k -> 0<=c ->
 fp_eqv L (cm_piece m 0 k n X Y) -> fp_eqv A (cm_piece m k c n X Y) ->
 fp_eqv (L++A) (cm_piece m 0 (k+c) n X Y).
Proof.
 intros m n X Y k c L A Hk Hc HL HA.
 pose proof (cm_piece_append m 0 k c n X Y Hk Hc) as E. rewrite Z.add_0_l in E.
 rewrite <- E. apply fp_eqv_app;assumption.
Qed.
Print Assumptions cm_piece_append.
Print Assumptions fp_eqv_cm_app.
