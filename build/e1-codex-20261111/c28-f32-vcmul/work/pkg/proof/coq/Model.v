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
(* C-017b: every input, product and final arithmetic result is non-NaN. *)
Definition cm_ok (n:Z) (X Y:list fp32) : Prop :=
 Zlength X = 2*n+3 /\ Zlength Y = 2*n+3 /\
 forall j, 0<=j<n ->
 let ar:=Znth j X (of32 0) in let ai:=Znth(n+j) X (of32 0) in
 let br:=Znth j Y (of32 0) in let bi:=Znth(n+j) Y (of32 0) in
 Forall (fun x => isnan (bits32 x)=false)
 [ar;ai;br;bi;fp32_mul ar br;fp32_mul ai bi;fp32_mul ar bi;fp32_mul ai br;
 fp32_sub (fp32_mul ar br) (fp32_mul ai bi);
 fp32_add (fp32_mul ar bi) (fp32_mul ai br)].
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
Print Assumptions cm_piece_append.
