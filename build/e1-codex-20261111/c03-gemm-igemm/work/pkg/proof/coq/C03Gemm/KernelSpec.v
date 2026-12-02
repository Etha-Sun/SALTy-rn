From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From C03Gemm Require Export GemmModel RowsHeap PackedHeap.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
(* Write locations are bytes, including every byte of a binary32 cell. *)
Definition output_byte (cm cn r col b:Z) := r*cm+(col/8)*cn+4*(col mod 8)+b.
Definition rows_disjoint (mr n cm cn:Z) : Prop :=
  forall r s i j b d,
    0<=r<mr -> 0<=s<mr -> r<>s -> 0<=i<n -> 0<=j<n ->
    0<=b<4 -> 0<=d<4 -> output_byte cm cn r i b<>output_byte cm cn s j d.
Definition cn_aligned (n cn:Z) : Prop := n>16 -> cn mod 4=0.
Definition output_done (mr c cm n k:Z) (A:list (list fp32)) (W:list fp32)
  (lo hi:fp32) : Assertion :=
  EX Y, (“ rows_ok mr n k A W Y lo hi ”) && input_rows mr c cm n Y.
Theorem output_byte_nr8 : forall cm r col b,
  0<=col -> output_byte cm 32 r col b=r*cm+4*col+b.
Proof.
  intros. unfold output_byte. pose proof (Z.div_mod col 8 ltac:(lia)). nia.
Qed.
Theorem setup_rows_disjoint : forall mr n cm,
  0<n -> 4*n<=cm -> rows_disjoint mr n cm 32.
Proof.
  unfold rows_disjoint. intros mr n cm Hn Hcm r s i j b d Hr Hs Hrs Hi Hj Hb Hd.
  rewrite !output_byte_nr8 by lia. intro E.
  destruct (Z.lt_trichotomy r s) as [H|[H|H]]; try contradiction; nia.
Qed.
Set Printing All.
Print Assumptions output_byte_nr8.
Print Assumptions setup_rows_disjoint.
