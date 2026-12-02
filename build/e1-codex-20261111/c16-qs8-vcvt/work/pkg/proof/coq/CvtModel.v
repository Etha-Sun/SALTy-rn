From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts NeonLibLengths.
From VektoRvv Require Import RvvModel.
Require Import QuantizedModel.
Import ListNotations.
Local Open Scope Z_scope.

Definition cvt_bits (izp m ozp x : Z) : Z :=
  NeonLib.nl_qmovn_s16
    (NeonLib.nl_qadd_s16
      (NeonLib.w16 (NeonLib.sat (-32768) 32767
        ((NeonLib.s16 (NeonLib.w16 (NeonLib.w16 (izp-x)*128)) *
          NeonLib.s16 (NeonLib.w16 (-m)) + 16384) / 32768)))
      (NeonLib.w16 ozp)).
Definition cvt_byte (izp m ozp x : Z) : Z := NeonLib.s8 (cvt_bits izp m ozp x).
Definition cvt_values (izp m ozp : Z) (A : list Z) := map (cvt_byte izp m ozp) A.
Definition cvt_domain (izp m ozp : Z) : Prop :=
  -128 <= izp <= 127 /\ 1 <= m <= 32768 /\ -128 <= ozp <= 127.
Definition cvt_input (A : list Z) : Prop := Forall (fun x => -128<=x<=127) A.

Definition rvv_fixed_values (vl : Z) (X : list Z) (izp m ozp : Z) : list Z :=
  rv_vnclip_16_8_general_list vl
    (rv_vsadd16_list vl
      (rv_vsmul16_vx_list vl
        (rv_vsll16_list vl
          (rv_vrsub16_list vl (rv_vwsub8_16_list vl X izp) 0) 7)
        (-m) 0) ozp) 0 2.

Lemma cvt_values_length : forall izp m ozp A,
  Zlength (cvt_values izp m ozp A) = Zlength A.
Proof. intros. unfold cvt_values. rewrite !Zlength_correct, length_map. reflexivity. Qed.
Lemma cvt_values_app : forall izp m ozp A B,
  cvt_values izp m ozp (A++B) = cvt_values izp m ozp A ++ cvt_values izp m ozp B.
Proof. intros. apply map_app. Qed.
