From Coq Require Import ZArith List Lia.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Export FloatLib.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Local Open Scope Z_scope.
Definition cvt_int (x z : Z) : Z :=
  s16 (u16 (s8 (u8 x) - s8 z)).
Definition cvt_lane (x z : Z) (scale : fp32) : fp32 :=
  of32 (rv_fmul
    (bits32 (Binary.binary_normalize 24 128 eq_refl eq_refl BinarySingleNaN.mode_NE (cvt_int x z) 0 false))
    (bits32 scale)).
Definition cvt_values (n : Z) (X : list Z) (zp : Z) (sc : fp32) : list fp32 :=
  vgen n (fun j => cvt_lane (Znth j X 0) zp sc).
Lemma cvt_values_length : forall n X zp sc, 0 <= n ->
  Zlength (cvt_values n X zp sc) = n.
Proof. intros; apply Zlength_vgen; assumption. Qed.
Print Assumptions cvt_values_length.
