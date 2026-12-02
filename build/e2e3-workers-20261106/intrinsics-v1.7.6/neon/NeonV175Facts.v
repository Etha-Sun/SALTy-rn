From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib.
Local Open Scope Z_scope.
Lemma len_vreinterpretq_u16_s16 : forall X,
  Zlength (n_vreinterpretq_u16_s16 X) = 8.
Proof. intros. unfold n_vreinterpretq_u16_s16, map1, ngen.
  rewrite Zlength_correct, length_map, Zseq_length. reflexivity. Qed.
Lemma reinterpretq_u16_s16_same_bits_model : forall X,
  n_vreinterpretq_u16_s16 X = n_vreinterpretq_s16_u16 X.
Proof. reflexivity. Qed.
