From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib.
Local Open Scope Z_scope.
Lemma len_vpadalq_s8 : forall A B, Zlength (n_vpadalq_s8 A B) = 8.
Proof. intros. unfold n_vpadalq_s8, map2, ngen. rewrite Zlength_correct, length_map, Zseq_length. reflexivity. Qed.
Lemma len_vpadalq_s16 : forall A B, Zlength (n_vpadalq_s16 A B) = 4.
Proof. intros. unfold n_vpadalq_s16, map2, ngen. rewrite Zlength_correct, length_map, Zseq_length. reflexivity. Qed.
Lemma len_vmulq_s8 : forall A B, Zlength (n_vmulq_s8 A B) = 16.
Proof. intros. unfold n_vmulq_s8, map2, ngen. rewrite Zlength_correct, length_map, Zseq_length. reflexivity. Qed.
Lemma len_vpadalq_u8 : forall A B, Zlength (n_vpadalq_u8 A B) = 8.
Proof. intros. unfold n_vpadalq_u8, map2, ngen. rewrite Zlength_correct, length_map, Zseq_length. reflexivity. Qed.
Lemma len_vpadalq_u16 : forall A B, Zlength (n_vpadalq_u16 A B) = 4.
Proof. intros. unfold n_vpadalq_u16, map2, ngen. rewrite Zlength_correct, length_map, Zseq_length. reflexivity. Qed.
Lemma len_vmulq_u8 : forall A B, Zlength (n_vmulq_u8 A B) = 16.
Proof. intros. unfold n_vmulq_u8, map2, ngen. rewrite Zlength_correct, length_map, Zseq_length. reflexivity. Qed.
