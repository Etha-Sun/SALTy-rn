(* Explicit-form reductions of the list-valued contract functions of contracts/AvxLists.v on vectors given as av_v2 / av_v4 word lists.
   Every lemma is a closed computation (reflexivity); they only let a verification condition be rewritten word by word. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From AvxL Require Import AvxModel AvxLists.
Import ListNotations.
Open Scope Z_scope.

Lemma av_v4_eq : forall a b c d, av_v4 a b c d = [a; b; c; d].
Proof. reflexivity. Qed.
Lemma av_v2_eq : forall a b, av_v2 a b = [a; b].
Proof. reflexivity. Qed.

Lemma shuf256_v4 : forall a b c d x0 x1 x2 x3,
  av_shuf256_l (av_v4 a b c d) (av_v4 x0 x1 x2 x3) =
  av_v4 (av_pshufb a b x0) (av_pshufb a b x1) (av_pshufb c d x2) (av_pshufb c d x3).
Proof. reflexivity. Qed.
Lemma xor_v4 : forall a b c d e f g h,
  av_xor_l (av_v4 a b c d) (av_v4 e f g h) = av_v4 (av_xor a e) (av_xor b f) (av_xor c g) (av_xor d h).
Proof. reflexivity. Qed.
Lemma sub8_v4 : forall a b c d e f g h,
  av_sub8_l (av_v4 a b c d) (av_v4 e f g h) = av_v4 (av_sub8 a e) (av_sub8 b f) (av_sub8 c g) (av_sub8 d h).
Proof. reflexivity. Qed.
Lemma subs8_v4 : forall a b c d e f g h,
  av_subs8_l (av_v4 a b c d) (av_v4 e f g h) = av_v4 (av_subs8 a e) (av_subs8 b f) (av_subs8 c g) (av_subs8 d h).
Proof. reflexivity. Qed.

Lemma shuf128_v2 : forall a b x0 x1,
  av_shuf128_l (av_v2 a b) (av_v2 x0 x1) = av_v2 (av_pshufb a b x0) (av_pshufb a b x1).
Proof. reflexivity. Qed.
Lemma xor_v2 : forall a b e f, av_xor_l (av_v2 a b) (av_v2 e f) = av_v2 (av_xor a e) (av_xor b f).
Proof. reflexivity. Qed.
Lemma sub8_v2 : forall a b e f, av_sub8_l (av_v2 a b) (av_v2 e f) = av_v2 (av_sub8 a e) (av_sub8 b f).
Proof. reflexivity. Qed.
Lemma subs8_v2 : forall a b e f, av_subs8_l (av_v2 a b) (av_v2 e f) = av_v2 (av_subs8 a e) (av_subs8 b f).
Proof. reflexivity. Qed.
Lemma unpackhi_v2 : forall a b e f, av_unpackhi_l (av_v2 a b) (av_v2 e f) = av_v2 b f.
Proof. reflexivity. Qed.
Lemma srli64_v2 : forall a b n, av_srli64_l (av_v2 a b) n = av_v2 (av_srli64 a n) (av_srli64 b n).
Proof. reflexivity. Qed.
Lemma srli32_v2 : forall a b n, av_srli32_l (av_v2 a b) n = av_v2 (av_srli32x2 a n) (av_srli32x2 b n).
Proof. reflexivity. Qed.

Lemma bcast_v2 : forall a b, av_bcast_l (av_v2 a b) = av_v4 a b a b.
Proof. reflexivity. Qed.
Lemma cast_v4 : forall a b c d, av_cast_l (av_v4 a b c d) = av_v2 a b.
Proof. reflexivity. Qed.
Lemma load32_v4 : forall L, av_load32_l L = av_v4 (av_ldw L 0) (av_ldw L 8) (av_ldw L 16) (av_ldw L 24).
Proof. reflexivity. Qed.
Lemma load16_v2 : forall L, av_load16_l L = av_v2 (av_ldw L 0) (av_ldw L 8).
Proof. reflexivity. Qed.
Lemma set1_v4 : forall v, av_set1_l v = av_v4 (av_set1_8 v) (av_set1_8 v) (av_set1_8 v) (av_set1_8 v).
Proof. reflexivity. Qed.
Lemma wbytes_v4 : forall a b c d, av_wbytes (av_v4 a b c d) = av_w4 a b c d.
Proof. reflexivity. Qed.
Lemma wbytes_v2 : forall a b, av_wbytes (av_v2 a b) = av_w2 a b.
Proof. reflexivity. Qed.
Lemma storel_v2 : forall a b, av_storel_l (av_v2 a b) = av_bytes a.
Proof. reflexivity. Qed.
Lemma Znth_v2_0 : forall a b, Znth 0 (av_v2 a b) 0 = a.
Proof. reflexivity. Qed.
Lemma Znth_v2_1 : forall a b, Znth 1 (av_v2 a b) 0 = b.
Proof. reflexivity. Qed.

Create HintDb avxv.
Hint Rewrite shuf256_v4 xor_v4 sub8_v4 subs8_v4 shuf128_v2 xor_v2 sub8_v2 subs8_v2 unpackhi_v2 srli64_v2 srli32_v2
  bcast_v2 cast_v4 load32_v4 load16_v2 set1_v4 wbytes_v4 wbytes_v2 storel_v2 Znth_v2_0 Znth_v2_1 : avxv.
