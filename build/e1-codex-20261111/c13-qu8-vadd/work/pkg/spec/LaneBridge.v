From Coq Require Import ZArith List Lia.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From C13 Require Import Quantized.
Module N := NeonLib.NeonLib.
Module NF := NeonLib.NeonLibFacts.
Module R := VektoRvv.RvvModel.
Local Open Scope Z_scope.

Lemma signed16_reading_agrees : forall x, 0<=x<65536 -> R.s16 x=N.s16 x.
Proof. intros. unfold R.s16,N.s16. rewrite Z.mod_small by lia. reflexivity. Qed.
Lemma signed32_reading_agrees : forall x, 0<=x<4294967296 -> R.s32 x=N.s32 x.
Proof. intros. unfold R.s32,N.s32. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma signed_clip_agrees : forall x rm, 0<=x<4294967296 ->
  R.rv_clip32_16 x 0 rm=N.nl_qmovn_s32 x.
Proof.
 intros. unfold R.rv_clip32_16. change (R.u16 (R.clampZ (-32768) 32767 (R.s32 x)) = N.nl_qmovn_s32 x).
 rewrite signed32_reading_agrees by lia.
 unfold N.nl_qmovn_s32,R.u16,N.w16,R.clampZ,N.sat.
 rewrite (Z.min_comm 32767). reflexivity.
Qed.

Lemma signed_add_agrees : forall x oz, 0<=x<65536 -> 0<=oz<65536 ->
  R.u16 (R.clampZ (-32768) 32767 (R.s16 x+R.s16 oz))=N.nl_qadd_s16 x oz.
Proof.
 intros. rewrite !signed16_reading_agrees by lia.
 unfold N.nl_qadd_s16,R.u16,N.w16,R.clampZ,N.sat.
 rewrite (Z.min_comm 32767). reflexivity.
Qed.

Lemma unsigned_finish_agrees : forall x rm, 0<=x<65536 ->
 R.rv_clipu16_8 (R.u16 (Z.max (R.s16 x) 0)) 0 rm=N.sat 0 255 (N.s16 x).
Proof.
 intros x rm H. rewrite signed16_reading_agrees by lia.
 pose proof (NF.s16_range x H).
 set (y:=Z.max (N.s16 x) 0).
 assert (0<=y<65536) by (unfold y; lia).
 unfold R.rv_clipu16_8.
 change (R.u8 (R.clampZ 0 255 (R.u16 (R.u16 y))) = N.sat 0 255 (N.s16 x)).
 unfold R.u16. rewrite (Z.mod_small y 65536) by lia.
 rewrite (Z.mod_small y 65536) by lia.
 unfold R.u8,R.clampZ,N.sat.
 rewrite Z.mod_small by lia. unfold y. lia.
Qed.

Print Assumptions signed16_reading_agrees.
Print Assumptions signed32_reading_agrees.
Print Assumptions signed_clip_agrees.
Print Assumptions signed_add_agrees.
Print Assumptions unsigned_finish_agrees.
