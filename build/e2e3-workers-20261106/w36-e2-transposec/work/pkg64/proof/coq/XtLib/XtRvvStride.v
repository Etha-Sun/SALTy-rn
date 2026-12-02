(* Facts about the RVV stride model used by the x16 unit proofs. *)
From Coq Require Import ZArith List Lia Bool.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.

Lemma xt_dec_stride : forall IS BH vl, 0 <= IS -> 1 <= BH -> 1 <= vl -> vl <= BH -> (BH - 1) * IS <= 9223372036854775807 ->
  (vl - 1) * rv_decode_ustride IS = (vl - 1) * IS.
Proof.
  intros IS BH vl H0 H1 H2 H3 H4.
  destruct (Z.eq_dec vl 1) as [E | E]; [subst; lia |].
  assert (HIS : IS <= 9223372036854775807) by nia.
  unfold rv_decode_ustride. rewrite Z.mod_small by lia.
  destruct (Z.ltb_spec IS 9223372036854775808) as [H | H]; [reflexivity | lia].
Qed.

Lemma xt_rv_stride_last : forall vl s, 1 <= vl -> rv_stride_last vl s = (vl - 1) * s.
Proof. intros. unfold rv_stride_last. rewrite Z.max_r by lia. reflexivity. Qed.

Lemma xt_rv_widthE : forall E nf vl, 1 <= vl -> rv_stride_widthE E nf vl = E * nf.
Proof. intros. unfold rv_stride_widthE. rewrite Z.min_l by lia. lia. Qed.

Lemma xt_mono_mul : forall a b s, 0 <= s -> a <= b -> a * s <= b * s.
Proof. intros. apply Z.mul_le_mono_nonneg_r; lia. Qed.

Require Import XtLib.XtBaseE.
Lemma xt_last16_ge : forall E bw, 0 <= bw -> 1 <= E -> E * bw <= xt_last16 E bw.
Proof.
  intros E bw H H1. unfold xt_last16.
  pose proof (Z.div_mod (E * bw + 15) 16 ltac:(lia)). pose proof (Z.mod_pos_bound (E * bw + 15) 16 ltac:(lia)). lia.
Qed.
