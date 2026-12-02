(* Complete the reused W14 decoding helpers without assuming their missing
   numeric-order result. No C-body theorem is asserted here. *)
From Coq Require Import ZArith Bool Lia SpecFloat.
From SimpleC.SL Require Import FloatLib.
From Flocq Require Import IEEE754.Bits IEEE754.Binary.
From VektoRvv Require Import RvvModel RvvNan.
From C03Bridge Require Import FloatOrder.
Local Open Scope Z_scope.

Definition fields_sf (s : bool) (e m : Z) :=
  if e =? 0 then if m =? 0 then S754_zero s
                else S754_finite s (Z.to_pos m) (-149)
  else if e =? 255 then if m =? 0 then S754_infinity s else S754_nan
  else S754_finite s (Z.to_pos (m+8388608)) (e-150).

Lemma decode_fields : forall s e m,
  0 <= s <= 1 -> 0 <= e < 256 -> 0 <= m < 8388608 ->
  Binary.B2SF 24 128 (of32 (s*2147483648+e*8388608+m)) = fields_sf (s =? 1) e m.
Proof.
  intros s e m Hs He Hm.
  destruct (Z.eqb_spec e 0) as [E0|E0].
  - destruct (Z.eqb_spec m 0) as [M0|M0].
    + rewrite (of32_zero s e m Hs He Hm E0 M0).
      unfold fields_sf. subst e m. reflexivity.
    + destruct (of32_sub s e m Hs He Hm E0 ltac:(lia)) as [H E].
      rewrite E. unfold fields_sf. subst e. cbn.
      destruct (Z.eqb_spec m 0); [lia|reflexivity].
  - destruct (Z.eqb_spec e 255) as [E255|E255].
    + destruct (Z.eqb_spec m 0) as [M0|M0].
      * rewrite (of32_inf s e m Hs He Hm E255 M0).
        unfold fields_sf. subst e m. reflexivity.
      * unfold of32, fp32_of_bits, Bits.b32_of_bits, Bits.binary_float_of_bits.
        rewrite Binary.B2SF_FF2B, (aux_eq s e m Hs He Hm).
        unfold fields_sf. subst e. cbn.
        destruct m; [lia|reflexivity|lia].
    + destruct (of32_norm s e m Hs He Hm ltac:(lia)) as [H E].
      rewrite E. unfold fields_sf.
      destruct (Z.eqb_spec e 0); [lia|].
      destruct (Z.eqb_spec e 255); [lia|].
      cbn [Binary.B2SF]. f_equal; lia.
Qed.

Lemma finite_order_fields : forall e1 m1 e2 m2,
  0 <= e1 < 255 -> 0 <= e2 < 255 ->
  0 <= m1 < 8388608 -> 0 <= m2 < 8388608 ->
  (match Z.compare (if e1 =? 0 then -149 else e1-150)
                   (if e2 =? 0 then -149 else e2-150) with
   | Eq => Z.compare (if e1 =? 0 then m1 else m1+8388608)
                     (if e2 =? 0 then m2 else m2+8388608)
   | Lt => Lt | Gt => Gt end) =
  Z.compare (e1*8388608+m1) (e2*8388608+m2).
Proof.
  intros e1 m1 e2 m2 He1 He2 Hm1 Hm2.
  destruct (Z.eqb_spec e1 0); destruct (Z.eqb_spec e2 0);
  repeat match goal with |- context[Z.compare ?a ?b] =>
    destruct (Z.compare_spec a b) end; try reflexivity; lia.
Qed.

Lemma compare_fields : forall s1 e1 m1 s2 e2 m2,
  0 <= e1 < 256 -> 0 <= e2 < 256 ->
  0 <= m1 < 8388608 -> 0 <= m2 < 8388608 ->
  (e1 = 255 -> m1 = 0) -> (e2 = 255 -> m2 = 0) ->
  SFcompare (fields_sf s1 e1 m1) (fields_sf s2 e2 m2) =
  Some (Z.compare (if s1 then -(e1*8388608+m1) else e1*8388608+m1)
                  (if s2 then -(e2*8388608+m2) else e2*8388608+m2)).
Proof.
  intros s1 e1 m1 s2 e2 m2 He1 He2 Hm1 Hm2 N1 N2.
  unfold fields_sf.
  destruct (Z.eqb_spec e1 0); destruct (Z.eqb_spec e1 255);
  destruct (Z.eqb_spec m1 0); destruct (Z.eqb_spec e2 0);
  destruct (Z.eqb_spec e2 255); destruct (Z.eqb_spec m2 0);
  try (exfalso; intuition lia).
  all: destruct s1, s2; cbn [SFcompare];
    repeat rewrite Pos2Z.inj_compare;
    repeat rewrite Z2Pos.id by lia;
    repeat match goal with |- context[Z.compare ?a ?b] =>
      destruct (Z.compare_spec a b) end;
    try reflexivity; try (f_equal; f_equal; lia); try lia.
Qed.

Theorem bcompare_bits : forall a b,
  0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
  isnan32 a = false -> isnan32 b = false ->
  Binary.Bcompare 24 128 (of32 a) (of32 b) = Some (Z.compare (sv a) (sv b)).
Proof.
  intros a b Ha Hb Na Nb.
  destruct (decomp a Ha) as [s1 [e1 [m1 [Hs1 [He1 [Hm1 A]]]]]].
  destruct (decomp b Hb) as [s2 [e2 [m2 [Hs2 [He2 [Hm2 B]]]]]].
  subst a b.
  unfold isnan32 in Na,Nb.
  rewrite (f_u31 s1 e1 m1 Hs1 He1 Hm1) in Na.
  rewrite (f_u31 s2 e2 m2 Hs2 He2 Hm2) in Nb.
  apply Z.ltb_ge in Na. apply Z.ltb_ge in Nb.
  assert (N1 : e1=255 -> m1=0) by lia.
  assert (N2 : e2=255 -> m2=0) by lia.
  unfold Binary.Bcompare, BinarySingleNaN.Bcompare.
  rewrite !Binary.B2SF_B2BSN.
  rewrite (decode_fields s1 e1 m1 Hs1 He1 Hm1), (decode_fields s2 e2 m2 Hs2 He2 Hm2).
  rewrite (compare_fields (s1 =? 1) e1 m1 (s2 =? 1) e2 m2 He1 He2 Hm1 Hm2 N1 N2).
  unfold sv, sg, u31.
  rewrite (f_sg s1 e1 m1 Hs1 He1 Hm1), (f_sg s2 e2 m2 Hs2 He2 Hm2).
  rewrite (f_u31 s1 e1 m1 Hs1 He1 Hm1), (f_u31 s2 e2 m2 Hs2 He2 Hm2).
  reflexivity.
Qed.

Print Assumptions decode_fields.
Print Assumptions finite_order_fields.
Print Assumptions compare_fields.
Print Assumptions bcompare_bits.
