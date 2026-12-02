From Coq Require Import ZArith Bool Lia SpecFloat.
From SimpleC.SL Require Import FloatLib.
From Flocq Require Import IEEE754.Bits IEEE754.Binary.
From ArgmaxPool Require Import FloatOrder.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
Module N := NeonLib.NeonLib.
Module R := VektoRvv.RvvModel.
Local Open Scope Z_scope.

Definition f_m (e m : Z) := if e =? 0 then m else m+8388608.
Definition f_e (e : Z) := if e =? 0 then -149 else e-150.
Definition rank (e m : Z) := e*8388608+m.
Definition lex_f (e1 m1 e2 m2 : Z) :=
 match Z.compare (f_e e1) (f_e e2) with
 | Eq => Z.compare (f_m e1 m1) (f_m e2 m2)
 | c => c
 end.
Ltac split_comparisons :=
 repeat match goal with |- context [Z.compare ?a ?b] => destruct (Z.compare_spec a b) end.
Lemma finite_encoded_order : forall e1 m1 e2 m2,
 0 <= e1 < 255 -> 0 <= e2 < 255 ->
 0 <= m1 < 8388608 -> 0 <= m2 < 8388608 ->
 lex_f e1 m1 e2 m2 = Z.compare (rank e1 m1) (rank e2 m2).
Proof.
 intros e1 m1 e2 m2 H1 H2 H3 H4. unfold lex_f,f_e,f_m,rank.
 destruct (Z.eqb_spec e1 0); destruct (Z.eqb_spec e2 0);
 cbv beta iota zeta; split_comparisons; try reflexivity; lia.
Qed.
Lemma rank_positive : forall e m,
 0 <= e < 255 -> 0 <= m < 8388608 -> 0 < f_m e m -> 0 < rank e m.
Proof. intros; unfold f_m in *; unfold rank; destruct (Z.eqb_spec e 0); lia. Qed.

Lemma sf_finite_lex : forall s1 s2 m1 m2 e1 e2,
 SFcompare (S754_finite s1 m1 e1) (S754_finite s2 m2 e2) =
 Some (if Bool.eqb s1 s2 then
   (if s1 then CompOpp (match Z.compare e1 e2 with Eq => Z.compare (Z.pos m1) (Z.pos m2) | c => c end)
          else match Z.compare e1 e2 with Eq => Z.compare (Z.pos m1) (Z.pos m2) | c => c end)
   else if s1 then Lt else Gt).
Proof. intros; destruct s1,s2; unfold SFcompare; destruct (Z.compare e1 e2); reflexivity. Qed.
Lemma sf_finite_encoded_order : forall s1 s2 e1 m1 e2 m2,
 0 <= e1 < 255 -> 0 <= e2 < 255 -> 0 <= m1 < 8388608 -> 0 <= m2 < 8388608 ->
 0 < f_m e1 m1 -> 0 < f_m e2 m2 ->
 SFcompare (S754_finite s1 (Z.to_pos (f_m e1 m1)) (f_e e1))
           (S754_finite s2 (Z.to_pos (f_m e2 m2)) (f_e e2)) =
 Some (Z.compare (if s1 then -rank e1 m1 else rank e1 m1)
                 (if s2 then -rank e2 m2 else rank e2 m2)).
Proof.
 intros s1 s2 e1 m1 e2 m2 H1 H2 H3 H4 HM1 HM2.
 rewrite sf_finite_lex. rewrite !Z2Pos.id by lia.
 change (Some (if Bool.eqb s1 s2 then (if s1 then CompOpp (lex_f e1 m1 e2 m2) else lex_f e1 m1 e2 m2)
 else if s1 then Lt else Gt) = Some (Z.compare (if s1 then -rank e1 m1 else rank e1 m1) (if s2 then -rank e2 m2 else rank e2 m2))).
 rewrite finite_encoded_order by assumption.
 pose proof (rank_positive e1 m1 H1 H3 HM1).
 pose proof (rank_positive e2 m2 H2 H4 HM2).
 destruct s1,s2; cbv beta iota zeta; f_equal; split_comparisons; cbn [CompOpp]; try reflexivity; lia.
Qed.
Definition shape (s : bool) (e m : Z) : spec_float :=
 if e =? 255 then (if m =? 0 then S754_infinity s else S754_nan)
 else if (e =? 0) && (m =? 0) then S754_zero s
 else S754_finite s (Z.to_pos (f_m e m)) (f_e e).
Definition nan_part (e m : Z) : bool := (e =? 255) && negb (m =? 0).
Definition signed_rank (s : bool) (e m : Z) := if s then -rank e m else rank e m.

Lemma erased_of32 : forall z,
 Binary.B2SF 24 128 (R.of32 z) = FF2SF (Bits.binary_float_of_bits_aux 23 8 z).
Proof.
 intros z. rewrite <- Binary.FF2SF_B2FF.
 unfold R.of32, fp32_of_bits, Bits.b32_of_bits, Bits.binary_float_of_bits.
 rewrite Binary.B2FF_FF2B. reflexivity.
Qed.
Lemma Zeq_eqb : forall a b, Zeq_bool a b = Z.eqb a b.
Proof. intros a b; destruct (Zeq_bool a b) eqn:H; destruct (Z.eqb_spec a b); try reflexivity; [apply Zeq_bool_eq in H | apply Zeq_bool_neq in H]; contradiction. Qed.
Lemma shape_decode : forall s e m,
 0 <= s <= 1 -> 0 <= e < 256 -> 0 <= m < 8388608 ->
 Binary.B2SF 24 128 (R.of32 (s*2147483648+e*8388608+m)) = shape (s =? 1) e m.
Proof.
 intros s e m Hs He Hm. rewrite erased_of32, (aux_eq s e m Hs He Hm).
 unfold shape, f_m, f_e.
 rewrite !Zeq_eqb.
 replace (e + -149 - 1) with (e-150) by lia.
 destruct (Z.eqb_spec e 255); destruct (Z.eqb_spec e 0); destruct (Z.eqb_spec m 0);
 cbv beta iota zeta; try subst e; try subst m; try lia;
 try reflexivity; try (destruct m; try lia; reflexivity).
 all: try (destruct (m+8388608) eqn:E; try lia; reflexivity).
Qed.

Lemma shape_compare : forall s1 s2 e1 m1 e2 m2,
 0 <= e1 < 256 -> 0 <= e2 < 256 ->
 0 <= m1 < 8388608 -> 0 <= m2 < 8388608 ->
 SFcompare (shape s1 e1 m1) (shape s2 e2 m2) =
 if nan_part e1 m1 || nan_part e2 m2 then None
 else Some (Z.compare (signed_rank s1 e1 m1) (signed_rank s2 e2 m2)).
Proof.
 intros s1 s2 e1 m1 e2 m2 H1 H2 H3 H4.
 unfold shape, nan_part.
 destruct (Z.eqb_spec e1 255) as [E1|E1];
 destruct (Z.eqb_spec e2 255) as [E2|E2];
 destruct (Z.eqb_spec e1 0) as [F1|F1];
 destruct (Z.eqb_spec e2 0) as [F2|F2];
 destruct (Z.eqb_spec m1 0) as [M1|M1];
 destruct (Z.eqb_spec m2 0) as [M2|M2];
 cbn [andb negb orb]; try lia; try reflexivity.
 all: try (rewrite sf_finite_encoded_order by (unfold f_m; destruct (Z.eqb_spec e1 0); destruct (Z.eqb_spec e2 0); lia); reflexivity).
 all: unfold signed_rank,rank; destruct s1,s2; cbn [SFcompare CompOpp];
      split_comparisons; try reflexivity; lia.
Qed.

Lemma nan_encoded : forall s e m,
 0 <= s <= 1 -> 0 <= e < 256 -> 0 <= m < 8388608 ->
 N.isnan (s*2147483648+e*8388608+m) = nan_part e m.
Proof. intros. unfold N.isnan,N.fexp,N.fman,nan_part. rewrite f_ex,f_mx by assumption. reflexivity. Qed.
Lemma key_encoded : forall s e m,
 0 <= s <= 1 -> 0 <= e < 256 -> 0 <= m < 8388608 ->
 N.fkey (s*2147483648+e*8388608+m) = signed_rank (s =? 1) e m.
Proof.
 intros s e m Hs He Hm. unfold N.fkey,N.fsgn.
 rewrite f_sg by assumption. rewrite f_u31 by assumption.
 unfold signed_rank,rank. destruct (Z.eqb_spec s 1); cbv beta iota zeta; lia.
Qed.
Theorem shared_compare_bits : forall a b,
 0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
 Binary.Bcompare 24 128 (R.of32 a) (R.of32 b) =
 if N.isnan a || N.isnan b then None else Some (Z.compare (N.fkey a) (N.fkey b)).
Proof.
 intros a b Ha Hb.
 destruct (decomp a Ha) as (sa&ea&ma&Hsa&Hea&Hma&->).
 destruct (decomp b Hb) as (sb&eb&mb&Hsb&Heb&Hmb&->).
 rewrite !nan_encoded,!key_encoded by assumption.
 unfold Binary.Bcompare, BinarySingleNaN.Bcompare.
 rewrite !Binary.B2SF_B2BSN.
 rewrite !shape_decode by assumption.
 apply shape_compare; assumption.
Qed.
Theorem shared_gt_bits : forall a b,
 0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
 N.nl_fcgt a b = 4294967295 * R.rv_fgt a b.
Proof.
 intros a b Ha Hb. unfold N.nl_fcgt,R.rv_fgt,R.rv_flt.
 rewrite shared_compare_bits by assumption. rewrite Bool.orb_comm.
 destruct (N.isnan b || N.isnan a); [reflexivity|].
 destruct (Z.compare_spec (N.fkey b) (N.fkey a));
 destruct (Z.ltb_spec (N.fkey b) (N.fkey a)); try lia; reflexivity.
Qed.
