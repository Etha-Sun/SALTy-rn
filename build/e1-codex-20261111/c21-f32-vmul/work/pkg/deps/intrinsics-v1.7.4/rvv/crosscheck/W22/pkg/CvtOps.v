(* Float -> integer conversion used by both lane vocabularies (NEON vcvtnq_s32_f32, RVV vfcvt.x.f.v under frm = RNE).
   f2z_rne is a computable round-to-nearest-even of a finite binary32 (0 for NaN / infinities);
   f2z_rne_correct ties it to Flocq's ZnearestE of the real value, which is what the bridge proofs reason about. *)
From Coq Require Import ZArith Reals Lia Psatz Bool.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary.
From SimpleC.SL Require Import FloatLib.
Local Open Scope Z_scope.

Definition rne_zdiv (z d : Z) : Z :=
  let q := z / d in
  let r := z mod d in
  match Z.compare (2 * r) d with
  | Lt => q
  | Gt => q + 1
  | Eq => if Z.even q then q else q + 1
  end.

Definition f2z_rne (x : fp32) : Z :=
  match x with
  | Binary.B754_finite _ _ s m e _ =>
      let zn := cond_Zopp s (Zpos m) in
      match e with
      | Z0 => zn
      | Zpos k => zn * Z.pow_pos 2 k
      | Zneg k => rne_zdiv zn (Z.pow_pos 2 k)
      end
  | _ => 0
  end.

Lemma znearestE_div : forall z d, 0 < d -> ZnearestE (IZR z * / IZR d)%R = rne_zdiv z d.
Proof.
  intros z d Hd.
  set (q := z / d). set (r := z mod d).
  assert (Hzr : z = d * q + r) by (unfold q, r; apply Z.div_mod; lia).
  assert (Hr : 0 <= r < d) by (unfold r; apply Z.mod_pos_bound; lia).
  set (D := IZR d). set (R := IZR r).
  assert (HD : (0 < D)%R) by (apply IZR_lt; lia).
  assert (HR0 : (0 <= R)%R) by (apply IZR_le; lia).
  assert (HRD : (R < D)%R) by (apply IZR_lt; lia).
  set (t := (R * / D)%R).
  assert (HtD : (t * D = R)%R) by (unfold t; field; lra).
  assert (Ht0 : (0 <= t)%R) by (unfold t; apply Rmult_le_pos; [exact HR0 | apply Rlt_le, Rinv_0_lt_compat; exact HD]).
  assert (Ht1 : (t < 1)%R) by nra.
  assert (Hx : (IZR z * / D = IZR q + t)%R).
  { rewrite Hzr at 1. rewrite plus_IZR, mult_IZR. fold D. fold R. unfold t. field. lra. }
  rewrite Hx.
  assert (Hq1 : (IZR (q + 1) = IZR q + 1)%R) by (rewrite plus_IZR; reflexivity).
  assert (Hfl : Zfloor (IZR q + t) = q).
  { apply Zfloor_imp. rewrite plus_IZR. simpl. lra. }
  unfold ZnearestE, Znearest. rewrite Hfl.
  replace (IZR q + t - IZR q)%R with t by ring.
  unfold rne_zdiv. fold q. fold r.
  destruct (Z.compare_spec (2 * r) d) as [Heq | Hlt | Hgt].
  - assert (Ht : (t = / 2)%R).
    { assert (HD2 : (D = 2 * R)%R) by (unfold D, R; rewrite <- Heq; rewrite mult_IZR; replace (IZR 2) with 2%R by (simpl; ring); lra).
      assert (HRpos : (0 < R)%R) by lra.
      rewrite HD2 in HtD.
      assert (H0 : ((2 * t - 1) * R = 0)%R) by nra.
      destruct (Rmult_integral _ _ H0) as [H1 | H1]; lra. }
    rewrite Ht, Rcompare_Eq by reflexivity.
    assert (Hce : Zceil (IZR q + / 2)%R = q + 1).
    { apply Zceil_imp. replace (q + 1 - 1) with q by lia. rewrite Hq1. lra. }
    rewrite Hce.
    destruct (Z.even q); reflexivity.
  - assert (Ht : (t < / 2)%R).
    { assert (H2 : (IZR (2 * r) < IZR d)%R) by (apply IZR_lt; lia).
      rewrite mult_IZR in H2. replace (IZR 2) with 2%R in H2 by (simpl; ring). fold R D in H2. nra. }
    rewrite Rcompare_Lt by exact Ht. reflexivity.
  - assert (Ht : (/ 2 < t)%R).
    { assert (H2 : (IZR d < IZR (2 * r))%R) by (apply IZR_lt; lia).
      rewrite mult_IZR in H2. replace (IZR 2) with 2%R in H2 by (simpl; ring). fold R D in H2. nra. }
    rewrite Rcompare_Gt by exact Ht.
    apply Zceil_imp. replace (q + 1 - 1) with q by lia. rewrite Hq1. lra.
Qed.

Lemma f2z_rne_correct : forall x : fp32, Binary.is_finite _ _ x = true ->
  f2z_rne x = ZnearestE (Binary.B2R _ _ x).
Proof.
  intros x Hf.
  destruct x as [s | s | s pl Hpl | s m e He]; simpl in Hf; try discriminate.
  - simpl. symmetry. change 0%R with (IZR 0). apply (@Zrnd_IZR _ (valid_rnd_N _)).
  - unfold f2z_rne. cbv zeta. simpl Binary.B2R. unfold F2R. simpl Fnum. simpl Fexp.
    destruct e as [| k | k].
    + simpl bpow. rewrite Rmult_1_r. symmetry. apply (@Zrnd_IZR _ (valid_rnd_N _)).
    + simpl bpow. rewrite <- mult_IZR. symmetry. apply (@Zrnd_IZR _ (valid_rnd_N _)).
    + simpl bpow. apply eq_sym. apply znearestE_div. rewrite Z.pow_pos_fold; apply Z.pow_pos_nonneg; lia.
Qed.
