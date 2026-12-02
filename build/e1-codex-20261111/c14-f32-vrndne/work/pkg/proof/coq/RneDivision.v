From Coq Require Import Reals ZArith Lia Lra.
From Flocq.Core Require Import Core.
From VektoRvv Require Import RvvModel.
Open Scope R_scope.

(* Covers negative numerators too: Euclidean division uses a nonnegative remainder. *)
Theorem rne_zdiv_real : forall z d : Z, (0 < d)%Z ->
  rne_zdiv z d = ZnearestE (IZR z / IZR d).
Proof.
  intros z d Hd.
  set (q := (z / d)%Z).
  set (r := (z mod d)%Z).
  assert (Hr : (0 <= r < d)%Z) by (unfold r; apply Z.mod_pos_bound; lia).
  assert (Hdecomp : z = (d*q+r)%Z).
  { unfold q, r. apply Z.div_mod. lia. }
  assert (HdR : 0 < IZR d) by (apply IZR_lt; exact Hd).
  assert (HrR : 0 <= IZR r < IZR d).
  { split; [apply IZR_le | apply IZR_lt]; lia. }
  set (a := IZR r / IZR d).
  assert (Ha : a * IZR d = IZR r) by (unfold a; field; lra).
  assert (Har : 0 <= a < 1) by (split; nra).
  assert (Hz : IZR z / IZR d = IZR q + a).
  { rewrite Hdecomp, plus_IZR, mult_IZR. unfold a. field. lra. }
  assert (Hfloor : Zfloor (IZR q + a) = q).
  { apply Zfloor_imp. rewrite plus_IZR. split; lra. }
  assert (Hceil : (0 < r)%Z -> Zceil (IZR q + a) = (q+1)%Z).
  { intro Hrpos. apply Zceil_imp.
    replace (q+1-1)%Z with q by lia. rewrite plus_IZR.
    assert (Hrp : 0 < IZR r) by (apply IZR_lt; exact Hrpos).
    split; nra. }
  unfold rne_zdiv. fold q r. rewrite Hz. unfold Znearest. rewrite Hfloor.
  replace (IZR q + a - IZR q) with a by ring.
  destruct (Z.compare (2*r) d) eqn:E.
  - apply Z.compare_eq_iff in E.
    assert (HeR : 2 * IZR r = IZR d).
    { rewrite <- mult_IZR. exact (f_equal IZR E). }
    rewrite Rcompare_Eq by nra.
    rewrite Hceil by lia. destruct (Z.even q); reflexivity.
  - apply Z.compare_lt_iff in E.
    assert (HeR : 2 * IZR r < IZR d).
    { rewrite <- mult_IZR. apply IZR_lt. exact E. }
    rewrite Rcompare_Lt by nra. reflexivity.
  - apply Z.compare_gt_iff in E.
    assert (HeR : IZR d < 2 * IZR r).
    { rewrite <- mult_IZR. apply IZR_lt. exact E. }
    rewrite Rcompare_Gt by nra. rewrite Hceil by lia. reflexivity.
Qed.

Print Assumptions rne_zdiv_real.

Theorem finite_f2z_rne_real : forall x,
  Binary.is_finite 24 128 x = true ->
  f2z_rne x = ZnearestE (Binary.B2R 24 128 x).
Proof.
  intros x Hfinite.
  destruct x as [s | s | s pl Hp | s m e Hm]; try discriminate.
  - simpl. symmetry. exact (Zrnd_IZR ZnearestE 0).
  - unfold f2z_rne, Binary.B2R, F2R. simpl.
    destruct e as [|k|k].
    + rewrite Rmult_1_r. symmetry.
      exact (Zrnd_IZR ZnearestE (cond_Zopp s (Z.pos m))).
    + change (cond_Zopp s (Z.pos m) * Z.pow_pos 2 k =
        ZnearestE (IZR (cond_Zopp s (Z.pos m)) * IZR (Z.pow_pos 2 k)))%Z.
      rewrite <- mult_IZR. symmetry.
      exact (Zrnd_IZR ZnearestE (cond_Zopp s (Z.pos m) * Z.pow_pos 2 k)).
    + change (rne_zdiv (cond_Zopp s (Z.pos m)) (Z.pow_pos 2 k) =
        ZnearestE (IZR (cond_Zopp s (Z.pos m)) / IZR (Z.pow_pos 2 k)))%Z.
      apply rne_zdiv_real. change (0 < 2 ^ (Z.pos k))%Z.
      apply Z.pow_pos_nonneg; lia.
Qed.

Print Assumptions finite_f2z_rne_real.
