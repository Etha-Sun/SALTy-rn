(* Per-element semantics of qs8-vprelu for the AVX2 kernel and the RVV kernel, and their equality.
   The named lane functions below are the ones used by the intrinsic contracts (x86: min/max_ps semantics,
   RVV: vfmax/vfmin semantics); they are tested against the real instructions (see ledger). *)
From Coq Require Import ZArith Lia Reals.
From Flocq.Core Require Import Raux.
From Flocq.IEEE754 Require Import Binary.
From SimpleC.SL Require Import FloatLib.
Local Open Scope Z_scope.

(* ---------- helpers ---------- *)
Definition fp_is_nan (x : fp32) : bool := Binary.is_nan 24 128 x.
Definition fp_is_zero (x : fp32) : bool :=
  match x with Binary.B754_zero _ _ _ => true | _ => false end.

Definition wrap32 (z : Z) : Z := (z + 2 ^ 31) mod 2 ^ 32 - 2 ^ 31.
Definition clampZ (lo hi z : Z) : Z := Z.max lo (Z.min hi z).
Definition sat16 (z : Z) : Z := clampZ (-32768) 32767 z.
Definition sat8 (z : Z) : Z := clampZ (-128) 127 z.

Lemma fp32_of_Z_not_nan : forall z, fp_is_nan (fp32_of_Z z) = false.
Proof.
  intro z. unfold fp_is_nan, fp32_of_Z, fp32_of_real, Binary.binary_normalize.
  apply Binary.is_nan_BSN2B'.
Qed.

Lemma cmp_eq_cases : forall a b : fp32,
  fp32_compare a b = Some Datatypes.Eq -> a = b \/ (fp_is_zero a = true /\ fp_is_zero b = true).
Proof.
  intros a b C.
  destruct a as [sa|sa|sa pa Pa|sa ma ea Ha]; destruct b as [sb|sb|sb pb Pb|sb mb eb Hb];
    try (unfold fp32_compare, Binary.Bcompare, BinarySingleNaN.Bcompare in C; cbn in C;
      first [discriminate | match type of C with Some (if ?s then _ else _) = _ => destruct s; discriminate end]).
  - right; split; reflexivity.
  - unfold fp32_compare, Binary.Bcompare, BinarySingleNaN.Bcompare in C; cbn in C.
    destruct sa, sb; simpl in C; try discriminate; left; reflexivity.
  - left.
    pose proof (Binary.Bcompare_correct 24 128 (Binary.B754_finite 24 128 sa ma ea Ha)
      (Binary.B754_finite 24 128 sb mb eb Hb) eq_refl eq_refl) as Hc.
    unfold fp32_compare in C. rewrite Hc in C.
    injection C as C. apply Rcompare_Eq_inv in C.
    apply B2R_inj; auto.
Qed.

Lemma cmp_nan_l : forall a b : fp32, fp_is_nan a = true -> fp32_compare a b = None.
Proof.
  intros a b Na. destruct a; try discriminate Na. destruct b; reflexivity.
Qed.

Lemma cmp_nan_r : forall a b : fp32, fp_is_nan b = true -> fp32_compare a b = None.
Proof.
  intros a b Nb. destruct b; try discriminate Nb. destruct a; reflexivity.
Qed.

Lemma cmp_some : forall a b : fp32, fp_is_nan a = false -> fp_is_nan b = false ->
  exists c, fp32_compare a b = Some c.
Proof.
  intros a b Na Nb.
  destruct a as [sa|sa|sa pa Pa|sa ma ea Ha]; try discriminate Na;
  destruct b as [sb|sb|sb pb Pb|sb mb eb Hb]; try discriminate Nb;
  unfold fp32_compare, Binary.Bcompare, BinarySingleNaN.Bcompare; cbn; try (eexists; reflexivity).
Qed.

(* zero-sign-insensitive equality *)
Definition zeq (a b : fp32) : Prop := a = b \/ (fp_is_zero a = true /\ fp_is_zero b = true).

(* ---------- float min/max models ---------- *)
(* x86 maxps/minps: returns the second operand unless the comparison strictly holds
   (so NaN in either operand, and equal operands incl. +-0, give the second operand). *)
Definition x86_max (a b : fp32) : fp32 :=
  match fp32_compare a b with Some Datatypes.Gt => a | _ => b end.
Definition x86_min (a b : fp32) : fp32 :=
  match fp32_compare a b with Some Datatypes.Lt => a | _ => b end.

(* RVV 1.0 vfmax/vfmin: a NaN operand yields the other operand (canonical NaN if both are NaN);
   max(-0,+0) = +0, min(-0,+0) = -0. *)
Definition rvv_fmax (a b : fp32) : fp32 :=
  if fp_is_nan a then (if fp_is_nan b then fp32_nan else b)
  else if fp_is_nan b then a
  else match fp32_compare a b with
       | Some Datatypes.Gt => a
       | Some Datatypes.Lt => b
       | _ => match a with Binary.B754_zero _ _ true => b | _ => a end
       end.
Definition rvv_fmin (a b : fp32) : fp32 :=
  if fp_is_nan a then (if fp_is_nan b then fp32_nan else b)
  else if fp_is_nan b then a
  else match fp32_compare a b with
       | Some Datatypes.Lt => a
       | Some Datatypes.Gt => b
       | _ => match a with Binary.B754_zero _ _ false => b | _ => a end
       end.

Lemma gt_not_nan_l : forall a b, fp32_compare a b = Some Datatypes.Gt -> fp_is_nan a = false.
Proof.
  intros a b C. destruct (fp_is_nan a) eqn:Na; [|reflexivity].
  rewrite (cmp_nan_l a b Na) in C. discriminate.
Qed.

Lemma lt_not_nan_l : forall a b, fp32_compare a b = Some Datatypes.Lt -> fp_is_nan a = false.
Proof.
  intros a b C. destruct (fp_is_nan a) eqn:Na; [|reflexivity].
  rewrite (cmp_nan_l a b Na) in C. discriminate.
Qed.

Lemma x86_max_not_nan : forall a b, fp_is_nan b = false -> fp_is_nan (x86_max a b) = false.
Proof.
  intros a b Nb. unfold x86_max. destruct (fp32_compare a b) as [[]|] eqn:C; auto.
  exact (gt_not_nan_l a b C).
Qed.

Lemma x86_min_not_nan : forall a b, fp_is_nan b = false -> fp_is_nan (x86_min a b) = false.
Proof.
  intros a b Nb. unfold x86_min. destruct (fp32_compare a b) as [[]|] eqn:C; auto.
  exact (lt_not_nan_l a b C).
Qed.

Lemma rvv_fmax_not_nan : forall a b, fp_is_nan b = false -> fp_is_nan (rvv_fmax a b) = false.
Proof.
  intros a b Nb. unfold rvv_fmax.
  destruct (fp_is_nan a) eqn:Na; [rewrite Nb; exact Nb|].
  rewrite Nb. destruct (fp32_compare a b) as [[]|]; (try exact Na); (try exact Nb);
    destruct a as [s|s|s p P|s m e H]; try discriminate Na; destruct s; first [exact Na | exact Nb].
Qed.

Lemma rvv_fmin_not_nan : forall a b, fp_is_nan b = false -> fp_is_nan (rvv_fmin a b) = false.
Proof.
  intros a b Nb. unfold rvv_fmin.
  destruct (fp_is_nan a) eqn:Na; [rewrite Nb; exact Nb|].
  rewrite Nb. destruct (fp32_compare a b) as [[]|]; (try exact Na); (try exact Nb);
    destruct a as [s|s|s p P|s m e H]; try discriminate Na; destruct s; first [exact Na | exact Nb].
Qed.

Lemma zeq_refl : forall a, zeq a a.
Proof. intro a. left. reflexivity. Qed.

Lemma max_rel : forall a b, fp_is_nan b = false -> zeq (x86_max a b) (rvv_fmax a b).
Proof.
  intros a b Nb. unfold x86_max, rvv_fmax.
  destruct (fp_is_nan a) eqn:Na.
  - rewrite (cmp_nan_l a b Na), Nb. apply zeq_refl.
  - rewrite Nb. destruct (cmp_some a b Na Nb) as [c C]. rewrite C.
    destruct c; try apply zeq_refl.
    (* Eq *)
    destruct (cmp_eq_cases a b C) as [E | [Za Zb]].
    + subst b. destruct a as [s|s|s p P|s m e H]; try apply zeq_refl. destruct s; apply zeq_refl.
    + destruct a as [s|s|s p P|s m e H]; try discriminate Za.
      destruct s; [apply zeq_refl | right; split; auto].
Qed.

Lemma min_rel : forall a b, fp_is_nan b = false -> zeq (x86_min a b) (rvv_fmin a b).
Proof.
  intros a b Nb. unfold x86_min, rvv_fmin.
  destruct (fp_is_nan a) eqn:Na.
  - rewrite (cmp_nan_l a b Na), Nb. apply zeq_refl.
  - rewrite Nb. destruct (cmp_some a b Na Nb) as [c C]. rewrite C.
    destruct c; try apply zeq_refl.
    destruct (cmp_eq_cases a b C) as [E | [Za Zb]].
    + subst b. destruct a as [s|s|s p P|s m e H]; try apply zeq_refl. destruct s; apply zeq_refl.
    + destruct a as [s|s|s p P|s m e H]; try discriminate Za.
      destruct s; [right; split; auto | apply zeq_refl].
Qed.

(* min over zero-sign-equivalent first operands *)
Lemma min_rel_gen : forall a a' b, zeq a a' -> fp_is_nan b = false ->
  fp_is_nan a = false -> zeq (x86_min a b) (rvv_fmin a' b).
Proof.
  intros a a' b [E | [Za Za']] Nb Na.
  - subst a'. apply min_rel; auto.
  - destruct a as [s|s|s p P|s m e H]; try discriminate Za.
    destruct a' as [s'|s'|s' p' P'|s' m' e' H']; try discriminate Za'.
    unfold x86_min, rvv_fmin. cbn.
    destruct b as [sb|sb|sb pb Pb|sb mb eb Hb]; try discriminate Nb;
      unfold fp32_compare, Binary.Bcompare, BinarySingleNaN.Bcompare; cbn;
      destruct s, s'; cbn; try (destruct sb); first [left; reflexivity | right; split; reflexivity].
Qed.

Definition magic : fp32 := fp32_of_bits 1262485504.

Lemma magic_add_zeq : forall a b, zeq a b -> fp32_add a magic = fp32_add b magic.
Proof.
  intros a b [E | [Za Zb]]; [subst; reflexivity|].
  destruct a as [s|s|s p P|s m e H]; try discriminate Za.
  destruct b as [s'|s'|s' p' P'|s' m' e' H']; try discriminate Zb.
  destruct s, s'; unfold magic, fp32_add; vm_compute; reflexivity.
Qed.

Definition prelu_core (fmax fmin : fp32 -> fp32 -> fp32) (zpa zpb zpo : Z) (pm nm : fp32) (mn mx a b : Z) : Z :=
  let sa := wrap32 (a - zpa) in
  let sb := wrap32 (b - zpb) in
  let neg := sa <? 0 in
  let acc := if neg then wrap32 (sa * sb) else sa in
  let scale := if neg then nm else pm in
  let p := fp32_mul (fp32_of_Z acc) scale in
  let c := fmin (fmax p (fp32_of_Z (mn - zpo))) (fp32_of_Z (mx - zpo)) in
  let e := fp32_add c magic in
  sat8 (sat16 (wrap32 (bits_of_fp32 e - (1262485504 - zpo)))).

Theorem prelu_core_x86_rvv : forall zpa zpb zpo pm nm mn mx a b,
  prelu_core x86_max x86_min zpa zpb zpo pm nm mn mx a b =
  prelu_core rvv_fmax rvv_fmin zpa zpb zpo pm nm mn mx a b.
Proof.
  intros. unfold prelu_core. cbv zeta.
  set (p := fp32_mul _ _).
  set (lo := fp32_of_Z (mn - zpo)). set (hi := fp32_of_Z (mx - zpo)).
  assert (Hlo : fp_is_nan lo = false) by apply fp32_of_Z_not_nan.
  assert (Hhi : fp_is_nan hi = false) by apply fp32_of_Z_not_nan.
  pose proof (max_rel p lo Hlo) as M.
  assert (Hz : zeq (x86_min (x86_max p lo) hi) (rvv_fmin (rvv_fmax p lo) hi)).
  { apply min_rel_gen; [exact M | exact Hhi | apply x86_max_not_nan; exact Hlo]. }
  rewrite (magic_add_zeq _ _ Hz). reflexivity.
Qed.

Print Assumptions prelu_core_x86_rvv.
