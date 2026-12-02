(* Per-element models of qs8-vadd-minmax NEON ld64 u32 and AVX2 mul32 ld64 u16, and their
   equivalence on the parameter image of xnn_init_qs8_add_minmax_scalar_params.
   Every operation is stated on unbounded Z with explicit wrap/saturation. *)
Require Import ZArith Lia.
Open Scope Z_scope.

Definition wrap32 (x : Z) : Z := (x + 2^31) mod 2^32 - 2^31.
Definition sat (n : Z) (x : Z) : Z := Z.max (-(2^(n-1))) (Z.min (2^(n-1) - 1) x).

Record params := {
  p_azp : Z; p_bzp : Z; p_bias : Z; p_am : Z; p_bm : Z; p_shift : Z;
  p_ozp : Z; p_omin : Z; p_omax : Z }.

(* vrshlq_s32 with shift count -s (s >= 1): (x + 2^(s-1)) >> s, exact (SRSHL, infinite-precision sum). *)
Definition srshr (x s : Z) : Z := (x + 2^(s-1)) / 2^s.

Definition neon_acc (p : params) (a b : Z) : Z :=
  wrap32 (wrap32 ((a - p_azp p) * p_am p) + wrap32 ((b - p_bzp p) * p_bm p)).

Definition clampmm (p : params) (q : Z) : Z := Z.min (p_omax p) (Z.max q (p_omin p)).

Definition neon_elem (p : params) (a b : Z) : Z :=
  clampmm p (sat 8 (sat 16 (sat 16 (srshr (neon_acc p a b) (p_shift p)) + p_ozp p))).

Definition avx_acc (p : params) (a b : Z) : Z :=
  wrap32 (wrap32 (p_bias p + wrap32 (a * p_am p)) + wrap32 (b * p_bm p)).

Definition avx_elem (p : params) (a b : Z) : Z :=
  clampmm p (sat 8 (sat 16 (sat 16 (avx_acc p a b / 2^(p_shift p)) + p_ozp p))).

(* Image of xnn_init_qs8_add_minmax_scalar_params (asserts in microparams-init.c). *)
Definition init_image (p : params) : Prop :=
  12 <= p_shift p <= 30 /\
  Z.abs (p_am p) <= 2^21 /\ Z.abs (p_bm p) <= 2^21 /\
  -128 <= p_azp p <= 127 /\ -128 <= p_bzp p <= 127 /\
  p_bias p = 2^(p_shift p - 1) - p_am p * p_azp p - p_bm p * p_bzp p.

Lemma wrap32_id : forall x, -(2^31) <= x < 2^31 -> wrap32 x = x.
Proof.
  intros x H. unfold wrap32.
  assert (E : (x + 2^31) mod 2^32 = x + 2^31).
  { apply Z.mod_small. lia. }
  rewrite E. lia.
Qed.

Lemma wrap32_mod : forall x, (wrap32 x) mod 2^32 = x mod 2^32.
Proof.
  intros x. unfold wrap32.
  rewrite Zminus_mod, Z.mod_mod by lia.
  replace (2^31) with (2^31 mod 2^32) at 3 by reflexivity.
  rewrite <- Zminus_mod.
  replace (x + 2^31 - 2^31) with x by lia. reflexivity.
Qed.

Lemma wrap32_congr : forall x y, x mod 2^32 = y mod 2^32 -> wrap32 x = wrap32 y.
Proof.
  intros x y H. unfold wrap32.
  rewrite (Z.add_mod x), (Z.add_mod y) by lia. rewrite H. reflexivity.
Qed.

Lemma wrap32_add_r : forall u v, wrap32 (u + wrap32 v) = wrap32 (u + v).
Proof.
  intros. apply wrap32_congr.
  rewrite (Z.add_mod u (wrap32 v)) by lia. rewrite wrap32_mod.
  rewrite <- (Z.add_mod u v) by lia. reflexivity.
Qed.

Lemma wrap32_add_l : forall u v, wrap32 (wrap32 u + v) = wrap32 (u + v).
Proof.
  intros. rewrite Z.add_comm, wrap32_add_r, Z.add_comm. reflexivity.
Qed.

Lemma wrap32_sum3 : forall u v w,
  wrap32 (wrap32 (u + wrap32 v) + wrap32 w) = wrap32 (u + v + w).
Proof.
  intros. rewrite wrap32_add_r, wrap32_add_l.
  replace (u + wrap32 v + w) with (wrap32 v + (u + w)) by lia.
  rewrite wrap32_add_l. f_equal. lia.
Qed.

Lemma bound_prod : forall x m, -255 <= x <= 255 -> Z.abs m <= 2^21 -> Z.abs (x * m) <= 255 * 2^21.
Proof.
  intros x m Hx Hm. rewrite Z.abs_mul.
  assert (Z.abs x <= 255) by lia.
  pose proof (Z.abs_nonneg x). pose proof (Z.abs_nonneg m).
  apply Z.mul_le_mono_nonneg; lia.
Qed.

Theorem neon_avx_elem_eq : forall p a b,
  init_image p -> -128 <= a <= 127 -> -128 <= b <= 127 ->
  neon_elem p a b = avx_elem p a b.
Proof.
  intros p a b (Hs & Ham & Hbm & Hazp & Hbzp & Hbias) Ha Hb.
  unfold neon_elem, avx_elem, neon_acc, avx_acc.
  set (s := p_shift p) in *.
  set (am := p_am p) in *. set (bm := p_bm p) in *.
  set (xa := (a - p_azp p) * am). set (xb := (b - p_bzp p) * bm).
  assert (Hxa : Z.abs xa <= 255 * 2^21) by (apply bound_prod; lia).
  assert (Hxb : Z.abs xb <= 255 * 2^21) by (apply bound_prod; lia).
  assert (Hp2 : 2^(s-1) <= 2^29) by (apply Z.pow_le_mono_r; lia).
  assert (Hp2' : 0 < 2^(s-1)) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpow : 2^s = 2 * 2^(s-1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  set (r := 2^(s-1)) in *.
  assert (Hxa' : -(255*2^21) <= xa <= 255*2^21) by lia.
  assert (Hxb' : -(255*2^21) <= xb <= 255*2^21) by lia.
  assert (Hlit : 255 * 2^21 < 2^29) by (vm_compute; reflexivity).
  assert (Hlit2 : 2^29 + 2^29 + 2^29 < 2^31) by (vm_compute; reflexivity).
  (* NEON side: no wrap anywhere *)
  assert (HN : wrap32 (wrap32 xa + wrap32 xb) = xa + xb).
  { rewrite (wrap32_id xa) by lia. rewrite (wrap32_id xb) by lia.
    apply wrap32_id. lia. }
  (* AVX side: the final sum equals r + xa + xb modulo 2^32 and lies in int32 range *)
  assert (HE : p_bias p + a * am + b * bm = r + xa + xb).
  { subst xa xb. rewrite Hbias. ring. }
  assert (HA : wrap32 (wrap32 (p_bias p + wrap32 (a * am)) + wrap32 (b * bm)) = r + xa + xb).
  { rewrite wrap32_sum3, HE. apply wrap32_id. lia. }
  rewrite HN, HA.
  unfold srshr. fold r.
  assert (Hdiv : (xa + xb + r) / 2^s = (r + xa + xb) / 2^s) by (f_equal; lia).
  rewrite Hdiv. reflexivity.
Qed.
