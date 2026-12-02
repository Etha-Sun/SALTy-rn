(* Order of binary32 bit patterns vs Flocq's Bcompare.
   Main result (bcompare_bits): for non-NaN bit patterns a b in [0,2^32):
     Bcompare (of32 a) (of32 b) = Some (Z.compare (sv a) (sv b)),   sv z = sign-magnitude integer of z (so -0 and +0 compare Eq).
   Used by XC_W14: the library's rv_fmax (Bcompare based) equals the bit-key maximum of W14.  No axioms. *)
From Coq Require Import ZArith Bool Lia.
From SimpleC.SL Require Import FloatLib.
From Flocq Require Import IEEE754.Bits IEEE754.Binary.
From VektoRvv Require Import RvvModel RvvNan.
Local Open Scope Z_scope.

Definition u31 (z : Z) : Z := z mod 2147483648.
Definition sg (z : Z) : bool := 2147483648 <=? z.
Definition sv (z : Z) : Z := if sg z then - (u31 z) else u31 z.

Lemma div_mod_of : forall a b q r, 0 < b -> 0 <= r < b -> a = b * q + r -> a / b = q /\ a mod b = r.
Proof.
  intros a b q r Hb Hr H. split.
  - symmetry. apply Z.div_unique_pos with (r := r); lia.
  - symmetry. apply Z.mod_unique_pos with (q := q); lia.
Qed.

(* z = s*2^31 + ex*2^23 + mx *)
Lemma decomp : forall z, 0 <= z < 4294967296 ->
  exists s ex mx, 0 <= s <= 1 /\ 0 <= ex < 256 /\ 0 <= mx < 8388608 /\ z = s * 2147483648 + ex * 8388608 + mx.
Proof.
  intros z Hz.
  pose proof (Z.div_mod z 2147483648 ltac:(lia)) as H1. pose proof (Z.mod_pos_bound z 2147483648 ltac:(lia)) as B1.
  set (q1 := z / 2147483648) in *. set (r1 := z mod 2147483648) in *.
  pose proof (Z.div_mod r1 8388608 ltac:(lia)) as H2. pose proof (Z.mod_pos_bound r1 8388608 ltac:(lia)) as B2.
  set (q2 := r1 / 8388608) in *. set (r2 := r1 mod 8388608) in *.
  exists q1, q2, r2. repeat split; try lia.
Qed.

Lemma f_u31 : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 ->
  (s * 2147483648 + ex * 8388608 + mx) mod 2147483648 = ex * 8388608 + mx.
Proof.
  intros s ex mx Hs He Hm.
  destruct (div_mod_of (s * 2147483648 + ex * 8388608 + mx) 2147483648 s (ex * 8388608 + mx) ltac:(lia) ltac:(lia) ltac:(lia)) as [_ H]. exact H.
Qed.
Lemma f_sg : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 ->
  (2147483648 <=? (s * 2147483648 + ex * 8388608 + mx)) = (s =? 1).
Proof. intros. destruct (Z.leb_spec 2147483648 (s * 2147483648 + ex * 8388608 + mx)), (Z.eqb_spec s 1); try reflexivity; lia. Qed.
Lemma f_mx : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 ->
  (s * 2147483648 + ex * 8388608 + mx) mod 8388608 = mx.
Proof.
  intros s ex mx Hs He Hm.
  destruct (div_mod_of (s * 2147483648 + ex * 8388608 + mx) 8388608 (s * 256 + ex) mx ltac:(lia) ltac:(lia) ltac:(lia)) as [_ H]. exact H.
Qed.
Lemma f_ex : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 ->
  ((s * 2147483648 + ex * 8388608 + mx) / 8388608) mod 256 = ex.
Proof.
  intros s ex mx Hs He Hm.
  destruct (div_mod_of (s * 2147483648 + ex * 8388608 + mx) 8388608 (s * 256 + ex) mx ltac:(lia) ltac:(lia) ltac:(lia)) as [Hd _].
  rewrite Hd. destruct (div_mod_of (s * 256 + ex) 256 s ex ltac:(lia) ltac:(lia) ltac:(lia)) as [_ H]. exact H.
Qed.

Local Ltac simp_aux :=
  unfold Bits.binary_float_of_bits_aux, Bits.split_bits;
  change (Zpower 2 23) with 8388608; change (Zpower 2 8) with 256.

Lemma aux_eq : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 ->
  Bits.binary_float_of_bits_aux 23 8 (s * 2147483648 + ex * 8388608 + mx) =
    if Zeq_bool ex 0 then (match mx with Z0 => F754_zero (s =? 1) | Zpos px => F754_finite (s =? 1) px (-149) | Zneg _ => F754_nan false xH end)
    else if Zeq_bool ex 255 then (match mx with Z0 => F754_infinity (s =? 1) | Zpos pl => F754_nan (s =? 1) pl | Zneg _ => F754_nan false xH end)
    else (match (mx + 8388608)%Z with Zpos px => F754_finite (s =? 1) px (ex + (-149) - 1) | _ => F754_nan false xH end).
Proof.
  intros s ex mx Hs He Hm. simp_aux.
  rewrite (f_mx s ex mx Hs He Hm), (f_ex s ex mx Hs He Hm).
  assert (Hb : Z.leb (8388608 * 256) (s * 2147483648 + ex * 8388608 + mx) = (s =? 1)) by (apply (f_sg s ex mx Hs He Hm)).
  rewrite Hb. reflexivity.
Qed.

Lemma aux_zero : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 -> ex = 0 -> mx = 0 ->
  Bits.binary_float_of_bits_aux 23 8 (s * 2147483648 + ex * 8388608 + mx) = F754_zero (s =? 1).
Proof. intros s ex mx Hs He Hm E1 E2. rewrite (aux_eq s ex mx Hs He Hm). subst. reflexivity. Qed.
Lemma aux_inf : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 -> ex = 255 -> mx = 0 ->
  Bits.binary_float_of_bits_aux 23 8 (s * 2147483648 + ex * 8388608 + mx) = F754_infinity (s =? 1).
Proof. intros s ex mx Hs He Hm E1 E2. rewrite (aux_eq s ex mx Hs He Hm). subst. reflexivity. Qed.
Lemma aux_sub : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 -> ex = 0 -> 0 < mx ->
  Bits.binary_float_of_bits_aux 23 8 (s * 2147483648 + ex * 8388608 + mx) = F754_finite (s =? 1) (Z.to_pos mx) (-149).
Proof.
  intros s ex mx Hs He Hm E1 E2. rewrite (aux_eq s ex mx Hs He Hm). subst ex. simpl (Zeq_bool 0 0).
  destruct mx as [|p|p]; [lia | reflexivity | lia].
Qed.
Lemma aux_norm : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 -> 0 < ex < 255 ->
  Bits.binary_float_of_bits_aux 23 8 (s * 2147483648 + ex * 8388608 + mx) =
    F754_finite (s =? 1) (Z.to_pos (mx + 8388608)) (ex + (-149) - 1).
Proof.
  intros s ex mx Hs He Hm Hn. rewrite (aux_eq s ex mx Hs He Hm).
  assert (E0 : Zeq_bool ex 0 = false) by (destruct (Zeq_bool ex 0) eqn:E; [apply Zeq_bool_eq in E; lia | reflexivity]).
  assert (E1 : Zeq_bool ex 255 = false) by (destruct (Zeq_bool ex 255) eqn:E; [apply Zeq_bool_eq in E; lia | reflexivity]).
  rewrite E0, E1. destruct (mx + 8388608) as [|p|p] eqn:E; [lia | | lia].
  reflexivity.
Qed.

(* of32 on each shape *)
Lemma of32_zero : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 -> ex = 0 -> mx = 0 ->
  of32 (s * 2147483648 + ex * 8388608 + mx) = B754_zero 24 128 (s =? 1).
Proof.
  intros s ex mx Hs He Hm E1 E2.
  unfold of32, fp32_of_bits, Bits.b32_of_bits, Bits.binary_float_of_bits, Binary.FF2B.
  generalize (Bits.binary_float_of_bits_aux_correct 23 8 eq_refl eq_refl eq_refl (s * 2147483648 + ex * 8388608 + mx)). intro Hv.
  revert Hv. rewrite (aux_zero s ex mx Hs He Hm E1 E2). intro Hv. reflexivity.
Qed.
Lemma of32_inf : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 -> ex = 255 -> mx = 0 ->
  of32 (s * 2147483648 + ex * 8388608 + mx) = B754_infinity 24 128 (s =? 1).
Proof.
  intros s ex mx Hs He Hm E1 E2.
  unfold of32, fp32_of_bits, Bits.b32_of_bits, Bits.binary_float_of_bits, Binary.FF2B.
  generalize (Bits.binary_float_of_bits_aux_correct 23 8 eq_refl eq_refl eq_refl (s * 2147483648 + ex * 8388608 + mx)). intro Hv.
  revert Hv. rewrite (aux_inf s ex mx Hs He Hm E1 E2). intro Hv. reflexivity.
Qed.
Lemma of32_sub : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 -> ex = 0 -> 0 < mx ->
  exists H, of32 (s * 2147483648 + ex * 8388608 + mx) = B754_finite 24 128 (s =? 1) (Z.to_pos mx) (-149) H.
Proof.
  intros s ex mx Hs He Hm E1 E2.
  unfold of32, fp32_of_bits, Bits.b32_of_bits, Bits.binary_float_of_bits, Binary.FF2B.
  generalize (Bits.binary_float_of_bits_aux_correct 23 8 eq_refl eq_refl eq_refl (s * 2147483648 + ex * 8388608 + mx)). intro Hv.
  revert Hv. rewrite (aux_sub s ex mx Hs He Hm E1 E2). intro Hv. eexists. reflexivity.
Qed.
Lemma of32_norm : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 -> 0 < ex < 255 ->
  exists H, of32 (s * 2147483648 + ex * 8388608 + mx) = B754_finite 24 128 (s =? 1) (Z.to_pos (mx + 8388608)) (ex + (-149) - 1) H.
Proof.
  intros s ex mx Hs He Hm Hn.
  unfold of32, fp32_of_bits, Bits.b32_of_bits, Bits.binary_float_of_bits, Binary.FF2B.
  generalize (Bits.binary_float_of_bits_aux_correct 23 8 eq_refl eq_refl eq_refl (s * 2147483648 + ex * 8388608 + mx)). intro Hv.
  revert Hv. rewrite (aux_norm s ex mx Hs He Hm Hn). intro Hv. eexists. reflexivity.
Qed.
