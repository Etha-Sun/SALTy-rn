(* Shared AArch64 NEON lane model for f32 contracts (contract library, namespace NeonLib).
   A float32x4_t is a struct of four `unsigned int` fields holding the 32-bit patterns of its lanes;
   a float32x2_t is one 64-bit register (lane k = bits [32k, 32k+32), little endian).
   Every function here is checked against the real instruction by contracts/neon/difftest (QEMU aarch64).
   Environment: AArch64, FPCR.RMode = RN, FZ = 0, DN = 0 (ledger.json "environment").
     neon_fmax a b : FMAX / FMAXP element operation (ARM ARM FPMax + FPProcessNaNs):
                     SNaN a -> quiet(a); else SNaN b -> quiet(b); else QNaN a -> a; else QNaN b -> b;
                     else the larger value with +0 > -0.
     lane32 / pack32 : 64-bit register <-> two 32-bit lanes. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From RmaxF32 Require Import LaneBase Core.
Local Open Scope Z_scope.

Definition issnanb (z : Z) : bool := isnanb z && negb (Z.testbit z 22).
Definition quietb (z : Z) : Z := Z.lor z 4194304.

Definition neon_fmax (a b : Z) : Z :=
  if issnanb a then quietb a
  else if issnanb b then quietb b
  else if isnanb a then a
  else if isnanb b then b
  else kmax a b.

Lemma neon_fmax_nn : forall a b, isnanb a = false -> isnanb b = false -> neon_fmax a b = kmax a b.
Proof.
  intros a b Ha Hb. unfold neon_fmax, issnanb. rewrite Ha, Hb. simpl. reflexivity.
Qed.

Definition lane32 (w k : Z) : Z := (w / (2 ^ (32 * k))) mod 4294967296.
Definition pack32 (x y : Z) : Z := x mod 4294967296 + (y mod 4294967296) * 4294967296.

Lemma lane32_pack32_0 : forall x y, 0 <= x < M32 -> 0 <= y < M32 -> lane32 (pack32 x y) 0 = x.
Proof.
  intros x y Hx Hy. unfold lane32, pack32, M32 in *. change (2 ^ (32 * 0)) with 1.
  rewrite Z.div_1_r. rewrite (Z.mod_small y) by lia. rewrite (Z.mod_small x) by lia.
  rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

Lemma lane32_pack32_1 : forall x y, 0 <= x < M32 -> 0 <= y < M32 -> lane32 (pack32 x y) 1 = y.
Proof.
  intros x y Hx Hy. unfold lane32, pack32, M32 in *. change (2 ^ (32 * 1)) with 4294967296.
  rewrite (Z.mod_small y) by lia. rewrite (Z.mod_small x) by lia.
  rewrite Z.div_add by lia. rewrite (Z.div_small x) by lia. rewrite Z.add_0_l. apply Z.mod_small. lia.
Qed.

Lemma pack32_range : forall x y, 0 <= x < M32 -> 0 <= y < M32 -> 0 <= pack32 x y < 18446744073709551616.
Proof.
  intros x y Hx Hy. unfold pack32, M32 in *. rewrite (Z.mod_small x) by lia. rewrite (Z.mod_small y) by lia. nia.
Qed.

(* ---- the tail reduction of load_tail_reduce_minmax_f32, one named step per statement ---- *)
(* vmax_f32(vget_low_f32(vmax), vget_high_f32(vmax)) *)
Definition tl_a (v0 v1 v2 v3 : Z) : Z :=
  pack32 (neon_fmax (lane32 (pack32 v0 v1) 0) (lane32 (pack32 v2 v3) 0)) (neon_fmax (lane32 (pack32 v0 v1) 1) (lane32 (pack32 v2 v3) 1)).
(* if (num_elements & 2) { vt = vld1_f32(input); input += 2; result_max = vmax_f32(result_max, vt); } *)
Definition tl_b (r : Z) (A : list Z) (pos cnt : Z) : Z :=
  if Z.land cnt 2 =? 0 then r
  else pack32 (neon_fmax (lane32 r 0) (Znth pos A 0)) (neon_fmax (lane32 r 1) (Znth (pos + 1) A 0)).
(* result_max = vpmax_f32(result_max, result_max) *)
Definition tl_c (r : Z) : Z :=
  pack32 (neon_fmax (lane32 r 0) (lane32 r 1)) (neon_fmax (lane32 r 0) (lane32 r 1)).
(* if (num_elements & 1) { vt = vld1_dup_f32(input); result_max = vmax_f32(result_max, vt); } *)
Definition tl_d (r : Z) (A : list Z) (pos cnt : Z) : Z :=
  if Z.land cnt 1 =? 0 then r
  else pack32 (neon_fmax (lane32 r 0) (Znth (pos + Z.land cnt 2) A 0))
              (neon_fmax (lane32 r 1) (Znth (pos + Z.land cnt 2) A 0)).
(* *max = vget_lane_f32(result_max, 0) *)
Definition tail_red (v0 v1 v2 v3 : Z) (A : list Z) (pos cnt : Z) : Z :=
  lane32 (tl_d (tl_c (tl_b (tl_a v0 v1 v2 v3) A pos cnt)) A pos cnt) 0.
