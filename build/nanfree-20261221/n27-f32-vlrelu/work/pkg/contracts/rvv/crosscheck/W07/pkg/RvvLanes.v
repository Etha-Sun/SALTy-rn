(* RVV intrinsic contract library, Coq part: the named lane functions and the pointwise relations used by
   contracts/rvv/rvv_contracts.h.in.  Vector lanes are Z (int8/int16/int32 lanes; float32 lanes are their
   signed 32-bit patterns, QCP-001).  Every `lane_*` function is differential-tested against the real RVV
   instruction (qemu-riscv64, VLEN 128/256/512); see ledger.json "intrinsic_difftest".
   The contracts say: lane j < vl of the result = lane_* applied to lane j of the operands; lanes >= vl are
   arbitrary (tail agnostic). *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From Flocq.IEEE754 Require Import Bits.
From PreluSpec Require Import PreluCore.
Import ListNotations.
Local Open Scope Z_scope.

(* ---------- float32 <-> signed 32-bit lane ---------- *)
Definition f_of_lane (z : Z) : fp32 := fp32_of_bits (z mod 2 ^ 32).
Definition lane_of_f (x : fp32) : Z := wrap32 (bits_of_fp32 x).

Lemma f_of_lane_of_f : forall x, f_of_lane (lane_of_f x) = x.
Proof.
  intro x. unfold f_of_lane, lane_of_f, wrap32.
  pose proof (bits_of_float_value_range x (bits_of_fp32 x) eq_refl) as R.
  replace Int.max_unsigned with 4294967295 in R by reflexivity.
  assert (E : (bits_of_fp32 x + 2 ^ 31) mod 2 ^ 32 - 2 ^ 31 = bits_of_fp32 x \/
              (bits_of_fp32 x + 2 ^ 31) mod 2 ^ 32 - 2 ^ 31 = bits_of_fp32 x - 2 ^ 32).
  { assert (2 ^ 31 = 2147483648) as H31 by reflexivity.
    assert (2 ^ 32 = 4294967296) as H32 by reflexivity.
    rewrite H31, H32.
    destruct (Z_lt_ge_dec (bits_of_fp32 x) 2147483648) as [L | G].
    - left. rewrite Z.mod_small by lia. lia.
    - right. replace (bits_of_fp32 x + 2147483648) with ((bits_of_fp32 x - 2147483648) + 1 * 4294967296) by lia.
      rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia. }
  assert (Hm : (((bits_of_fp32 x + 2 ^ 31) mod 2 ^ 32 - 2 ^ 31) mod 2 ^ 32) = bits_of_fp32 x).
  { destruct E as [E | E]; rewrite E.
    - rewrite Z.mod_small by (replace (2 ^ 32) with 4294967296 by reflexivity; lia). reflexivity.
    - replace (bits_of_fp32 x - 2 ^ 32) with (bits_of_fp32 x + (-1) * 2 ^ 32) by lia.
      rewrite Z.mod_add by (replace (2 ^ 32) with 4294967296 by reflexivity; lia).
      rewrite Z.mod_small by (replace (2 ^ 32) with 4294967296 by reflexivity; lia). reflexivity. }
  rewrite Hm. unfold fp32_of_bits, bits_of_fp32, b32_of_bits, bits_of_b32.
  exact (binary_float_of_bits_of_binary_float 23 8 eq_refl eq_refl eq_refl x).
Qed.

Lemma lane_of_f_range : forall x, -2147483648 <= lane_of_f x <= 2147483647.
Proof.
  intro x. unfold lane_of_f, wrap32.
  assert (0 <= (bits_of_fp32 x + 2 ^ 31) mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
  replace (2 ^ 31) with 2147483648 in * by reflexivity.
  replace (2 ^ 32) with 4294967296 in * by reflexivity. lia.
Qed.

(* ---------- named lane functions ---------- *)
Definition lane_vsext (a : Z) : Z := a.
Definition lane_vsub (a x : Z) : Z := wrap32 (a - x).
Definition lane_vmul (a b : Z) : Z := wrap32 (a * b).
Definition lane_vmslt (a x : Z) : Z := if a <? x then 1 else 0.
Definition lane_vmerge (m a0 a1 : Z) : Z := if m =? 0 then a0 else a1.
Definition lane_vfmv (x : fp32) : Z := lane_of_f x.
Definition lane_vfmerge (m a0 : Z) (x : fp32) : Z := if m =? 0 then a0 else lane_of_f x.
Definition lane_vfcvt (a : Z) : Z := lane_of_f (fp32_of_Z a).
Definition lane_vfmul (a b : Z) : Z := lane_of_f (fp32_mul (f_of_lane a) (f_of_lane b)).
Definition lane_vfmax (a : Z) (x : fp32) : Z := lane_of_f (rvv_fmax (f_of_lane a) x).
Definition lane_vfmin (a : Z) (x : fp32) : Z := lane_of_f (rvv_fmin (f_of_lane a) x).
Definition lane_vfadd (a : Z) (x : fp32) : Z := lane_of_f (fp32_add (f_of_lane a) x).
Definition lane_vnclip16 (a : Z) : Z := sat16 a.
Definition lane_vnclip8 (a : Z) : Z := sat8 a.

(* ---------- pointwise relations (lanes j < n) ---------- *)
Definition vle8_rel (n : Z) (A R : list Z) : Prop :=
  forall j, 0 <= j < n -> Znth j R 0 = Znth j A 0.
Definition vsext_rel (n : Z) (A R : list Z) : Prop :=
  forall j, 0 <= j < n -> Znth j R 0 = lane_vsext (Znth j A 0).
Definition vsub_rel (n : Z) (A : list Z) (x : Z) (R : list Z) : Prop :=
  forall j, 0 <= j < n -> Znth j R 0 = lane_vsub (Znth j A 0) x.
Definition vmul_rel (n : Z) (A B R : list Z) : Prop :=
  forall j, 0 <= j < n -> Znth j R 0 = lane_vmul (Znth j A 0) (Znth j B 0).
Definition vmslt_rel (n : Z) (A : list Z) (x : Z) (R : list Z) : Prop :=
  forall j, 0 <= j < n -> Znth j R 0 = lane_vmslt (Znth j A 0) x.
Definition vmerge_rel (n : Z) (A0 A1 M R : list Z) : Prop :=
  forall j, 0 <= j < n -> Znth j R 0 = lane_vmerge (Znth j M 0) (Znth j A0 0) (Znth j A1 0).
Definition vfmv_rel (n : Z) (x : fp32) (R : list Z) : Prop :=
  forall j, 0 <= j < n -> Znth j R 0 = lane_vfmv x.
Definition vfmerge_rel (n : Z) (A0 : list Z) (x : fp32) (M R : list Z) : Prop :=
  forall j, 0 <= j < n -> Znth j R 0 = lane_vfmerge (Znth j M 0) (Znth j A0 0) x.
Definition vfcvt_rel (n : Z) (A R : list Z) : Prop :=
  forall j, 0 <= j < n -> Znth j R 0 = lane_vfcvt (Znth j A 0).
Definition vfmul_rel (n : Z) (A B R : list Z) : Prop :=
  forall j, 0 <= j < n -> Znth j R 0 = lane_vfmul (Znth j A 0) (Znth j B 0).
Definition vfmax_rel (n : Z) (A : list Z) (x : fp32) (R : list Z) : Prop :=
  forall j, 0 <= j < n -> Znth j R 0 = lane_vfmax (Znth j A 0) x.
Definition vfmin_rel (n : Z) (A : list Z) (x : fp32) (R : list Z) : Prop :=
  forall j, 0 <= j < n -> Znth j R 0 = lane_vfmin (Znth j A 0) x.
Definition vfadd_rel (n : Z) (A : list Z) (x : fp32) (R : list Z) : Prop :=
  forall j, 0 <= j < n -> Znth j R 0 = lane_vfadd (Znth j A 0) x.
Definition vnclip16_rel (n : Z) (A R : list Z) : Prop :=
  forall j, 0 <= j < n -> Znth j R 0 = lane_vnclip16 (Znth j A 0).
Definition vnclip8_rel (n : Z) (A R : list Z) : Prop :=
  forall j, 0 <= j < n -> Znth j R 0 = lane_vnclip8 (Znth j A 0).

(* vse8: the first n bytes of the destination suffix array (m bytes) become lanes [0, n) of the vector. *)
Definition vse8_res (n m : Z) (V W : list Z) : list Z :=
  sublist 0 n V ++ sublist n m W.

(* RVV 1.0 vsetvl, three-section model (VLMAX = N), see QCP-001 / W04. *)
Definition vsetvl_rel (N avl vl : Z) : Prop :=
  (avl <= N /\ vl = avl) \/
  (N < avl /\ avl < 2 * N /\ avl <= 2 * vl /\ vl <= N) \/
  (2 * N <= avl /\ vl = N).
