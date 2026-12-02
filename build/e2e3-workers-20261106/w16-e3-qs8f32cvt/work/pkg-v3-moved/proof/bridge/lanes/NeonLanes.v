(* Named lane functions of the NEON intrinsic contracts used by xnn_qs8_f32_vcvt_ukernel__neon_u32, and the kernel
   per-element function.  Pure data movement (vget_low/high, vmovl_s16 sign extension of a value already in range,
   vld1_s8 lane layout, vst1 stores) is written directly in the contracts as lane copies; every operation that computes is a
   named function here.  Faithfulness: difftest against qemu-aarch64 (difftest/ in the package), not a proof.
   Environment: AArch64, FPCR.RMode = RN, FZ = 0, DN = 0. *)
From Coq Require Import ZArith List Lia Bool.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From VcvtLanes Require Import LaneBase LaneLists FpCompute.
Import ListNotations.
Local Open Scope Z_scope.

(* wrap to a signed 16-bit value *)
Definition w16 (z : Z) : Z := let r := z mod 65536 in if r <? 32768 then r else r - 65536.

(* vaddw_s8(a, b) lane: a (int16 lane) + sign-extended int8 lane b, wrapping in 16 bits *)
Definition n_addw16 (a b : Z) : Z := w16 (a + b).
(* vcvtq_f32_s32 lane: int32 -> binary32, round to nearest even *)
Definition n_cvt_s32_f32 (z : Z) : fp32 := fp32_of_Z z.
(* vmulq_f32 lane *)
Definition n_mul_f32 (a b : fp32) : fp32 := fp32_mul a b.

Definition n_sel2 (l : Z) (a b : fp32) : fp32 := if l =? 0 then a else b.
Definition n_l4 (a b c d : fp32) : list fp32 := [a; b; c; d].
Definition n_l2 (a b : fp32) : list fp32 := [a; b].
Definition n_l1 (a : fp32) : list fp32 := [a].

(* the value the NEON kernel writes for input element x: vdupq_n_s16(-zp) (in range), vaddw_s8, vmovl_s16,
   vcvtq_f32_s32, vmulq_f32 *)
Definition n_lane (zp : Z) (sc : fp32) (x : Z) : fp32 :=
  n_mul_f32 (n_cvt_s32_f32 (n_addw16 (- zp) x)) sc.

Definition cvt_neon_list (zp : Z) (sc : fp32) (X : list Z) : list fp32 := map (n_lane zp sc) X.

(* vmulq_f32 contract relation (NaN payload/sign of the result is not pinned down, see LaneBase.fp32_mul_ok) *)
Definition n_mul_ok (a b r : fp32) : Prop := fp32_mul_ok a b r.

(* lane relation of the kernel output: r is the vmulq_f32 result for input element x *)
Definition n_lane_ok (zp : Z) (sc : fp32) (x : Z) (r : fp32) : Prop :=
  n_mul_ok (n_cvt_s32_f32 (n_addw16 (- zp) x)) sc r.

Definition cvt_neon_rel (zp : Z) (sc : fp32) (X : list Z) (L : list fp32) : Prop :=
  cvt_rel (n_lane_ok zp sc) X L.

Definition cvt_pref_n (zp : Z) (sc : fp32) (X : list Z) (k : Z) (L : list fp32) : Prop :=
  cvt_pref (n_lane_ok zp sc) X k L.

Lemma cvt_pref_n_nil : forall zp sc X, cvt_pref_n zp sc X 0 nil.
Proof. intros. apply cvt_pref_nil. Qed.

Lemma cvt_pref_n_rel : forall zp sc X k L, cvt_pref_n zp sc X k L -> 0 <= k -> k <= Zlength X ->
  cvt_neon_rel zp sc (sublist 0 k X) L.
Proof. intros. exact (cvt_pref_rel _ _ _ _ H H0 H1). Qed.

Lemma cvt_pref_n_l4 : forall zp sc X k L a b c d,
  cvt_pref_n zp sc X k L ->
  n_lane_ok zp sc (Znth k X 0) a -> n_lane_ok zp sc (Znth (k + 1) X 0) b ->
  n_lane_ok zp sc (Znth (k + 2) X 0) c -> n_lane_ok zp sc (Znth (k + 3) X 0) d ->
  cvt_pref_n zp sc X (k + 4) (L ++ n_l4 a b c d).
Proof.
  intros zp sc X k L a b c d H Ha Hb Hc Hd.
  apply (cvt_pref_app _ _ _ _ _ 4 H); [lia | reflexivity |].
  intros j Hj.
  assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 3) as [E | [E | [E | E]]] by lia; subst j; simpl; rewrite ?Z.add_0_r; assumption.
Qed.

Lemma cvt_pref_n_l2 : forall zp sc X k L a b,
  cvt_pref_n zp sc X k L ->
  n_lane_ok zp sc (Znth k X 0) a -> n_lane_ok zp sc (Znth (k + 1) X 0) b ->
  cvt_pref_n zp sc X (k + 2) (L ++ n_l2 a b).
Proof.
  intros zp sc X k L a b H Ha Hb.
  apply (cvt_pref_app _ _ _ _ _ 2 H); [lia | reflexivity |].
  intros j Hj.
  assert (j = 0 \/ j = 1) as [E | E] by lia; subst j; simpl; rewrite ?Z.add_0_r; assumption.
Qed.

Lemma cvt_pref_n_l1 : forall zp sc X k L a,
  cvt_pref_n zp sc X k L -> n_lane_ok zp sc (Znth k X 0) a ->
  cvt_pref_n zp sc X (k + 1) (L ++ n_l1 a).
Proof.
  intros zp sc X k L a H Ha.
  apply (cvt_pref_app _ _ _ _ _ 1 H); [lia | reflexivity |].
  intros j Hj.
  assert (j = 0) as E by lia; subst j; simpl; rewrite ?Z.add_0_r; assumption.
Qed.
