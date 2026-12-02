(* Scalar (one lane) named functions of the NEON intrinsic contracts used by qs8-vadd-minmax neon-ld64-u32.
   Each is proved equal to the corresponding lane of the list-level function of NeonLists.v, which is the function that is
   differentially tested against qemu-aarch64 (contracts/difftest).  Pure data movement (vld1 lane layout, vget_low/high, vmovl_s16,
   vcombine, vdup of a value already in range) is written directly in the contracts as lane copies. *)
Require Import ZArith List Lia.
Require Import LaneBase NeonLists.
Import ListNotations.
Open Scope Z_scope.

Definition nl_subl (x y : Z) : Z := swrap 16 (x - y).
Definition nl_mul (x y : Z) : Z := swrap 32 (x * y).
Definition nl_mla (a b c : Z) : Z := swrap 32 (a + nl_mul b c).
Definition nl_rshl (x c : Z) : Z := neon_rshl_s32_lane x c.
Definition nl_qmovn32 (x : Z) : Z := ssat 16 x.
Definition nl_qmovn16 (x : Z) : Z := ssat 8 x.
Definition nl_qadd16 (x y : Z) : Z := ssat 16 (x + y).
Definition nl_smax (x y : Z) : Z := Z.max x y.
Definition nl_smin (x y : Z) : Z := Z.min x y.

(* vreinterpret_u32_s8 / u16_s8 lane: little-endian pack of the unsigned bytes *)
Definition nl_u32 (a0 a1 a2 a3 : Z) : Z := pack_lanes 8 [uwrap 8 a0; uwrap 8 a1; uwrap 8 a2; uwrap 8 a3].
Definition nl_u16 (a0 a1 : Z) : Z := pack_lanes 8 [uwrap 8 a0; uwrap 8 a1].
(* vst1_lane_u32 / vst1_lane_u16: the bytes of the stored word, as int8 values *)
Definition nl_b4 (w : Z) : list Z := map (sgn 8) (lanes_of_word 8 4 w).
Definition nl_b2 (w : Z) : list Z := map (sgn 8) (lanes_of_word 8 2 w).
Definition nl_sel2 (lane a b : Z) : Z := if lane =? 0 then a else b.
Definition nl_sel8 (lane a0 a1 a2 a3 a4 a5 a6 a7 : Z) : Z := nth (Z.to_nat lane) [a0; a1; a2; a3; a4; a5; a6; a7] 0.
Definition nl_sel4 (lane a0 a1 a2 a3 : Z) : Z := nth (Z.to_nat lane) [a0; a1; a2; a3] 0.
Definition nl_l1 (a : Z) : list Z := [a].
Definition nl_l8 (a0 a1 a2 a3 a4 a5 a6 a7 : Z) : list Z := [a0; a1; a2; a3; a4; a5; a6; a7].
Definition nl_l16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Z) : list Z :=
  [a0; a1; a2; a3; a4; a5; a6; a7; a8; a9; a10; a11; a12; a13; a14; a15].
(* vext_s8(a, b, n) lane i *)
Definition nl_ext (n i a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Z) : Z :=
  nth (Z.to_nat (n + i)) [a0; a1; a2; a3; a4; a5; a6; a7; b0; b1; b2; b3; b4; b5; b6; b7] 0.

(* the value the NEON kernel computes for input bytes a (input_a) and b (input_b) under the parameters read from the struct *)
Definition nlane (azp bzp am bm sh ozp omin omax a b : Z) : Z :=
  nl_smin (nl_smax (nl_qmovn16 (nl_qadd16 (nl_qmovn32 (nl_rshl (nl_mla (nl_mul (nl_subl a azp) am) (nl_subl b bzp) bm) (- sh))) ozp)) omin) omax.

(* ---------- lane-by-lane agreement with NeonLists.v ---------- *)
Lemma nl_subl_ok : forall x y, neon_subl_s8 [x] [y] = [nl_subl x y]. Proof. reflexivity. Qed.
Lemma nl_mul_ok : forall x y, neon_mulq_s32 [x] [y] = [nl_mul x y]. Proof. reflexivity. Qed.
Lemma nl_mla_ok : forall a b c, neon_mlaq_s32 [a] [b] [c] = [nl_mla a b c]. Proof. reflexivity. Qed.
Lemma nl_rshl_ok : forall x c, neon_rshlq_s32 [x] [c] = [nl_rshl x c]. Proof. reflexivity. Qed.
Lemma nl_qmovn32_ok : forall x, neon_qmovn_s32 [x] = [nl_qmovn32 x]. Proof. reflexivity. Qed.
Lemma nl_qmovn16_ok : forall x, neon_qmovn_s16 [x] = [nl_qmovn16 x]. Proof. reflexivity. Qed.
Lemma nl_qadd16_ok : forall x y, neon_qaddq_s16 [x] [y] = [nl_qadd16 x y]. Proof. reflexivity. Qed.
Lemma nl_smax_ok : forall x y, neon_max_s8 [x] [y] = [nl_smax x y]. Proof. reflexivity. Qed.
Lemma nl_smin_ok : forall x y, neon_min_s8 [x] [y] = [nl_smin x y]. Proof. reflexivity. Qed.

Lemma nl_reinterpret_u32_ok : forall a0 a1 a2 a3 a4 a5 a6 a7,
  neon_reinterpret_u32_s8 [a0; a1; a2; a3; a4; a5; a6; a7] = [nl_u32 a0 a1 a2 a3; nl_u32 a4 a5 a6 a7].
Proof. reflexivity. Qed.
Lemma nl_reinterpret_u16_ok : forall a0 a1 a2 a3 a4 a5 a6 a7,
  neon_reinterpret_u16_s8 [a0; a1; a2; a3; a4; a5; a6; a7] =
  [nl_u16 a0 a1; nl_u16 a2 a3; nl_u16 a4 a5; nl_u16 a6 a7].
Proof. reflexivity. Qed.
Lemma nl_st1_lane_u32_ok : forall t0 t1, neon_st1_lane_u32 [t0; t1] 0 = nl_b4 (nl_sel2 0 t0 t1) /\ neon_st1_lane_u32 [t0; t1] 1 = nl_b4 (nl_sel2 1 t0 t1).
Proof. split; reflexivity. Qed.
Lemma nl_st1_lane_u16_ok : forall t0 t1 t2 t3, neon_st1_lane_u16 [t0; t1; t2; t3] 0 = nl_b2 (nl_sel4 0 t0 t1 t2 t3).
Proof. reflexivity. Qed.
Lemma nl_st1_lane_s8_ok : forall a0 a1 a2 a3 a4 a5 a6 a7 lane,
  neon_st1_lane_s8 [a0; a1; a2; a3; a4; a5; a6; a7] (Z.to_nat lane) = nl_l1 (nl_sel8 lane a0 a1 a2 a3 a4 a5 a6 a7).
Proof. reflexivity. Qed.
Lemma nl_ext_ok : forall n a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7, 0 <= n <= 8 ->
  neon_ext_s8 [a0; a1; a2; a3; a4; a5; a6; a7] [b0; b1; b2; b3; b4; b5; b6; b7] (Z.to_nat n) =
  map (fun i => nl_ext n i a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7) [0; 1; 2; 3; 4; 5; 6; 7].
Proof.
  intros n a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 H.
  assert (n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7 \/ n = 8) as Hc by lia.
  destruct Hc as [E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]; subst n; reflexivity.
Qed.
