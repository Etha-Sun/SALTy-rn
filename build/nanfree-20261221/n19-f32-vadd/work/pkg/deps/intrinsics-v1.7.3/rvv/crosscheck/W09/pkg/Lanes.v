(* VektoRvv.Lanes: lane functions of the RVV 1.0 intrinsic contracts used by the f32-velu RVV kernel
   (VLEN independent).  Each named function is the lane-wise meaning of one instruction; vector register contents
   are lists of lanes, the first `vl` lanes are defined by the function and the tail is arbitrary (tail agnostic).
   float lanes are binary32 (`fp32`); u32 / i32 / mask lanes are lists of Z.
   Floating-point environment: frm = RNE.  Every NaN-producing arithmetic operation yields the RISC-V canonical
   NaN 0x7fc00000 (RISC-V ISA manual, F extension, "NaN generation and propagation"). *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From SimpleC.SL Require Import Mem SeparationLogic.
Import ListNotations.
Open Scope Z_scope.

Definition rv_nan_pl : positive := 4194304%positive.
Lemma rv_nan_pl_valid : Binary.nan_pl 24 rv_nan_pl = true.
Proof. reflexivity. Qed.
Definition rv_nan : fp32 := @Binary.B754_nan 24 128 false rv_nan_pl rv_nan_pl_valid.
Definition rv_nan1 (_ : fp32) : { x : fp32 | Binary.is_nan 24 128 x = true } :=
  exist _ rv_nan (eq_refl : Binary.is_nan 24 128 rv_nan = true).
Definition rv_nan2 (_ _ : fp32) : { x : fp32 | Binary.is_nan 24 128 x = true } :=
  exist _ rv_nan (eq_refl : Binary.is_nan 24 128 rv_nan = true).
Definition rv_nan3 (_ _ _ : fp32) : { x : fp32 | Binary.is_nan 24 128 x = true } :=
  exist _ rv_nan (eq_refl : Binary.is_nan 24 128 rv_nan = true).

(* scalar lane operations, RNE *)
Definition rv_fadd (a b : fp32) : fp32 := Binary.Bplus 24 128 eq_refl eq_refl rv_nan2 mode_NE a b.
Definition rv_fsub (a b : fp32) : fp32 := Binary.Bminus 24 128 eq_refl eq_refl rv_nan2 mode_NE a b.
Definition rv_fmul (a b : fp32) : fp32 := Binary.Bmult 24 128 eq_refl eq_refl rv_nan2 mode_NE a b.
(* fused a*b + c, one rounding *)
Definition rv_ffma (a b c : fp32) : fp32 := Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE a b c.
(* fused a*b - c *)
Definition rv_ffms (a b c : fp32) : fp32 := Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE a b (Binary.Bopp 24 128 rv_nan1 c).
(* ordered less-than, false if either is NaN *)
Definition rv_flt (a b : fp32) : bool :=
  match Binary.Bcompare 24 128 a b with Some Lt => true | _ => false end.

Definition u32_mod : Z := 4294967296.
Definition u32_wrap (z : Z) : Z := z mod u32_mod.
Definition s32_of_u32 (z : Z) : Z := if Z_lt_dec z 2147483648 then z else z - u32_mod.
Definition u32_of_s32 (z : Z) : Z := z mod u32_mod.

(* prefix helpers: first vl lanes of the operands *)
Definition vmap1 {A B : Type} (f : A -> B) (vl : Z) (X : list A) : list B := map f (sublist 0 vl X).
Definition vmap2 {A B C : Type} (f : A -> B -> C) (vl : Z) (X : list A) (Y : list B) : list C :=
  map (fun p => f (fst p) (snd p)) (combine (sublist 0 vl X) (sublist 0 vl Y)).
Definition vmap3 {A B C D : Type} (f : A -> B -> C -> D) (vl : Z) (X : list A) (Y : list B) (W : list C) : list D :=
  map (fun p => f (fst p) (fst (snd p)) (snd (snd p))) (combine (sublist 0 vl X) (combine (sublist 0 vl Y) (sublist 0 vl W))).

(* vfmul.vf / vfmul.vv:  vd = vs2 * f ;  vd = vs1 * vs2 *)
Definition vfmul_vf (c : fp32) (vl : Z) (A : list fp32) : list fp32 := vmap1 (fun a => rv_fmul a c) vl A.
Definition vfmul_vv (vl : Z) (A B : list fp32) : list fp32 := vmap2 rv_fmul vl A B.
(* vfsub.vf:  vd = vs2 - f *)
Definition vfsub_vf (c : fp32) (vl : Z) (A : list fp32) : list fp32 := vmap1 (fun a => rv_fsub a c) vl A.
(* vfmv.v.f:  vd = splat f *)
Definition vfmv_v_f (c : fp32) (vl : Z) : list fp32 := repeat c (Z.to_nat vl).
(* vfslide1up.vf:  vd[0] = f ; vd[i] = vs2[i-1] (0 < i < vl) *)
Definition vfslide1up_vf (c : fp32) (vl : Z) (A : list fp32) : list fp32 := c :: sublist 0 (vl - 1) A.
(* vfmacc.vf (vd, f, vs2):  vd = f * vs2 + vd ;  vfmacc.vv (vd, vs1, vs2): vd = vs1 * vs2 + vd *)
Definition vfmacc_vf (c : fp32) (vl : Z) (D A : list fp32) : list fp32 := vmap2 (fun d a => rv_ffma c a d) vl D A.
Definition vfmacc_vv (vl : Z) (D A B : list fp32) : list fp32 := vmap3 (fun d a b => rv_ffma a b d) vl D A B.
(* vfmadd.vf (vd, f, vs2):  vd = vd * f + vs2 ;  vfmadd.vv (vd, vs1, vs2):  vd = vd * vs1 + vs2 *)
Definition vfmadd_vf (c : fp32) (vl : Z) (D A : list fp32) : list fp32 := vmap2 (fun d a => rv_ffma d c a) vl D A.
Definition vfmadd_vv (vl : Z) (D A B : list fp32) : list fp32 := vmap3 (fun d a b => rv_ffma d a b) vl D A B.
(* vfmsub.vf (vd, f, vs2):  vd = vd * f - vs2 *)
Definition vfmsub_vf (c : fp32) (vl : Z) (D A : list fp32) : list fp32 := vmap2 (fun d a => rv_ffms d c a) vl D A.

(* masks: lane = 1 / 0 *)
Definition b2z (b : bool) : Z := if b then 1 else 0.
Definition vmflt_vf (c : fp32) (vl : Z) (A : list fp32) : list Z := vmap1 (fun a => b2z (rv_flt a c)) vl A.
Definition vmslt_vx_i32 (c : Z) (vl : Z) (A : list Z) : list Z := vmap1 (fun a => b2z (Z.ltb a c)) vl A.
(* vfmerge.vfm (vs2, f, v0): lane = mask ? f : vs2 ;  vmerge.vvm (vs2, vs1, v0): lane = mask ? vs1 : vs2 *)
Definition vfmerge_vfm (c : fp32) (vl : Z) (A : list fp32) (M : list Z) : list fp32 :=
  vmap2 (fun a m => if Z.eqb m 0 then a else c) vl A M.
Definition vmerge_vvm (vl : Z) (A B : list fp32) (M : list Z) : list fp32 :=
  vmap3 (fun a b m => if Z.eqb m 0 then a else b) vl A B M.

(* whole-register reinterpretations (no vl) *)
Definition vreinterpret_f32_u32 (A : list fp32) : list Z := map bits_of_fp32 A.
Definition vreinterpret_u32_f32 (A : list Z) : list fp32 := map fp32_of_bits A.
Definition vreinterpret_f32_i32 (A : list fp32) : list Z := map (fun a => s32_of_u32 (bits_of_fp32 a)) A.

(* u32 integer lanes *)
Definition vsll_vx_u32 (sh : Z) (vl : Z) (A : list Z) : list Z := vmap1 (fun a => u32_wrap (Z.shiftl a sh)) vl A.
Definition vand_vx_u32 (m : Z) (vl : Z) (A : list Z) : list Z := vmap1 (fun a => Z.land a m) vl A.
Definition vadd_vv_u32 (vl : Z) (A B : list Z) : list Z := vmap2 (fun a b => u32_wrap (a + b)) vl A B.

(* vrgather.vv: lane j = idx_j < VLMAX ? src[idx_j] : 0 ; n is VLMAX of the register group *)
Definition vrgather_vv_f32 (n : Z) (vl : Z) (A : list fp32) (I : list Z) : list fp32 :=
  vmap1 (fun i => if Z_lt_dec i n then Znth i A fp32_zero else fp32_zero) vl I.

(* vsetvl, RVV 1.0 three-section model (VLMAX = N): avl <= N => vl = avl;
   N < avl < 2N => ceil(avl/2) <= vl <= N; avl >= 2N => vl = N *)
Definition vsetvl_rel (N avl vl : Z) : Prop :=
  (avl <= N /\ vl = avl) \/
  (N < avl /\ avl < 2 * N /\ avl <= 2 * vl /\ vl <= N) \/
  (2 * N <= avl /\ vl = N).

(* float register contents are stored as u32 bit lanes (QCP cannot type float array fields); FVec.full is the list-of-binary32 view *)
Import Snaive_C_Rules64.
Local Open Scope sac.
Module FVec.
Definition full (p n : Z) (L : list fp32) : Assertion := UIntArray.full p n (map bits_of_fp32 L).
End FVec.
