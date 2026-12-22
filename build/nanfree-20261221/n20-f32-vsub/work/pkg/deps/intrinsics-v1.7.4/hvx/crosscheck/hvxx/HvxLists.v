(* List-level (whole-register) functions of the HVX intrinsic / polyfill contracts used by f32-vcopysign-hvx.
   An HVX_Vector (128-byte mode, __HVX_ARCH__ >= 66) holds 32 32-bit lanes; a lane is a bit pattern Z in [0,2^32)
   (lane j = bytes 4j..4j+3, little endian).  float lanes in memory are QCP binary32 values (fp32, NaN payload kept).
   Faithfulness evidence: differential test of every function below against the REAL instructions / the real XNNPACK
   wrappers under qemu-hexagon (proof/difftest/run_hvx.py).  Not a proof about the hardware. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From AvxX Require Import LaneBase AvxLists.
Import ListNotations.
Local Open Scope Z_scope.

(* Q6_V_vsplat_R(x): every 32-bit lane is the 32-bit pattern of x *)
Definition hvx_splat_list (x : Z) : list Z := agen 32 (fun _ => x mod M32).
(* Q6_V_vand_VV / Q6_V_vor_VV: bitwise on the 1024 bits = per 32-bit lane *)
Definition hvx_and_list (X Y : list Z) : list Z := amap2 Z.land 32 X Y.
Definition hvx_or_list (X Y : list Z) : list Z := amap2 Z.lor 32 X Y.
(* xnn_abs_f32 = Q6_V_vand_VV(a, Q6_V_vsplat_R(0x7FFFFFFF)) *)
Definition hvx_abs_list (X : list Z) : list Z := hvx_and_list X (hvx_splat_list 2147483647).
(* xnn_loadu_f32 / xnn_load_tail_f32 (both are a dereference of an HVX_UVector pointer): the 32 floats at ptr, as bit patterns *)
Definition hvx_loadu_list (L : list fp32) : list Z := agen 32 (fun j => bits32 (Znth j L (of32 0))).
(* xnn_storeu_f32 (an assignment through an HVX_UVector pointer): the 32 lanes as floats *)
Definition hvx_storeu_list (V : list Z) : list fp32 := agen 32 (fun j => of32 (Znth j V 0)).
(* xnn_store_tail_f32 = Q6_V_vstu_variable(output, n*4, v): the first n lanes, n*4 bytes, nothing else is written *)
Definition hvx_store_tail_list (n : Z) (V : list Z) : list fp32 := agen n (fun j => of32 (Znth j V 0)).

Lemma Zlength_hvx_splat_list : forall x, Zlength (hvx_splat_list x) = 32.
Proof. intros. unfold hvx_splat_list. rewrite Zlength_agen; lia. Qed.
Lemma Zlength_hvx_and_list : forall X Y, Zlength (hvx_and_list X Y) = 32.
Proof. intros. unfold hvx_and_list, amap2. rewrite Zlength_agen; lia. Qed.
Lemma Zlength_hvx_or_list : forall X Y, Zlength (hvx_or_list X Y) = 32.
Proof. intros. unfold hvx_or_list, amap2. rewrite Zlength_agen; lia. Qed.
Lemma Zlength_hvx_loadu_list : forall L, Zlength (hvx_loadu_list L) = 32.
Proof. intros. unfold hvx_loadu_list. rewrite Zlength_agen; lia. Qed.
Lemma Zlength_hvx_storeu_list : forall V, Zlength (hvx_storeu_list V) = 32.
Proof. intros. unfold hvx_storeu_list. rewrite Zlength_agen; lia. Qed.
Lemma Zlength_hvx_store_tail_list : forall n V, 0 <= n -> Zlength (hvx_store_tail_list n V) = n.
Proof. intros. unfold hvx_store_tail_list. rewrite Zlength_agen; lia. Qed.

(* The kernel's lane formula: or(and(sign, signmask), and(mag, 0x7FFFFFFF)) with signmask = splat(0x80000000)
   (xnn_abs_f32 = vand(a, vsplat(0x7FFFFFFF))). *)
Definition hvx_cs_lane (m s : Z) : Z := Z.lor (Z.land s 2147483648) (Z.land m 2147483647).
Definition hvx_cs_values (n : Z) (M S : list fp32) : list fp32 :=
  agen n (fun i => of32 (hvx_cs_lane (bits32 (Znth i M (of32 0))) (bits32 (Znth i S (of32 0))))).
