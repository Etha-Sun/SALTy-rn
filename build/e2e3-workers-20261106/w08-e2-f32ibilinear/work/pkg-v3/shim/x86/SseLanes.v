(* SSE intrinsic contract library (shared by every x86/SSE kernel of the package): the named Coq functions that the
   contracts of shim/x86/decls.h mention. Bit lanes (Z = bits of an fp32). A __m128 is the list of its 4 lanes.
   Faithfulness evidence: differential test against the real instructions (proof/difftest/sse_dt.c).
   Nothing is assumed here: only definitions. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
From IbSpec Require Import IbSpec.
Import ListNotations.
Local Open Scope Z_scope.

Definition sse_lane (x : fp32) : Z := bits_of_fp32 x.
Definition sse_f32 (z : Z) : fp32 := fp32_of_bits z.

(* _mm_loadu_ps(p): lanes p[0..3] (k = index of p in the source window F) *)
Definition sse_loadu_lanes (F : list fp32) (k : Z) : list Z :=
  lanes 4 (fun i => sse_lane (Znth (k + i) F fz)).
(* _mm_loadl_pi(a, w) with w an __m64 pointer: lanes 0,1 = w[0], w[1]; lanes 2,3 = a[2], a[3] *)
Definition sse_loadl_lanes (X : list Z) (Wl : list fp32) : list Z :=
  [sse_lane (Znth 0 Wl fz); sse_lane (Znth 1 Wl fz); Znth 2 X 0; Znth 3 X 0].
Definition sse_add_lanes (X Y : list Z) : list Z :=
  lanes 4 (fun i => sse_lane (fp32_add (sse_f32 (Znth i X 0)) (sse_f32 (Znth i Y 0)))).
Definition sse_sub_lanes (X Y : list Z) : list Z :=
  lanes 4 (fun i => sse_lane (fp32_sub (sse_f32 (Znth i X 0)) (sse_f32 (Znth i Y 0)))).
Definition sse_mul_lanes (X Y : list Z) : list Z :=
  lanes 4 (fun i => sse_lane (fp32_mul (sse_f32 (Znth i X 0)) (sse_f32 (Znth i Y 0)))).
(* _mm_unpacklo_ps(a, b) = [a0, b0, a1, b1]; _mm_movelh_ps(a, b) = [a0, a1, b0, b1]; _mm_movehl_ps(a, b) = [b2, b3, a2, a3] *)
Definition sse_unpacklo_lanes (X Y : list Z) : list Z := [Znth 0 X 0; Znth 0 Y 0; Znth 1 X 0; Znth 1 Y 0].
Definition sse_movelh_lanes (X Y : list Z) : list Z := [Znth 0 X 0; Znth 1 X 0; Znth 0 Y 0; Znth 1 Y 0].
Definition sse_movehl_lanes (X Y : list Z) : list Z := [Znth 2 Y 0; Znth 3 Y 0; Znth 2 X 0; Znth 3 X 0].
(* stores: the floats written to memory *)
Definition sse_storeu_vals (V : list Z) : list fp32 := lanes 4 (fun i => sse_f32 (Znth i V 0)).
Definition sse_storel_vals (V : list Z) : list fp32 := lanes 2 (fun i => sse_f32 (Znth i V 0)).
Definition sse_store_ss_vals (V : list Z) : list fp32 := lanes 1 (fun i => sse_f32 (Znth i V 0)).
