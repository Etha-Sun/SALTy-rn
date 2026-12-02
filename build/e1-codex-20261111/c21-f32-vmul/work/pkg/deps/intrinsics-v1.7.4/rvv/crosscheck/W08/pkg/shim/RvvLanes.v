(* RVV intrinsic contract library (shared by every RVV kernel of the package): the named Coq functions that the
   contracts of shim/rvv/decls.h.in mention. Bit lanes (Z = bits of an fp32), written lanes 0..vl-1 only.
   Faithfulness evidence: differential test against the real instructions (proof/difftest/rvv_dt.c).
   Nothing is assumed here: only definitions. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
From IbSpec Require Import IbSpec.
Import ListNotations.
Local Open Scope Z_scope.

(* ---- RVV 1.0 vsetvl (three-section model), VLMAX = N ---- *)
Definition vsetvl_rel (N avl vl : Z) : Prop :=
  (avl <= N /\ vl = avl) \/
  (N < avl /\ avl < 2 * N /\ avl <= 2 * vl /\ vl <= N) \/
  (2 * N <= avl /\ vl = N).

(* ---- named functions of the intrinsic contracts (bit lanes, tail excluded) ---- *)
Definition f32_of_lane (z : Z) : fp32 := fp32_of_bits z.
Definition lane_of_f32 (x : fp32) : Z := bits_of_fp32 x.
Definition vle_lanes (vl k : Z) (F : list fp32) : list Z :=
  lanes vl (fun i => lane_of_f32 (Znth (k + i) F fz)).
Definition vsub_lanes (vl : Z) (A B : list Z) : list Z :=
  lanes vl (fun i => lane_of_f32 (fp32_sub (f32_of_lane (Znth i A 0)) (f32_of_lane (Znth i B 0)))).
Definition vadd_lanes (vl : Z) (A B : list Z) : list Z :=
  lanes vl (fun i => lane_of_f32 (fp32_add (f32_of_lane (Znth i A 0)) (f32_of_lane (Znth i B 0)))).
Definition vmulf_lanes (vl : Z) (A : list Z) (s : fp32) : list Z :=
  lanes vl (fun i => lane_of_f32 (fp32_mul (f32_of_lane (Znth i A 0)) s)).
Definition vse_vals (vl : Z) (A : list Z) : list fp32 :=
  lanes vl (fun i => f32_of_lane (Znth i A 0)).
