(* C04 mathematical output functions. The layouts and physical tail-store
   observation follow the historical HwcProgramModel/HwcProgressModel.
   All intrinsic arithmetic is imported from the pinned unified v1.2 library.
   C-body refinement is a separate obligation, not supplied by this file. *)
From Coq Require Import ZArith List Bool Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Module N := NeonLib.NeonLib.
Module R := VektoRvv.RvvModel.

Definition ROMap := list (Z * fp32).
Definition OutState := Z -> option fp32.
Fixpoint get (F : ROMap) (p : Z) : fp32 :=
  match F with [] => fp32_of_bits 0 | (q,v)::rest => if p =? q then v else get rest p end.
Fixpoint ro_data (F : ROMap) : Assertion :=
  match F with [] => emp | (p,v)::rest => (p # Float |-> v) ** ro_data rest end.
Definition present F p := In (p,get F p) F.
Definition window F p n := 0 < p /\ 0 <= n /\ forall i, 0 <= i < n -> present F (p+4*i).
Definition footprint p n := 0 < p /\ 0 <= n /\ p+4*n <= 2^64.
Definition input_domain F input zero weights params H W top start finish channels :=
  0 < H /\ 0 < W /\ 0 < channels /\ 0 <= top <= 1 /\ 0 <= start < finish /\
  2*(finish-1)+1-top < H /\
  footprint input (3*H*W+3) /\ footprint zero (3*W+3) /\
  footprint weights (112*((channels+3)/4)) /\ footprint params 2 /\
  window F input (3*H*W+3) /\ window F zero (3*W+3) /\
  window F weights (112*((channels+3)/4)) /\ window F params 2.
(* MSG-02d: these are the actual extra reads of the original B, not a
   condition asserted to hold of all XNNPACK callers. *)
Definition b_prefix_domain F input zero H W :=
  footprint (input-12) (3*H*W+6) /\ footprint (zero-12) (3*W+6) /\
  window F (input-12) (3*H*W+6) /\ window F (zero-12) (3*W+6).
Definition output_layout (output hs cs H W channels finish : Z) :=
  0 < output /\ 4*((W+1)/2) <= hs /\ finish*hs <= cs /\
  output+(channels-1)*cs+(finish-1)*hs+4*((W+1)/2) <= 2^64.
Definition output_owned (owned : list Z) output hs cs channels start finish ow :=
  NoDup owned /\ forall c y x, 0 <= c < channels -> start <= y < finish -> 0 <= x < ow ->
    In (output+c*cs+y*hs+4*x) owned.
Fixpoint out_data (owned : list Z) (O : OutState) : Assertion :=
  match owned with
  | [] => emp
  | p::rest => (match O p with Some v => p # Float |-> v | None => p # Float |->_ end) ** out_data rest O
  end.
Local Close Scope sac.

Definition row_base input zero H W row :=
  if (row <? 0) || (H <=? row) then zero else input+12*row*W.
Definition weight_bits F weights block lane dx ci ky :=
  bits_of_fp32 (get F (weights+4*(112*block+4+(dx*9+ci*3+ky)*4+lane))).
Definition image_bits F input zero H W top y x dx ci ky :=
  let col := 2*x+dx-1 in
  if col <? 0 then 0 else
  bits_of_fp32 (get F (row_base input zero H W (2*y-top+ky)+4*(3*col+ci))).

Definition Tap := (Z*Z*Z)%type. (* dx, ci, ky *)
Definition order_A : list Tap :=
  flat_map (fun dx => flat_map (fun ci => map (fun ky => (Z.of_nat dx,Z.of_nat ci,Z.of_nat ky)) (seq 0 3)) (seq 0 3)) (seq 0 3).
Definition order_B : list Tap :=
  flat_map (fun ky => flat_map (fun dx => map (fun ci => (Z.of_nat dx,Z.of_nat ci,Z.of_nat ky)) (seq 0 3)) (seq 0 3)) (seq 0 3).
Definition step_A F input zero weights H W top y x block lane acc (t : Tap) :=
  let '(dx,ci,ky) := t in
  if W <=? 2*x+dx-1 then acc else
  N.nl_fma acc (weight_bits F weights block lane dx ci ky)
    (image_bits F input zero H W top y x dx ci ky).
(* Original B compares 32-bit signed indices, including for very large W;
   no INT32 bound is silently imposed. *)
Definition s32 z := let b := z mod 2^32 in if b <? 2^31 then b else b-2^32.
Definition b_mask W col := (0 <=? s32 col) && (s32 col <? s32 W).
Definition step_B F input zero weights H W top y x block lane acc (t : Tap) :=
  let '(dx,ci,ky) := t in
  let col := 2*x+dx-1 in
  let sample := if b_mask W col then
    bits_of_fp32 (get F (row_base input zero H W (2*y-top+ky)+4*(3*col+ci))) else 0 in
  R.rv_ffma (weight_bits F weights block lane dx ci ky) sample acc.
Definition pixel_A F input zero weights H W top y x block lane lo hi :=
  let bias := bits_of_fp32 (get F (weights+4*(112*block+lane))) in
  N.nl_fmin (N.nl_fmax
    (fold_left (step_A F input zero weights H W top y x block lane) order_A bias) lo) hi.
Definition pixel_B F input zero weights H W top y x block lane lo hi :=
  let bias := bits_of_fp32 (get F (weights+4*(112*block+lane))) in
  R.rv_fmin (R.rv_fmax
    (fold_left (step_B F input zero weights H W top y x block lane) order_B bias) lo) hi.
Definition effective_lane channels c :=
  if (c =? channels-1) && negb (channels mod 4 =? 0) then 3 else c mod 4.
Definition result_A F input zero weights H W top channels c y x lo hi :=
  pixel_A F input zero weights H W top y x (c/4) (effective_lane channels c) lo hi.
Definition result_B F input zero weights H W top channels c y x lo hi :=
  pixel_B F input zero weights H W top y x (c/4) (effective_lane channels c) lo hi.

Definition final_state (pixel : Z->Z->Z->Z) (O : OutState)
    output hs cs channels start finish ow : OutState := fun p =>
  let d:=p-output in let c:=d/cs in let r:=d mod cs in let y:=r/hs in let b:=r mod hs in
  if (0<=?d) && (0<=?c) && (c<?channels) && (start<=?y) && (y<?finish) &&
     (0<=?b) && (b mod 4 =? 0) && (b<?4*ow)
  then Some (fp32_of_bits (pixel c y (b/4))) else O p.
Definition named_A F O input zero weights output H W top channels hs cs start finish lo hi :=
  final_state (fun c y x => result_A F input zero weights H W top channels c y x lo hi)
    O output hs cs channels start finish ((W+1)/2).
Definition named_B F O input zero weights output H W top channels hs cs start finish lo hi :=
  final_state (fun c y x => result_B F input zero weights H W top channels c y x lo hi)
    O output hs cs channels start finish ((W+1)/2).

Definition fp_related (x y : fp32) : Prop := fp32_eq x y \/ (fp32_isNaN x /\ fp32_isNaN y).
Definition state_related (A B : OutState) : Prop := forall p,
  match A p, B p with
  | None,None => True
  | Some x,Some y => fp_related x y
  | _,_ => False
  end.
Definition written output hs cs channels start finish ow p : bool :=
  let d:=p-output in let c:=d/cs in let r:=d mod cs in let y:=r/hs in let b:=r mod hs in
  (0<=?d) && (0<=?c) && (c<?channels) && (start<=?y) && (y<?finish) &&
  (0<=?b) && (b mod 4 =? 0) && (b<?4*ow).
Definition unwritten_frame (O OA : OutState) output hs cs channels start finish ow : Prop :=
  forall p, written output hs cs channels start finish ow p = false -> OA p = O p.

Lemma schedule_lengths : length order_A = 27%nat /\ length order_B = 27%nat.
Proof. split; reflexivity. Qed.
Print Assumptions schedule_lengths.
