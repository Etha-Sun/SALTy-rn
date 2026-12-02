(* VmcSpec: functional specification of f32-vmulcaddc-minmax (rows x channels, packed weights with channel tile 4).
   Reference semantics = the RVV lane model of the unified library (RvvModel); the x86 SSE kernel is related to it
   up to the observation relation (numeric equality or both NaN). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Local Open Scope Z_scope.

(* the observation relation is defined in spec/observation.v (same_value, opt_related, mem_related) *)
From VektoSpec Require Export observation.

(* ---------------------------------------------------------------- lanes *)
Definition fz : fp32 := fp32_of_bits 0.

(* mul, then add (two roundings, no fma), then max with the lower bound, then min with the upper bound *)
Definition ref_lane (x s b lo hi : Z) : Z :=
  rv_fmin (rv_fmax (rv_fadd (rv_fmul x s) b) lo) hi.

(* row r, channel j (floats); is_f = input stride in floats; weights: tile j/4 holds 4 scales then 4 biases *)
Definition vm_lane_bits (X W : list fp32) (lo hi : fp32) (is_f r j : Z) : Z :=
  ref_lane (bits_of_fp32 (Znth (r * is_f + j) X fz))
           (bits_of_fp32 (Znth (8 * (j / 4) + j mod 4) W fz))
           (bits_of_fp32 (Znth (8 * (j / 4) + 4 + j mod 4) W fz))
           (bits_of_fp32 lo) (bits_of_fp32 hi).
Definition vm_val (X W : list fp32) (lo hi : fp32) (is_f r j : Z) : fp32 := fp32_of_bits (vm_lane_bits X W lo hi is_f r j).

(* lanes j0 .. j0+vl-1 of row r, as register lanes *)
Definition vm_vec (X W : list fp32) (lo hi : fp32) (is_f r j0 vl : Z) : list Z :=
  vgen vl (fun j => vm_lane_bits X W lo hi is_f r (j0 + j)).

(* progress inside the row pair p: row 2p has channels [0, jd0) finished, row 2p+1 has [0, jd1); pairs < p are finished *)
Definition vm_done2 (p jd0 jd1 r j : Z) : bool :=
  (r / 2 <? p) || ((r =? 2 * p) && (j <? jd0)) || ((r =? 2 * p + 1) && (j <? jd1)).

(* generic output-memory state: val r j = the value of row r, channel j *)
Definition g_cell (val : Z -> Z -> fp32) (cf os p jd0 jd1 k : Z) : option fp32 :=
  let r := k / os in
  let j := k mod os in
  if (j <? cf) && vm_done2 p jd0 jd1 r j then Some (val r j) else None.
Definition g_mem (val : Z -> Z -> fp32) (cf os nout p jd0 jd1 : Z) : list (option fp32) :=
  map (g_cell val cf os p jd0 jd1) (Zseq 0 (Z.to_nat nout)).

Definition vm_mem2 (X W : list fp32) (lo hi : fp32) (cf is_f os_f nout p jd0 jd1 : Z) : list (option fp32) :=
  g_mem (vm_val X W lo hi is_f) cf os_f nout p jd0 jd1.
Definition vm_mem (X W : list fp32) (lo hi : fp32) (cf is_f os_f nout p jd : Z) : list (option fp32) :=
  vm_mem2 X W lo hi cf is_f os_f nout p jd jd.

(* the result of the whole call on R rows: every pair finished *)
Definition vm_final (X W : list fp32) (lo hi : fp32) (R cf is_f os_f nout : Z) : list (option fp32) :=
  vm_mem X W lo hi cf is_f os_f nout ((R + 1) / 2) 0.

(* sublist of an option list (monomorphic, usable in QCP annotations) *)
Definition msub (a b : Z) (l : list (option fp32)) : list (option fp32) := sublist a b l.

(* ---------------------------------------------------------------- loop bookkeeping (opaque to the QCP linear solver) *)
Definition vm_alias (r : Z) : Z := if r <? 2 then 1 else 0.        (* last row pair of an odd row count: i1 = i0, o1 = o0 *)
Definition vm_pos (r : Z) : Z := if r <? 1 then 0 else 1.
Definition vm_doz (a b : Z) : Z := if b <? a then a - b else 0.
Definition vm_nn (a : fp32) : Prop := RvvModel.isnan32 (bits_of_fp32 a) = false.
Definition vdiv2 (z : Z) : Z := z / 2.
Definition vdiv16 (z : Z) : Z := z / 16.
Definition vdiv4 (z : Z) : Z := z / 4.
Definition vdivs (a b : Z) : Z := a / b.
Definition none_all (n : Z) : list (option fp32) := repeat None (Z.to_nat n).
Definition some_all (l : list fp32) : list (option fp32) := map (@Some fp32) l.
Definition mapp (a b : list (option fp32)) : list (option fp32) := a ++ b.

(* ghost carrier: a zero-length mixed array whose list argument binds a ghost quantity in loop invariants *)
Definition vm_ghost (q : Z) : list (option fp32) := nil.

(* opaque statement form of the memory equation (used in loop invariants) *)
Definition vm_st (L : list (option fp32)) (X W : list fp32) (lo hi : fp32) (cf isf osf nout p jd0 jd1 : Z) : Prop :=
  L = vm_mem2 X W lo hi cf isf osf nout p jd0 jd1.
