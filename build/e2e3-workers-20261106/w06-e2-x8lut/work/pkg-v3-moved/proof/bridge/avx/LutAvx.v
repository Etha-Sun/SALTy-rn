(* Kernel-level model of xnn_x8_lut_ukernel__avx2_u128 (table vectors, 16-stage chain, tail), built from the named lane functions of
   contracts/AvxModel.v.  These are proof-level definitions, not part of the intrinsic contract library. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From AvxL Require Import AvxModel.
Import ListNotations.
Open Scope Z_scope.

(* 16-byte table vector j (as 64-bit word h = 0,1): vtable_j of the C source, as a function of the 256-byte table TB *)
Definition tw_lo (TB : list Z) (j h : Z) : Z :=
  if j <? 1 then av_ldw TB (8 * h)
  else av_xor (av_ldw TB (16 * (j - 1) + 8 * h)) (av_ldw TB (16 * j + 8 * h)).
Definition tw (TB : list Z) (j h : Z) : Z :=
  if j <? 8 then tw_lo TB j h
  else av_xor (av_xor (av_ldw TB (16 * (j - 1) + 8 * h)) (av_ldw TB (16 * j + 8 * h))) (tw_lo TB (j - 8) h).

Definition off8 : Z := av_set1_8 16.
Fixpoint wst (TB : list Z) (n : nat) (k x acc : Z) : Z :=
  match n with
  | O => acc
  | S n' =>
      let x' := if k <=? 8 then av_sub8 x off8 else av_subs8 x off8 in
      wst TB n' (k + 1) x' (av_xor acc (av_pshufb (tw TB k 0) (tw TB k 1) x'))
  end.
Definition W16 (TB : list Z) (x : Z) : Z :=
  wst TB 15%nat 1 x (av_pshufb (tw TB 0 0) (tw TB 0 1) x).

(* 64-bit word h (0,1) of 16-byte table vector j: vt_j of the C source (before the xor cascade) *)
Definition vtw (TB : list Z) (j h : Z) : Z := av_ldw TB (16 * j + 8 * h).

(* tail model: final vx word after the 15 offset-subtract steps, input word of the OOB 16-byte load, vy words after the 8/4/2/1 store stages *)
Fixpoint xst (n : nat) (k x : Z) : Z :=
  match n with
  | O => x
  | S n' => xst n' (k + 1) (if k <=? 8 then av_sub8 x off8 else av_subs8 x off8)
  end.
Definition XF (x : Z) : Z := xst 15%nat 1 x.

Definition xin (A : list Z) (k N h : Z) : Z := av_ldw (sublist 0 16 (sublist k N A)) (8 * h).

Definition tv1 (p : Z * Z) (b : Z) : Z * Z := if Z.land b 8 =? 0 then p else (snd p, snd p).
Definition tv2 (p : Z * Z) (b : Z) : Z * Z := if Z.land b 4 =? 0 then p else (av_srli64 (fst p) 32, av_srli64 (snd p) 32).
Definition tv3 (p : Z * Z) (b : Z) : Z * Z := if Z.land b 2 =? 0 then p else (av_srli32x2 (fst p) 16, av_srli32x2 (snd p) 16).
Definition tvp (Y0 Y1 b s : Z) : Z * Z :=
  let p0 := (Y0, Y1) in let p1 := tv1 p0 b in let p2 := tv2 p1 b in let p3 := tv3 p2 b in
  if s <=? 0 then p0 else if s =? 1 then p1 else if s =? 2 then p2 else p3.
Definition tv (Y0 Y1 b s h : Z) : Z := if h =? 0 then fst (tvp Y0 Y1 b s) else snd (tvp Y0 Y1 b s).
