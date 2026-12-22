(* Support for the generated differential-test checkers: hex strings -> byte lists, list equality, buffer splice. *)
From Coq Require Import ZArith List String Ascii Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From HvxLib Require Import HvxModel HvxMem.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition hexd (c : ascii) : Z :=
  let n := Z.of_nat (Ascii.nat_of_ascii c) in if n <? 58 then n - 48 else n - 87.

Fixpoint hex2bytes (s : string) : list Z :=
  match s with
  | String a (String b r) => (hexd a * 16 + hexd b) :: hex2bytes r
  | _ => []
  end.

Fixpoint lbeq (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => Z.eqb x y && lbeq a' b'
  | _, _ => false
  end.

(* base with the bytes bs written at offset off *)
Definition put (base : list Z) (off : Z) (bs : list Z) : list Z :=
  sublist 0 off base ++ bs ++ sublist (off + Zlength bs) (Zlength base) base.

Definition sentinel (n : Z) : list Z := repeat 165 (Z.to_nat n).

(* a byte buffer viewed as 32-bit float / int elements *)
Definition buf_f32 (b : list Z) : list fp32 := hgen (Zlength b / 4) (fun j => of32 (hvx_word b j)).
Definition buf_i32 (b : list Z) : list Z := hgen (Zlength b / 4) (fun j => s32 (hvx_word b j)).

(* Behaviour of the XNNPACK polyfill Q6_V_vstu_variable(addr, 0, v): outside the library contract (Require 1 <= n), recorded here as the
   observed hardware behaviour: vsetq2(left_off + 0) = vsetq2(0) selects all 128 lanes when addr is 128-aligned, so the whole vector is
   written; for any other address nothing is written. *)
Definition vstu0_effect (off : Z) (v : list Z) : list Z := if off mod 128 =? 0 then v else [].
