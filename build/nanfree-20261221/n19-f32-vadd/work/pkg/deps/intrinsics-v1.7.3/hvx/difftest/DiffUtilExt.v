(* v1.7.0 additions to the differential-test support: 32-bit word dumps, definedness masks of partially initialised windows. *)
From Coq Require Import ZArith List String Ascii Bool.
From AUXLib Require Import ListLib.
From HvxLib Require Import HvxModel HvxExt.
From DiffT Require Import DiffUtil.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(* a string of 8-hex-digit words (the value of each word, most significant digit first) -> list of words *)
Fixpoint hex2words (s : string) : list Z :=
  match s with
  | String a (String b (String c (String d (String e (String f (String g (String h r))))))) =>
      (((((((hexd a * 16 + hexd b) * 16 + hexd c) * 16 + hexd d) * 16 + hexd e) * 16 + hexd f) * 16 + hexd g) * 16 + hexd h) :: hex2words r
  | _ => []
  end.

(* 0xA5A5A5A5: the sentinel word *)
Definition sentinelw (n : Z) : list Z := repeat 2779096485 (Z.to_nat n).

(* window of cells (option Z) from the buffer bytes and a definedness mask ('1' = defined): the cell value is the byte (u8 arrays) or its
   signed value (int8_t arrays, sg = true) *)
Fixpoint mask2S (bs : list Z) (m : string) (sg : bool) : list (option Z) :=
  match bs, m with
  | b :: bs', String c m' => (if Ascii.eqb c "1"%char then Some (if sg then hvx_s8 b else b) else None) :: mask2S bs' m' sg
  | _, _ => []
  end.
