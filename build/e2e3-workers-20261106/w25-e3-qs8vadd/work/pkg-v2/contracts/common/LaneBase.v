(* Shared lane arithmetic: signed/unsigned wrap, saturation, word<->lane packing (little endian). *)
Require Import ZArith List Lia.
Import ListNotations.
Open Scope Z_scope.

Definition uwrap (n x : Z) : Z := x mod 2^n.
Definition swrap (n x : Z) : Z := (x + 2^(n-1)) mod 2^n - 2^(n-1).
Definition ssat (n x : Z) : Z := Z.max (-(2^(n-1))) (Z.min (2^(n-1) - 1) x).

Fixpoint map2 {A B C : Type} (f : A -> B -> C) (l : list A) (m : list B) : list C :=
  match l, m with
  | a :: l', b :: m' => f a b :: map2 f l' m'
  | _, _ => []
  end.

Definition nrep {A : Type} (n : nat) (x : A) : list A := repeat x n.

(* A 32-bit word split into k lanes of w bits (unsigned, lane 0 = least significant). *)
Definition lanes_of_word (w : Z) (k : nat) (x : Z) : list Z :=
  map (fun i => (x / 2^(w * Z.of_nat i)) mod 2^w) (seq 0 k).

Fixpoint pack_lanes (w : Z) (l : list Z) : Z :=
  match l with
  | [] => 0
  | a :: l' => (a mod 2^w) + 2^w * pack_lanes w l'
  end.

Definition lanes_of_words (w : Z) (k : nat) (ws : list Z) : list Z :=
  flat_map (lanes_of_word w k) ws.

Fixpoint chunk {A : Type} (k : nat) (fuel : nat) (l : list A) : list (list A) :=
  match fuel with
  | O => []
  | S f => match l with [] => [] | _ => firstn k l :: chunk k f (skipn k l) end
  end.

Definition words_of_lanes (w : Z) (k : nat) (l : list Z) : list Z :=
  map (pack_lanes w) (chunk k (length l) l).

Definition sgn (n x : Z) : Z := swrap n x.
