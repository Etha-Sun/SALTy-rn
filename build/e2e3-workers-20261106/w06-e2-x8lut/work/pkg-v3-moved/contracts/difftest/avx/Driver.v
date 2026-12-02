(* Differential-test driver: evaluates the named lane functions of AvxModel.v on deterministic inputs.
   Each Compute prints a list of rows (inputs, outputs); mk_model.py turns them into model.txt. *)
From Coq Require Import ZArith List.
From Coq Require Import String.
From AvxL Require Import AvxModel.
Import ListNotations.
Open Scope Z_scope.

Set Printing Width 1000000.

(* splitmix64, stateless: R t i is the i-th pseudo-random 64-bit value of stream t *)
Definition M64 : Z := 2^64.
Definition sm (s : Z) : Z :=
  let z := (s + 0x9E3779B97F4A7C15) mod M64 in
  let z := ((Z.lxor z (Z.shiftr z 30)) * 0xBF58476D1CE4E5B9) mod M64 in
  let z := ((Z.lxor z (Z.shiftr z 27)) * 0x94D049BB133111EB) mod M64 in
  Z.lxor z (Z.shiftr z 31).
Definition R (t i : Z) : Z := sm (t * 2^40 + i).

Definition rng (n : Z) : list Z := map Z.of_nat (seq 0 (Z.to_nat n)).
Definition NR : Z := 20000.

Definition rep (v : Z) : Z := v * 0x0101010101010101.
Definition pk (f : Z -> Z) : Z :=
  f 0 + 256 * f 1 + 65536 * f 2 + 2^24 * f 3 + 2^32 * f 4 + 2^40 * f 5 + 2^48 * f 6 + 2^56 * f 7.
Definition BS : list Z := [0; 1; 0x7f; 0x80; 0x81; 0xff; 0x7e; 0xfe].
(* word whose bytes are drawn from the boundary byte set BS *)
Definition bwd (t k : Z) : Z := pk (fun i => nth (Z.to_nat (R t (8 * k + i) mod 8)) BS 0).
(* shuffle-index word: mostly 0..15, sometimes >= 0x80, sometimes 16..31 *)
Definition iwd (t k : Z) : Z := pk (fun i =>
  let r := R t (8 * k + i) in
  if (r mod 8 =? 0) then 128 + (r / 8) mod 128
  else if ((r / 8) mod 4 =? 0) then 16 + (r / 32) mod 112
  else (r / 32) mod 16).
Definition rw (t k : Z) : Z := R t k.
Definition setb (w j v : Z) : Z := w - (wb w j) * 2^(8 * j) + v * 2^(8 * j).

Definition BW : list Z :=
  [0; M64 - 1; 0x8080808080808080; 0x7f7f7f7f7f7f7f7f; 0x0101010101010101; 1; 0x80; 0xff; 2^63; 2^63 - 1;
   0xff00ff00ff00ff00; 0x00ff00ff00ff00ff; 0x0123456789abcdef; 0xfedcba9876543210; 0xffffffff; 0xffffffff00000000].

Definition row := (list Z * list Z)%type.

(* ---- binary word functions ---- *)
Definition P2 : list (Z * Z)%type :=
  list_prod BW BW
  ++ map (fun k => (rw 1 (2 * k), rw 1 (2 * k + 1))) (rng NR)
  ++ map (fun k => (bwd 2 (2 * k), bwd 2 (2 * k + 1))) (rng 6000)
  ++ flat_map (fun a => map (fun b => (rep a, rep b)) (rng 256)) (rng 256).
Definition run2 (f : Z -> Z -> Z) : list row := map (fun p => ([fst p; snd p], [f (fst p) (snd p)])) P2.

(* ---- set1_8: char argument -128..255 plus 16 and random ---- *)
Definition S1 : list Z := map (fun k => k - 128) (rng 384) ++ [16]
  ++ map (fun k => (rw 3 k) mod 384 - 128) (rng NR).
Definition run_set1 : list row := map (fun v => ([v], [av_set1_8 v])) S1.

(* ---- shifts ---- *)
Definition SH (nmax : Z) (t : Z) : list (Z * Z)%type :=
  list_prod BW (rng nmax)
  ++ map (fun k => (rw t (2 * k), (rw t (2 * k + 1)) mod nmax)) (rng NR)
  ++ flat_map (fun n => map (fun k => (bwd (t + 1) k, n)) (rng 100)) (rng nmax).
Definition run_srli64 : list row := map (fun p => ([fst p; snd p], [av_srli64 (fst p) (snd p)])) (SH 64 4).
Definition run_srli32 : list row := map (fun p => ([fst p; snd p], [av_srli32x2 (fst p) (snd p)])) (SH 32 6).

(* ---- extract_epi8 ---- *)
Definition EX : list (Z * Z * Z)%type :=
  map (fun k => (rw 8 (2 * k), rw 8 (2 * k + 1), (rw 9 k) mod 16)) (rng NR)
  ++ flat_map (fun imm => map (fun v =>
       let lo := rw 10 (256 * imm + v) in let hi := rw 11 (256 * imm + v) in
       if imm <? 8 then (setb lo imm v, hi, imm) else (lo, setb hi (imm - 8) v, imm)) (rng 256)) (rng 16)
  ++ flat_map (fun imm => map (fun p => (fst p, snd p, imm)) (list_prod BW BW)) (rng 16).
Definition run_ext8 : list row := map (fun c => let '(lo, hi, imm) := c in ([lo; hi; imm], [av_ext8 lo hi imm])) EX.

(* ---- pshufb: 128-bit (lo hi b0 b1 -> 2 words); 256-bit per lane (lo0 hi0 lo1 hi1 b0 b1 b2 b3 -> 4 words) ---- *)
Definition IDX : list (Z * Z)%type :=
  map (fun k => (rw 12 (2 * k), rw 12 (2 * k + 1))) (rng NR)
  ++ map (fun k => (iwd 13 (2 * k), iwd 13 (2 * k + 1))) (rng NR)
  ++ map (fun v => (pk (fun i => (v + i) mod 256), pk (fun i => (v + 8 + i) mod 256))) (rng 256)
  ++ list_prod BW BW.
Definition run_pshufb128 : list row :=
  map (fun kp => let '(k, (b0, b1)) := kp in
        let lo := rw 14 k in let hi := rw 15 k in
        ([lo; hi; b0; b1], [av_pshufb lo hi b0; av_pshufb lo hi b1]))
      (combine (rng (Z.of_nat (List.length IDX))) IDX).
Definition run_pshufb256 : list row :=
  map (fun kp => let '(k, ((b0, b1), (b2, b3))) := kp in
        let lo0 := rw 16 k in let hi0 := rw 17 k in let lo1 := rw 18 k in let hi1 := rw 19 k in
        ([lo0; hi0; lo1; hi1; b0; b1; b2; b3],
         [av_pshufb lo0 hi0 b0; av_pshufb lo0 hi0 b1; av_pshufb lo1 hi1 b2; av_pshufb lo1 hi1 b3]))
      (combine (rng (Z.of_nat (List.length IDX))) (combine IDX (tl IDX ++ [hd (0, 0) IDX]))).

(* ---- loads: L = 48 bytes, i = 0..16; outputs = av_ldw L (i + 8 j), j = 0..3 ---- *)
Definition LB (k : Z) : list Z :=
  if k <? 6 then repeat (nth (Z.to_nat k) [0; 255; 128; 127; 1; 254] 0) 48
  else if k <? 7 then map (fun j => j) (rng 48)
  else map (fun j => (R 20 (64 * k + j)) mod 256) (rng 48).
Definition run_ldw : list row :=
  map (fun k => let L := LB k in let i := (rw 21 k) mod 17 in
        let i := if k <? 17 then k else i in
        (L ++ [i], [av_ldw L i; av_ldw L (i + 8); av_ldw L (i + 16); av_ldw L (i + 24)]))
      (rng NR).

(* ---- stores ---- *)
Definition W1 : list Z := BW ++ map (fun k => rw 22 k) (rng NR).
Definition run_bytes : list row := map (fun w => ([w], av_bytes w ++ firstn 4 (av_bytes w) ++ firstn 2 (av_bytes w))) W1.
Definition W2 : list (Z * Z)%type := list_prod BW BW ++ map (fun k => (rw 23 (2 * k), rw 23 (2 * k + 1))) (rng NR).
Definition run_w2 : list row := map (fun p => ([fst p; snd p], av_w2 (fst p) (snd p))) W2.
Definition W4 : list (Z * Z * Z * Z)%type :=
  map (fun k => (nth (Z.to_nat (k mod 16)) BW 0, nth (Z.to_nat ((k / 16) mod 16)) BW 0,
                 nth (Z.to_nat (k mod 7)) BW 0, nth (Z.to_nat ((k / 7) mod 16)) BW 0)) (rng 512)
  ++ map (fun k => (rw 24 (4 * k), rw 24 (4 * k + 1), rw 24 (4 * k + 2), rw 24 (4 * k + 3))) (rng NR).
Definition run_w4 : list row := map (fun c => let '(a, b, c0, d) := c in ([a; b; c0; d], av_w4 a b c0 d)) W4.

(* ---- pure word permutations (contract shapes; no named function in AvxModel.v) ---- *)
Definition bcast (a0 a1 : Z) : list Z := [a0; a1; a0; a1].
Definition cast (a0 a1 a2 a3 : Z) : list Z := [a0; a1].
Definition unpackhi (a0 a1 b0 b1 : Z) : list Z := [a1; b1].
Definition Q4 : list (Z * Z * Z * Z)%type :=
  map (fun k => (nth (Z.to_nat (k mod 16)) BW 0, nth (Z.to_nat ((k / 16) mod 16)) BW 0,
                 nth (Z.to_nat ((k / 256) mod 16)) BW 0, nth (Z.to_nat ((k * 7 + 3) mod 16)) BW 0)) (rng 256)
  ++ map (fun k => (rw 25 (4 * k), rw 25 (4 * k + 1), rw 25 (4 * k + 2), rw 25 (4 * k + 3))) (rng NR).
Definition run_bcast : list row := map (fun c => let '(a, b, _, _) := c in ([a; b], bcast a b)) Q4.
Definition run_cast : list row := map (fun c => let '(a, b, c0, d) := c in ([a; b; c0; d], cast a b c0 d)) Q4.
Definition run_unpackhi : list row := map (fun c => let '(a, b, c0, d) := c in ([a; b; c0; d], unpackhi a b c0 d)) Q4.

Compute "@@xor"%string.          Compute (run2 av_xor).
Compute "@@sub8"%string.         Compute (run2 av_sub8).
Compute "@@subs8"%string.        Compute (run2 av_subs8).
Compute "@@set1_8"%string.       Compute run_set1.
Compute "@@srli64"%string.       Compute run_srli64.
Compute "@@srli32x2"%string.     Compute run_srli32.
Compute "@@ext8"%string.         Compute run_ext8.
Compute "@@pshufb128"%string.    Compute run_pshufb128.
Compute "@@pshufb256"%string.    Compute run_pshufb256.
Compute "@@ldw"%string.          Compute run_ldw.
Compute "@@bytes"%string.        Compute run_bytes.
Compute "@@w2"%string.           Compute run_w2.
Compute "@@w4"%string.           Compute run_w4.
Compute "@@bcast"%string.        Compute run_bcast.
Compute "@@cast"%string.         Compute run_cast.
Compute "@@unpackhi"%string.     Compute run_unpackhi.
