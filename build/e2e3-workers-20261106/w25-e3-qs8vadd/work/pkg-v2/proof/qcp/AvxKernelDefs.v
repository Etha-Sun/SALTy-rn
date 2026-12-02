(* Names used by the QCP annotations of the AVX2 kernel (contract, loop invariants).  Everything is defined from the
   proven per-lane / per-block models of proof/bridge (AvxBlocks, AvxBlocks16); no new semantics. *)
Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Require Import LaneBase AvxLists ElemBridge AvxBlocks AvxBlocks16.
Import ListNotations.
Open Scope Z_scope.

Definition av_params (bias am bm sh ozp omin omax : Z) : params :=
  {| p_azp := 0; p_bzp := 0; p_bias := bias; p_am := am; p_bm := bm; p_shift := sh;
     p_ozp := ozp; p_omin := omin; p_omax := omax |}.

(* kernel output for the input byte lists A, B (one byte per element) *)
Definition av_vadd (bias am bm sh ozp omin omax : Z) (A B : list Z) : list Z :=
  map2 (avx_lane (av_params bias am bm sh ozp omin omax)) A B.

(* loop invariant: the first k output bytes L are done *)
Definition av_pref (bias am bm sh ozp omin omax : Z) (A B : list Z) (k : Z) (L : list Z) : Prop :=
  L = firstn (Z.to_nat k) (av_vadd bias am bm sh ozp omin omax A B).

(* the 128-bit result of one 8-element step at offset i (tail loop), as a function of the 8-byte windows *)
Definition av_out8 (bias am bm sh ozp omin omax : Z) (A B : list Z) (i : Z) : list Z :=
  avx_block8 (av_params bias am bm sh ozp omin omax) (sublist i (i + 8) A) (sublist i (i + 8) B).

(* the 128-bit vector after the partial-store shifts of the tail (b = remaining batch size, 1..7) *)
Definition av_tv4 (V : list Z) (b : Z) : list Z :=
  if Z.eqb (Z.land b 4) 0 then V else avx_srli_epi64 V 32.
Definition av_tv (V : list Z) (b : Z) : list Z :=
  let v1 := av_tv4 V b in
  if Z.eqb (Z.land b 2) 0 then v1 else avx_srli_epi32 v1 16.

(* one 16-element step of the main loop, in the form the QCP symbolic execution produces it (windows i and j of A and B) *)
Definition av_out16 (bias am bm sh ozp omin omax : Z) (A B : list Z) (i j : Z) : list Z :=
  let p := av_params bias am bm sh ozp omin omax in
  let S0 := avx_vacc8 p (sublist i (i + 8) A) (sublist i (i + 8) B) in
  let S1 := avx_vacc8 p (sublist j (j + 8) A) (sublist j (j + 8) B) in
  let vo := avx_adds_epi16_256 (avx_packs_epi32_256 S0 S1) (avx_set1_epi16 (p_ozp p)) in
  let v := avx_shuffle_epi32 (avx_packs_epi16_128 (avx_cast256_128 vo) (avx_extracti128_hi vo))
             (Z.lor (Z.lor (Z.lor (Z.shiftl 3 6) (Z.shiftl 1 4)) (Z.shiftl 2 2)) 0) in
  avx_min_epi8 (avx_max_epi8 v (avx_set1_epi8 (p_omin p))) (avx_set1_epi8 (p_omax p)).

(* the three partial stores of the tail, as in avx_tail_bytes *)
Definition av_o1 (V : list Z) (b : Z) : list Z :=
  if negb (Z.eqb (Z.land b 4) 0) then avx_storeu_si32 V else [].
Definition av_o2 (V : list Z) (b : Z) : list Z :=
  if negb (Z.eqb (Z.land b 2) 0) then avx_storeu_si16 (av_tv4 V b) else [].
Definition av_o3 (V : list Z) (b : Z) : list Z :=
  if negb (Z.eqb (Z.land b 1) 0) then [sgn 8 (avx_extract_epi8 (av_tv V b) 0)] else [].
