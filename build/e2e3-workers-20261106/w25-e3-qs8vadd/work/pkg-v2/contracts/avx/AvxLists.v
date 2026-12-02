(* x86 (SSE/AVX2) intrinsics used by qs8-vadd-minmax avx2-mul32-ld64-u16, as named Coq functions.
   A vector is a list of 32-bit words (unsigned, little endian) - 8 words for __m256i, 4 for __m128i.
   Byte buffers are lists of int8 values (-128..127). Scalars are the C-typed (signed) values. *)
Require Import ZArith List Lia.
Require Import LaneBase.
Import ListNotations.
Open Scope Z_scope.

Definition avx_set1_epi32 (v : Z) : list Z := nrep 8 (uwrap 32 v).
Definition avx_set1_epi16 (v : Z) : list Z := nrep 8 (uwrap 16 v * (1 + 2^16)).
Definition avx_set1_epi8 (v : Z) : list Z := nrep 4 (uwrap 8 v * 16843009).
Definition avx_set1_epi64x (v : Z) : list Z :=
  let lo := uwrap 32 v in let hi := uwrap 32 (Z.shiftr v 32) in [lo; hi; lo; hi].

Definition avx_loadl_epi64 (bs : list Z) : list Z :=
  words_of_lanes 8 4 (map (uwrap 8) (firstn 8 bs)) ++ [0; 0].

Definition avx_cvtepi8_epi32 (a : list Z) : list Z :=
  map (fun b => uwrap 32 (sgn 8 b)) (firstn 8 (lanes_of_words 8 4 a)).

Definition avx_mullo_epi32 (a b : list Z) : list Z := map2 (fun x y => uwrap 32 (x * y)) a b.
Definition avx_add_epi32 (a b : list Z) : list Z := map2 (fun x y => uwrap 32 (x + y)) a b.

Definition avx_sra_epi32 (a c : list Z) : list Z :=
  let cnt := nth 0 c 0 + 2^32 * nth 1 c 0 in
  map (fun x => if Z.gtb cnt 31 then (if Z.ltb (sgn 32 x) 0 then 2^32 - 1 else 0)
                else uwrap 32 (Z.shiftr (sgn 32 x) cnt)) a.

Definition pack16_of_32 (x y : list Z) : list Z :=
  words_of_lanes 16 2 (map (fun v => uwrap 16 (ssat 16 (sgn 32 v))) (x ++ y)).

(* _mm256_packs_epi32: per 128-bit half [sat16 a_half ; sat16 b_half] *)
Definition avx_packs_epi32_256 (a b : list Z) : list Z :=
  pack16_of_32 (firstn 4 a) (firstn 4 b) ++ pack16_of_32 (skipn 4 a) (skipn 4 b).
Definition avx_packs_epi32_128 (a b : list Z) : list Z := pack16_of_32 a b.

Definition adds16 (a b : list Z) : list Z :=
  words_of_lanes 16 2
    (map2 (fun x y => uwrap 16 (ssat 16 (sgn 16 x + sgn 16 y)))
          (lanes_of_words 16 2 a) (lanes_of_words 16 2 b)).
Definition avx_adds_epi16_256 (a b : list Z) : list Z := adds16 a b.
Definition avx_adds_epi16_128 (a b : list Z) : list Z := adds16 a b.

Definition avx_packs_epi16_128 (a b : list Z) : list Z :=
  words_of_lanes 8 4 (map (fun v => uwrap 8 (ssat 8 (sgn 16 v))) (lanes_of_words 16 2 a ++ lanes_of_words 16 2 b)).

Definition avx_cast256_128 (a : list Z) : list Z := firstn 4 a.
Definition avx_extracti128_hi (a : list Z) : list Z := skipn 4 a.

Definition avx_shuffle_epi32 (a : list Z) (imm : Z) : list Z :=
  map (fun i => nth (Z.to_nat ((imm / 4^i) mod 4)) a 0) [0; 1; 2; 3].

Definition lane8_op (f : Z -> Z -> Z) (a b : list Z) : list Z :=
  words_of_lanes 8 4 (map2 (fun x y => uwrap 8 (f (sgn 8 x) (sgn 8 y)))
                           (lanes_of_words 8 4 a) (lanes_of_words 8 4 b)).
Definition avx_max_epi8 (a b : list Z) : list Z := lane8_op Z.max a b.
Definition avx_min_epi8 (a b : list Z) : list Z := lane8_op Z.min a b.

(* stores: result is the byte image (int8 values) written to memory *)
Definition bytes_of_words (ws : list Z) : list Z := map (sgn 8) (lanes_of_words 8 4 ws).
Definition avx_storeu_si128 (a : list Z) : list Z := bytes_of_words (firstn 4 a).
Definition avx_storel_epi64 (a : list Z) : list Z := bytes_of_words (firstn 2 a).
Definition avx_storeu_si32 (a : list Z) : list Z := bytes_of_words (firstn 1 a).
Definition avx_storeu_si16 (a : list Z) : list Z := firstn 2 (bytes_of_words (firstn 1 a)).

Definition avx_srli_epi64 (a : list Z) (imm : Z) : list Z :=
  let sh (lo hi : Z) : list Z :=
    if Z.gtb imm 63 then [0; 0]
    else let v := Z.shiftr (lo + 2^32 * hi) imm in [uwrap 32 v; uwrap 32 (Z.shiftr v 32)] in
  sh (nth 0 a 0) (nth 1 a 0) ++ sh (nth 2 a 0) (nth 3 a 0).
Definition avx_srli_epi32 (a : list Z) (imm : Z) : list Z :=
  map (fun x => if Z.gtb imm 31 then 0 else Z.shiftr x imm) a.

Definition avx_extract_epi8 (a : list Z) (imm : Z) : Z :=
  nth (Z.to_nat (imm mod 16)) (lanes_of_words 8 4 a) 0.
