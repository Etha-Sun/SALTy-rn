(* Shared x86 (SSE/AVX2) model of the byte-lane intrinsics used by the vclamp kernels (named Coq functions of the
   intrinsic contracts).  Registers: __m256i = 8 words, __m128i = 4 words (the struct field `unsigned int s[N]`),
   word j holds bytes 4j..4j+3, little endian; every word is in [0, 2^32).  Each function is tested against the real
   instruction (contracts/avx/difftest). *)
From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Local Open Scope Z_scope.
Import ListNotations.
Require Import VclampSpec.VclampSpec.

Definition u8of (x : Z) : Z := x mod 256.
Definition s8of (x : Z) : Z := (x + 128) mod 256 - 128.
Definition s32of (x : Z) : Z := (x + 2147483648) mod 4294967296 - 2147483648.
Definition w_of_bytes (b0 b1 b2 b3 : Z) : Z := u8of b0 + 256 * u8of b1 + 65536 * u8of b2 + 16777216 * u8of b3.
Definition wbyte (w k : Z) : Z := (w / 256 ^ k) mod 256.

(* byte k of the little-endian byte string of the word list V *)
Definition avx_byte_s (V : list Z) (k : Z) : Z := s8of (wbyte (Znth (k / 4) V 0) (k mod 4)).
Definition avx_byte_u (V : list Z) (k : Z) : Z := u8of (wbyte (Znth (k / 4) V 0) (k mod 4)).

(* loads: n/4 words from the byte list T starting at byte i (signed or unsigned byte values both accepted) *)
Definition avx_word_of (T : list Z) (i j : Z) : Z :=
  w_of_bytes (Znth (i + 4 * j) T 0) (Znth (i + 4 * j + 1) T 0) (Znth (i + 4 * j + 2) T 0) (Znth (i + 4 * j + 3) T 0).
Definition avx_loadu_i256 (T : list Z) (i : Z) : list Z := vgen (avx_word_of T i) 8.
Definition avx_loadu_i128 (T : list Z) (i : Z) : list Z := vgen (avx_word_of T i) 4.

Definition avx_set1_epi8 (v : Z) : list Z := vgen (fun _ => w_of_bytes v v v v) 8.

Definition w_map2_s (f : Z -> Z -> Z) (x y : Z) : Z :=
  w_of_bytes (f (s8of (wbyte x 0)) (s8of (wbyte y 0))) (f (s8of (wbyte x 1)) (s8of (wbyte y 1)))
             (f (s8of (wbyte x 2)) (s8of (wbyte y 2))) (f (s8of (wbyte x 3)) (s8of (wbyte y 3))).
Definition w_map2_u (f : Z -> Z -> Z) (x y : Z) : Z :=
  w_of_bytes (f (wbyte x 0) (wbyte y 0)) (f (wbyte x 1) (wbyte y 1)) (f (wbyte x 2) (wbyte y 2)) (f (wbyte x 3) (wbyte y 3)).

(* lane-wise byte max/min on 4 or 8 words (length of X) *)
Definition avx_max_epi8 (X Y : list Z) : list Z := vgen (fun j => w_map2_s Z.max (Znth j X 0) (Znth j Y 0)) (Zlength X).
Definition avx_min_epi8 (X Y : list Z) : list Z := vgen (fun j => w_map2_s Z.min (Znth j X 0) (Znth j Y 0)) (Zlength X).
Definition avx_max_epu8 (X Y : list Z) : list Z := vgen (fun j => w_map2_u Z.max (Znth j X 0) (Znth j Y 0)) (Zlength X).
Definition avx_min_epu8 (X Y : list Z) : list Z := vgen (fun j => w_map2_u Z.min (Znth j X 0) (Znth j Y 0)) (Zlength X).

Definition avx_cast256_128 (X : list Z) : list Z := vgen (fun j => Znth j X 0) 4.

(* stores: the first n bytes of the register as a signed / unsigned byte list *)
Definition avx_store_bytes_s (V : list Z) (n : Z) : list Z := vgen (avx_byte_s V) n.
Definition avx_store_bytes_u (V : list Z) (n : Z) : list Z := vgen (avx_byte_u V) n.
(* unaligned_store_u32 / u16: the low n bytes of the integer v *)
Definition le_bytes_s (v n : Z) : list Z := vgen (fun k => s8of (v / 256 ^ k)) n.
Definition le_bytes_u (v n : Z) : list Z := vgen (fun k => u8of (v / 256 ^ k)) n.

Definition avx_unpackhi_epi64 (A B : list Z) : list Z := vgen (fun j => if j <? 2 then Znth (2 + j) A 0 else Znth j B 0) 4.
Definition avx_srli_epi64 (V : list Z) (n : Z) : list Z :=
  vgen (fun j => let q := j / 2 in
                 let r := Z.shiftr (Znth (2 * q) V 0 + 4294967296 * Znth (2 * q + 1) V 0) n in
                 if j mod 2 =? 0 then r mod 4294967296 else (r / 4294967296) mod 4294967296) (Zlength V).
Definition avx_srli_epi32 (V : list Z) (n : Z) : list Z := vgen (fun j => Z.shiftr (Znth j V 0) n) (Zlength V).
Definition avx_cvtsi128_si32 (V : list Z) : Z := s32of (Znth 0 V 0).

(* QCP's name for the uninitialised local of struct type __m256i / __m128i (field s : unsigned int[N]) *)
Definition UndefStructPred__m256i (p : Z) : Assertion := UIntArray.undef_full &(p # "__m256i" ->ₛ "s") 8.
Definition UndefStructPred__m128i (p : Z) : Assertion := UIntArray.undef_full &(p # "__m128i" ->ₛ "s") 4.
