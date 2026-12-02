(* AArch64 NEON intrinsics used by qs8-vadd-minmax neon-ld64-u32, as named Coq functions.
   A vector is a list of signed lane values of the intrinsic's lane type; byte buffers hold int8 values. *)
Require Import ZArith List Lia.
Require Import LaneBase.
Import ListNotations.
Open Scope Z_scope.

Definition neon_dup_n_s8_8 (v : Z) : list Z := nrep 8 (swrap 8 v).
Definition neon_dup_n_s8_16 (v : Z) : list Z := nrep 16 (swrap 8 v).
Definition neon_dup_n_s16_8 (v : Z) : list Z := nrep 8 (swrap 16 v).
Definition neon_dup_n_s32_4 (v : Z) : list Z := nrep 4 (swrap 32 v).

Definition neon_ld1_s8 (bs : list Z) : list Z := map (swrap 8) (firstn 8 bs).

Definition neon_subl_s8 (a b : list Z) : list Z := map2 (fun x y => swrap 16 (x - y)) a b.
Definition neon_get_low (n : nat) (a : list Z) : list Z := firstn n a.
Definition neon_get_high (n : nat) (a : list Z) : list Z := skipn n a.
Definition neon_movl_s16 (a : list Z) : list Z := a.
Definition neon_mulq_s32 (a b : list Z) : list Z := map2 (fun x y => swrap 32 (x * y)) a b.
Definition neon_mlaq_s32 (a b c : list Z) : list Z := map2 (fun x yz => swrap 32 (x + yz)) a (neon_mulq_s32 b c).

(* SRSHL/vrshlq_s32: per-lane signed shift count = low byte of the count lane; negative = rounding right shift *)
Definition neon_rshl_s32_lane (x c : Z) : Z :=
  let n := swrap 8 c in
  if Z.ltb n 0 then (x + 2^(-n - 1)) / 2^(-n)
  else swrap 32 (Z.shiftl x n).
Definition neon_rshlq_s32 (a c : list Z) : list Z := map2 neon_rshl_s32_lane a c.

Definition neon_qmovn_s32 (a : list Z) : list Z := map (ssat 16) a.
Definition neon_qmovn_s16 (a : list Z) : list Z := map (ssat 8) a.
Definition neon_combine (a b : list Z) : list Z := a ++ b.
Definition neon_qaddq_s16 (a b : list Z) : list Z := map2 (fun x y => ssat 16 (x + y)) a b.
Definition neon_max_s8 (a b : list Z) : list Z := map2 Z.max a b.
Definition neon_min_s8 (a b : list Z) : list Z := map2 Z.min a b.

Definition neon_st1_s8 (a : list Z) : list Z := a.

(* vreinterpret_u32_s8 / vreinterpret_u16_s8 followed by vst1_lane_*, lane 0 *)
Definition neon_reinterpret_u32_s8 (a : list Z) : list Z :=
  map (pack_lanes 8) (chunk 4 2 (map (uwrap 8) a)).
Definition neon_reinterpret_u16_s8 (a : list Z) : list Z :=
  map (pack_lanes 8) (chunk 2 4 (map (uwrap 8) a)).
Definition neon_st1_lane_u32 (t : list Z) (lane : nat) : list Z :=
  map (sgn 8) (lanes_of_word 8 4 (nth lane t 0)).
Definition neon_st1_lane_u16 (t : list Z) (lane : nat) : list Z :=
  map (sgn 8) (lanes_of_word 8 2 (nth lane t 0)).
Definition neon_st1_lane_s8 (a : list Z) (lane : nat) : list Z := [nth lane a 0].
Definition neon_ext_s8 (a b : list Z) (n : nat) : list Z := firstn 8 (skipn n (a ++ b)).
