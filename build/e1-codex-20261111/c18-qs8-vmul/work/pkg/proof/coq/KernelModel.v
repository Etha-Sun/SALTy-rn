From Coq Require Import ZArith List.
From SimpleC.SL Require Import FloatLib.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Open Scope Z_scope.
(* Functional kernel models. No intrinsic contract is defined here. *)
Definition neon_byte (a b az bz : Z) (scale : fp32) (oz lo hi : Z) : Z :=
 let prod := NeonLib.w32 ((a-az)*(b-bz)) in
 let q := NeonLib.s32 (NeonLib.nl_fadd (NeonLib.nl_fmul (NeonLib.nl_scvtf prod) (NeonLib.bits32 scale)) 1262485504) in
 Z.min (Z.max (NeonLib.s8 (NeonLib.nl_qmovn_s16
   (NeonLib.nl_qmovn_s32 (NeonLib.w32 (NeonLib.sat (-2147483648) 2147483647 (q-(1262485504-oz))))))) lo) hi.
Definition rvv_byte (a b az bz : Z) (scale : fp32) (oz lo hi : Z) : Z :=
 let prod := RvvModel.u32 ((a-az)*(b-bz)) in
 let fp := rv_fcvt_f_x prod in
 let zp := rv_fcvt_f_x (RvvModel.u32 oz) in
 let q := rv_fcvt_x_f16 (rv_ffma fp (RvvModel.bits32 scale) zp) in
 Z.min (Z.max (RvvModel.s8 (rv_clip16_8 q 0 2)) lo) hi.
Definition qs8_rvv_list (az bz : Z) (scale : fp32) (oz lo hi : Z) (A B : list Z) : list Z :=
 map (fun ab => rvv_byte (fst ab) (snd ab) az bz scale oz lo hi) (combine A B).
Definition qs8_neon_list (az bz : Z) (scale : fp32) (oz lo hi : Z) (A B : list Z) : list Z :=
 map (fun ab => neon_byte (fst ab) (snd ab) az bz scale oz lo hi) (combine A B).

Definition qs8_skip_min (lo : Z) : Z := if Z.eqb lo (-128) then 1 else 0.
Definition qs8_skip_max (hi : Z) : Z := if Z.eqb hi 127 then 1 else 0.
