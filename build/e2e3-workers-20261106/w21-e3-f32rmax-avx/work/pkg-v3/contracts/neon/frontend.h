/*@ Import Coq Require Import RmaxF32.LaneBase */
/*@ Import Coq Require Import RmaxF32.Core */
/*@ Import Coq Require Import NeonLib.NeonLanes */
/*@ Import Coq Require Import RmaxNeon.Lanes */
/*@ Import Coq Require Import RmaxNeon.Model */
/*@ Extern Coq (FloatArray::full : Z -> Z -> list fp32 -> Assertion)
               (FloatArray::undef_full: Z -> Z -> Assertion)
               (Znth: {A} -> Z -> list A -> A -> A)
               (bits32 : fp32 -> Z)
               (of32 : Z -> fp32)
               (fz : fp32)
               (bitsl : list fp32 -> list Z)
               (neon_fmax : Z -> Z -> Z)
               (pack32 : Z -> Z -> Z)
               (lane32 : Z -> Z -> Z)
               (tail_red : Z -> Z -> Z -> Z -> list Z -> Z -> Z -> Z)
               (lane_inv4 : Z -> list Z -> Z -> Z -> Z -> list Z -> Prop)
               (no_nan : fp32 -> Prop)
               (no_nan_list : list fp32 -> Z -> Prop)
               (rmax_values : fp32 -> Z -> list fp32 -> fp32) */
/*@ include strategies "rmax_array.strategies" */
