/*@ Import Coq Require Import RmaxF32.LaneBase */
/*@ Import Coq Require Import RmaxF32.Core */
/*@ Import Coq Require Import X86Lanes.AvxLists */
/*@ Import Coq Require Import RmaxAvx.Lanes */
/*@ Import Coq Require Import RmaxAvx.Model */
/*@ Extern Coq (FloatArray::full : Z -> Z -> list fp32 -> Assertion)
               (FloatArray::undef_full: Z -> Z -> Assertion)
               (FloatArray::missing_i : Z -> Z -> Z -> Z -> list fp32 -> Assertion)
               (UIntArray::full : Z -> Z -> list Z -> Assertion)
               (UIntArray::undef_full: Z -> Z -> Assertion)
               (Znth: {A} -> Z -> list A -> A -> A)
               (bits32 : fp32 -> Z)
               (of32 : Z -> fp32)
               (fz : fp32)
               (bitsl : list fp32 -> list Z)
               (avx_loadu_ps_list : list fp32 -> Z -> list Z)
               (avx_set1_list : fp32 -> list Z)
               (avx_max256_list : list Z -> list Z -> list Z)
               (avx_max128_list : list Z -> list Z -> list Z)
               (avx_max_ss_list : list Z -> list Z -> list Z)
               (avx_cast256_128_list : list Z -> list Z)
               (avx_extractf128_hi_list : list Z -> list Z)
               (avx_movehl_list : list Z -> list Z -> list Z)
               (avx_movehdup_list : list Z -> list Z)
               (avx_cvtss_bits : list Z -> Z)
               (avx_reduce_list : list Z -> Z)
               (avx_tail_vec : list Z -> list fp32 -> Z -> Z -> list Z)
               (avx_tail_red : list Z -> list fp32 -> Z -> Z -> Z)
               (lane_inv8 : Z -> list Z -> Z -> Z -> Z -> list Z -> Prop)
               (no_nan : fp32 -> Prop)
               (no_nan_list : list fp32 -> Z -> Prop)
               (rmax_values : fp32 -> Z -> list fp32 -> fp32)
               (fp32_eq : fp32 -> fp32 -> Prop) */
/*@ include strategies "rmax_array.strategies" */
