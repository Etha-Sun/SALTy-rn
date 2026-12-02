Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import C03Gemm.KernelSpec C03Gemm.ProbeGeometry C03Gemm.CursorModel C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress VektoRvv.RvvModel.
Require Import PointerSlot.
Require Import CanonicalVsl.
Local Open Scope sac.

(*----- Function verify_public_neon -----*)

Definition verify_public_neon_return_wit_1 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 < params_pre)) (PreH2 : (0 < c_pre)) (PreH3 : (0 < w_pre)) (PreH4 : (0 < a_pre)) (PreH5 : (vsl_ok 32 vf2 )) (PreH6 : (vsl_ok 64 vf4 )) (PreH7 : (1 <= mr_pre)) (PreH8 : (mr_pre <= 4)) (PreH9 : (0 < nc_pre)) (PreH10 : (4 <= kc_pre)) (PreH11 : ((kc_pre % ( 4 ) ) = 0)) (PreH12 : (a_stride_pre >= kc_pre)) (PreH13 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH14 : (cm_stride_pre >= (4 * nc_pre ))) (PreH15 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH16 : (cn_stride_pre = 32)) (PreH17 : (cn_aligned nc_pre cn_stride_pre )) (PreH18 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH19 : (a_pre <> 0)) (PreH20 : (w_pre <> 0)) (PreH21 : (c_pre <> 0)) (PreH22 : (params_pre <> 0)) (PreH23 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH24 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH25 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH26 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_done mr_pre c_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
|--
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_done mr_pre c_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition verify_public_neon_partial_solve_wit_1_pure := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (vsl_ok 32 vf2 )) (PreH2 : (vsl_ok 64 vf4 )) (PreH3 : (1 <= mr_pre)) (PreH4 : (mr_pre <= 4)) (PreH5 : (0 < nc_pre)) (PreH6 : (4 <= kc_pre)) (PreH7 : ((kc_pre % ( 4 ) ) = 0)) (PreH8 : (a_stride_pre >= kc_pre)) (PreH9 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH10 : (cm_stride_pre >= (4 * nc_pre ))) (PreH11 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH12 : (cn_stride_pre = 32)) (PreH13 : (cn_aligned nc_pre cn_stride_pre )) (PreH14 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH15 : (a_pre <> 0)) (PreH16 : (w_pre <> 0)) (PreH17 : (c_pre <> 0)) (PreH18 : (params_pre <> 0)) (PreH19 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH20 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH21 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH22 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (a_pre <> 0) ”
.

Definition verify_public_neon_partial_solve_wit_1_aux := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (vsl_ok 32 vf2 )) (PreH2 : (vsl_ok 64 vf4 )) (PreH3 : (1 <= mr_pre)) (PreH4 : (mr_pre <= 4)) (PreH5 : (0 < nc_pre)) (PreH6 : (4 <= kc_pre)) (PreH7 : ((kc_pre % ( 4 ) ) = 0)) (PreH8 : (a_stride_pre >= kc_pre)) (PreH9 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH10 : (cm_stride_pre >= (4 * nc_pre ))) (PreH11 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH12 : (cn_stride_pre = 32)) (PreH13 : (cn_aligned nc_pre cn_stride_pre )) (PreH14 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH15 : (a_pre <> 0)) (PreH16 : (w_pre <> 0)) (PreH17 : (c_pre <> 0)) (PreH18 : (params_pre <> 0)) (PreH19 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH20 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH21 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH22 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (a_pre <> 0) ” 
  &&  “ (vsl_ok 32 vf2 ) ” 
  &&  “ (vsl_ok 64 vf4 ) ” 
  &&  “ (1 <= mr_pre) ” 
  &&  “ (mr_pre <= 4) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (a_stride_pre >= kc_pre) ” 
  &&  “ ((a_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (cm_stride_pre >= (4 * nc_pre )) ” 
  &&  “ ((cm_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (cn_aligned nc_pre cn_stride_pre ) ” 
  &&  “ (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre ) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (w_pre <> 0) ” 
  &&  “ (c_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ”
  &&  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition verify_public_neon_partial_solve_wit_1 := verify_public_neon_partial_solve_wit_1_pure -> verify_public_neon_partial_solve_wit_1_aux.

Definition verify_public_neon_partial_solve_wit_2 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 < a_pre)) (PreH2 : (vsl_ok 32 vf2 )) (PreH3 : (vsl_ok 64 vf4 )) (PreH4 : (1 <= mr_pre)) (PreH5 : (mr_pre <= 4)) (PreH6 : (0 < nc_pre)) (PreH7 : (4 <= kc_pre)) (PreH8 : ((kc_pre % ( 4 ) ) = 0)) (PreH9 : (a_stride_pre >= kc_pre)) (PreH10 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH11 : (cm_stride_pre >= (4 * nc_pre ))) (PreH12 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH13 : (cn_stride_pre = 32)) (PreH14 : (cn_aligned nc_pre cn_stride_pre )) (PreH15 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH16 : (a_pre <> 0)) (PreH17 : (w_pre <> 0)) (PreH18 : (c_pre <> 0)) (PreH19 : (params_pre <> 0)) (PreH20 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH21 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH22 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH23 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  (pointer_slot ( &( "a" ) ) a_pre )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (0 < a_pre) ” 
  &&  “ (vsl_ok 32 vf2 ) ” 
  &&  “ (vsl_ok 64 vf4 ) ” 
  &&  “ (1 <= mr_pre) ” 
  &&  “ (mr_pre <= 4) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (a_stride_pre >= kc_pre) ” 
  &&  “ ((a_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (cm_stride_pre >= (4 * nc_pre )) ” 
  &&  “ ((cm_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (cn_aligned nc_pre cn_stride_pre ) ” 
  &&  “ (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre ) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (w_pre <> 0) ” 
  &&  “ (c_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ”
  &&  (pointer_slot ( &( "a" ) ) a_pre )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition verify_public_neon_partial_solve_wit_3_pure := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 < a_pre)) (PreH2 : (vsl_ok 32 vf2 )) (PreH3 : (vsl_ok 64 vf4 )) (PreH4 : (1 <= mr_pre)) (PreH5 : (mr_pre <= 4)) (PreH6 : (0 < nc_pre)) (PreH7 : (4 <= kc_pre)) (PreH8 : ((kc_pre % ( 4 ) ) = 0)) (PreH9 : (a_stride_pre >= kc_pre)) (PreH10 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH11 : (cm_stride_pre >= (4 * nc_pre ))) (PreH12 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH13 : (cn_stride_pre = 32)) (PreH14 : (cn_aligned nc_pre cn_stride_pre )) (PreH15 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH16 : (a_pre <> 0)) (PreH17 : (w_pre <> 0)) (PreH18 : (c_pre <> 0)) (PreH19 : (params_pre <> 0)) (PreH20 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH21 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH22 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH23 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (w_pre <> 0) ”
.

Definition verify_public_neon_partial_solve_wit_3_aux := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 < a_pre)) (PreH2 : (vsl_ok 32 vf2 )) (PreH3 : (vsl_ok 64 vf4 )) (PreH4 : (1 <= mr_pre)) (PreH5 : (mr_pre <= 4)) (PreH6 : (0 < nc_pre)) (PreH7 : (4 <= kc_pre)) (PreH8 : ((kc_pre % ( 4 ) ) = 0)) (PreH9 : (a_stride_pre >= kc_pre)) (PreH10 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH11 : (cm_stride_pre >= (4 * nc_pre ))) (PreH12 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH13 : (cn_stride_pre = 32)) (PreH14 : (cn_aligned nc_pre cn_stride_pre )) (PreH15 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH16 : (a_pre <> 0)) (PreH17 : (w_pre <> 0)) (PreH18 : (c_pre <> 0)) (PreH19 : (params_pre <> 0)) (PreH20 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH21 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH22 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH23 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (w_pre <> 0) ” 
  &&  “ (0 < a_pre) ” 
  &&  “ (vsl_ok 32 vf2 ) ” 
  &&  “ (vsl_ok 64 vf4 ) ” 
  &&  “ (1 <= mr_pre) ” 
  &&  “ (mr_pre <= 4) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (a_stride_pre >= kc_pre) ” 
  &&  “ ((a_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (cm_stride_pre >= (4 * nc_pre )) ” 
  &&  “ ((cm_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (cn_aligned nc_pre cn_stride_pre ) ” 
  &&  “ (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre ) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (w_pre <> 0) ” 
  &&  “ (c_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ”
  &&  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition verify_public_neon_partial_solve_wit_3 := verify_public_neon_partial_solve_wit_3_pure -> verify_public_neon_partial_solve_wit_3_aux.

Definition verify_public_neon_partial_solve_wit_4 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 < w_pre)) (PreH2 : (0 < a_pre)) (PreH3 : (vsl_ok 32 vf2 )) (PreH4 : (vsl_ok 64 vf4 )) (PreH5 : (1 <= mr_pre)) (PreH6 : (mr_pre <= 4)) (PreH7 : (0 < nc_pre)) (PreH8 : (4 <= kc_pre)) (PreH9 : ((kc_pre % ( 4 ) ) = 0)) (PreH10 : (a_stride_pre >= kc_pre)) (PreH11 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH12 : (cm_stride_pre >= (4 * nc_pre ))) (PreH13 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH14 : (cn_stride_pre = 32)) (PreH15 : (cn_aligned nc_pre cn_stride_pre )) (PreH16 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH17 : (a_pre <> 0)) (PreH18 : (w_pre <> 0)) (PreH19 : (c_pre <> 0)) (PreH20 : (params_pre <> 0)) (PreH21 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH22 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH23 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH24 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  (pointer_slot ( &( "w" ) ) w_pre )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (0 < w_pre) ” 
  &&  “ (0 < a_pre) ” 
  &&  “ (vsl_ok 32 vf2 ) ” 
  &&  “ (vsl_ok 64 vf4 ) ” 
  &&  “ (1 <= mr_pre) ” 
  &&  “ (mr_pre <= 4) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (a_stride_pre >= kc_pre) ” 
  &&  “ ((a_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (cm_stride_pre >= (4 * nc_pre )) ” 
  &&  “ ((cm_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (cn_aligned nc_pre cn_stride_pre ) ” 
  &&  “ (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre ) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (w_pre <> 0) ” 
  &&  “ (c_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ”
  &&  (pointer_slot ( &( "w" ) ) w_pre )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition verify_public_neon_partial_solve_wit_5_pure := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 < w_pre)) (PreH2 : (0 < a_pre)) (PreH3 : (vsl_ok 32 vf2 )) (PreH4 : (vsl_ok 64 vf4 )) (PreH5 : (1 <= mr_pre)) (PreH6 : (mr_pre <= 4)) (PreH7 : (0 < nc_pre)) (PreH8 : (4 <= kc_pre)) (PreH9 : ((kc_pre % ( 4 ) ) = 0)) (PreH10 : (a_stride_pre >= kc_pre)) (PreH11 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH12 : (cm_stride_pre >= (4 * nc_pre ))) (PreH13 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH14 : (cn_stride_pre = 32)) (PreH15 : (cn_aligned nc_pre cn_stride_pre )) (PreH16 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH17 : (a_pre <> 0)) (PreH18 : (w_pre <> 0)) (PreH19 : (c_pre <> 0)) (PreH20 : (params_pre <> 0)) (PreH21 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH22 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH23 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH24 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (c_pre <> 0) ”
.

Definition verify_public_neon_partial_solve_wit_5_aux := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 < w_pre)) (PreH2 : (0 < a_pre)) (PreH3 : (vsl_ok 32 vf2 )) (PreH4 : (vsl_ok 64 vf4 )) (PreH5 : (1 <= mr_pre)) (PreH6 : (mr_pre <= 4)) (PreH7 : (0 < nc_pre)) (PreH8 : (4 <= kc_pre)) (PreH9 : ((kc_pre % ( 4 ) ) = 0)) (PreH10 : (a_stride_pre >= kc_pre)) (PreH11 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH12 : (cm_stride_pre >= (4 * nc_pre ))) (PreH13 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH14 : (cn_stride_pre = 32)) (PreH15 : (cn_aligned nc_pre cn_stride_pre )) (PreH16 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH17 : (a_pre <> 0)) (PreH18 : (w_pre <> 0)) (PreH19 : (c_pre <> 0)) (PreH20 : (params_pre <> 0)) (PreH21 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH22 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH23 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH24 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (c_pre <> 0) ” 
  &&  “ (0 < w_pre) ” 
  &&  “ (0 < a_pre) ” 
  &&  “ (vsl_ok 32 vf2 ) ” 
  &&  “ (vsl_ok 64 vf4 ) ” 
  &&  “ (1 <= mr_pre) ” 
  &&  “ (mr_pre <= 4) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (a_stride_pre >= kc_pre) ” 
  &&  “ ((a_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (cm_stride_pre >= (4 * nc_pre )) ” 
  &&  “ ((cm_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (cn_aligned nc_pre cn_stride_pre ) ” 
  &&  “ (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre ) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (w_pre <> 0) ” 
  &&  “ (c_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ”
  &&  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition verify_public_neon_partial_solve_wit_5 := verify_public_neon_partial_solve_wit_5_pure -> verify_public_neon_partial_solve_wit_5_aux.

Definition verify_public_neon_partial_solve_wit_6 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 < c_pre)) (PreH2 : (0 < w_pre)) (PreH3 : (0 < a_pre)) (PreH4 : (vsl_ok 32 vf2 )) (PreH5 : (vsl_ok 64 vf4 )) (PreH6 : (1 <= mr_pre)) (PreH7 : (mr_pre <= 4)) (PreH8 : (0 < nc_pre)) (PreH9 : (4 <= kc_pre)) (PreH10 : ((kc_pre % ( 4 ) ) = 0)) (PreH11 : (a_stride_pre >= kc_pre)) (PreH12 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH13 : (cm_stride_pre >= (4 * nc_pre ))) (PreH14 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH15 : (cn_stride_pre = 32)) (PreH16 : (cn_aligned nc_pre cn_stride_pre )) (PreH17 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH18 : (a_pre <> 0)) (PreH19 : (w_pre <> 0)) (PreH20 : (c_pre <> 0)) (PreH21 : (params_pre <> 0)) (PreH22 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH23 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH24 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH25 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  (pointer_slot ( &( "c" ) ) c_pre )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (0 < c_pre) ” 
  &&  “ (0 < w_pre) ” 
  &&  “ (0 < a_pre) ” 
  &&  “ (vsl_ok 32 vf2 ) ” 
  &&  “ (vsl_ok 64 vf4 ) ” 
  &&  “ (1 <= mr_pre) ” 
  &&  “ (mr_pre <= 4) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (a_stride_pre >= kc_pre) ” 
  &&  “ ((a_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (cm_stride_pre >= (4 * nc_pre )) ” 
  &&  “ ((cm_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (cn_aligned nc_pre cn_stride_pre ) ” 
  &&  “ (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre ) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (w_pre <> 0) ” 
  &&  “ (c_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ”
  &&  (pointer_slot ( &( "c" ) ) c_pre )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition verify_public_neon_partial_solve_wit_7_pure := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 < c_pre)) (PreH2 : (0 < w_pre)) (PreH3 : (0 < a_pre)) (PreH4 : (vsl_ok 32 vf2 )) (PreH5 : (vsl_ok 64 vf4 )) (PreH6 : (1 <= mr_pre)) (PreH7 : (mr_pre <= 4)) (PreH8 : (0 < nc_pre)) (PreH9 : (4 <= kc_pre)) (PreH10 : ((kc_pre % ( 4 ) ) = 0)) (PreH11 : (a_stride_pre >= kc_pre)) (PreH12 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH13 : (cm_stride_pre >= (4 * nc_pre ))) (PreH14 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH15 : (cn_stride_pre = 32)) (PreH16 : (cn_aligned nc_pre cn_stride_pre )) (PreH17 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH18 : (a_pre <> 0)) (PreH19 : (w_pre <> 0)) (PreH20 : (c_pre <> 0)) (PreH21 : (params_pre <> 0)) (PreH22 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH23 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH24 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH25 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (params_pre <> 0) ”
.

Definition verify_public_neon_partial_solve_wit_7_aux := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 < c_pre)) (PreH2 : (0 < w_pre)) (PreH3 : (0 < a_pre)) (PreH4 : (vsl_ok 32 vf2 )) (PreH5 : (vsl_ok 64 vf4 )) (PreH6 : (1 <= mr_pre)) (PreH7 : (mr_pre <= 4)) (PreH8 : (0 < nc_pre)) (PreH9 : (4 <= kc_pre)) (PreH10 : ((kc_pre % ( 4 ) ) = 0)) (PreH11 : (a_stride_pre >= kc_pre)) (PreH12 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH13 : (cm_stride_pre >= (4 * nc_pre ))) (PreH14 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH15 : (cn_stride_pre = 32)) (PreH16 : (cn_aligned nc_pre cn_stride_pre )) (PreH17 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH18 : (a_pre <> 0)) (PreH19 : (w_pre <> 0)) (PreH20 : (c_pre <> 0)) (PreH21 : (params_pre <> 0)) (PreH22 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH23 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH24 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH25 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (params_pre <> 0) ” 
  &&  “ (0 < c_pre) ” 
  &&  “ (0 < w_pre) ” 
  &&  “ (0 < a_pre) ” 
  &&  “ (vsl_ok 32 vf2 ) ” 
  &&  “ (vsl_ok 64 vf4 ) ” 
  &&  “ (1 <= mr_pre) ” 
  &&  “ (mr_pre <= 4) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (a_stride_pre >= kc_pre) ” 
  &&  “ ((a_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (cm_stride_pre >= (4 * nc_pre )) ” 
  &&  “ ((cm_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (cn_aligned nc_pre cn_stride_pre ) ” 
  &&  “ (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre ) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (w_pre <> 0) ” 
  &&  “ (c_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ”
  &&  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition verify_public_neon_partial_solve_wit_7 := verify_public_neon_partial_solve_wit_7_pure -> verify_public_neon_partial_solve_wit_7_aux.

Definition verify_public_neon_partial_solve_wit_8 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 < params_pre)) (PreH2 : (0 < c_pre)) (PreH3 : (0 < w_pre)) (PreH4 : (0 < a_pre)) (PreH5 : (vsl_ok 32 vf2 )) (PreH6 : (vsl_ok 64 vf4 )) (PreH7 : (1 <= mr_pre)) (PreH8 : (mr_pre <= 4)) (PreH9 : (0 < nc_pre)) (PreH10 : (4 <= kc_pre)) (PreH11 : ((kc_pre % ( 4 ) ) = 0)) (PreH12 : (a_stride_pre >= kc_pre)) (PreH13 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH14 : (cm_stride_pre >= (4 * nc_pre ))) (PreH15 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH16 : (cn_stride_pre = 32)) (PreH17 : (cn_aligned nc_pre cn_stride_pre )) (PreH18 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH19 : (a_pre <> 0)) (PreH20 : (w_pre <> 0)) (PreH21 : (c_pre <> 0)) (PreH22 : (params_pre <> 0)) (PreH23 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH24 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH25 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH26 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  (pointer_slot ( &( "params" ) ) params_pre )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (0 < params_pre) ” 
  &&  “ (0 < c_pre) ” 
  &&  “ (0 < w_pre) ” 
  &&  “ (0 < a_pre) ” 
  &&  “ (vsl_ok 32 vf2 ) ” 
  &&  “ (vsl_ok 64 vf4 ) ” 
  &&  “ (1 <= mr_pre) ” 
  &&  “ (mr_pre <= 4) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (a_stride_pre >= kc_pre) ” 
  &&  “ ((a_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (cm_stride_pre >= (4 * nc_pre )) ” 
  &&  “ ((cm_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (cn_aligned nc_pre cn_stride_pre ) ” 
  &&  “ (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre ) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (w_pre <> 0) ” 
  &&  “ (c_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ”
  &&  (pointer_slot ( &( "params" ) ) params_pre )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition verify_public_neon_partial_solve_wit_9_pure := 
(
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 < params_pre)) (PreH2 : (0 < c_pre)) (PreH3 : (0 < w_pre)) (PreH4 : (0 < a_pre)) (PreH5 : (vsl_ok 32 vf2 )) (PreH6 : (vsl_ok 64 vf4 )) (PreH7 : (1 <= mr_pre)) (PreH8 : (mr_pre <= 4)) (PreH9 : (0 < nc_pre)) (PreH10 : (4 <= kc_pre)) (PreH11 : ((kc_pre % ( 4 ) ) = 0)) (PreH12 : (a_stride_pre >= kc_pre)) (PreH13 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH14 : (cm_stride_pre >= (4 * nc_pre ))) (PreH15 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH16 : (cn_stride_pre = 32)) (PreH17 : (cn_aligned nc_pre cn_stride_pre )) (PreH18 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH19 : (a_pre <> 0)) (PreH20 : (w_pre <> 0)) (PreH21 : (c_pre <> 0)) (PreH22 : (params_pre <> 0)) (PreH23 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH24 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH25 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH26 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (mr_pre = mr_pre) ” 
  &&  “ (nc_pre = nc_pre) ” 
  &&  “ (kc_pre = kc_pre) ” 
  &&  “ (a_stride_pre = a_stride_pre) ” 
  &&  “ (cm_stride_pre = cm_stride_pre) ” 
  &&  “ (a_pre = a_pre) ” 
  &&  “ (w_pre = w_pre) ” 
  &&  “ (c_pre = c_pre) ” 
  &&  “ (params_pre = params_pre) ” 
  &&  “ (1 <= mr_pre) ” 
  &&  “ (mr_pre <= 4) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (mr_pre = mr_pre) ” 
  &&  “ (kc_pre = kc_pre) ” 
  &&  “ (a_pre = a_pre) ” 
  &&  “ (c_pre = c_pre) ” 
  &&  “ (params_pre = params_pre) ” 
  &&  “ (a_stride_pre = a_stride_pre) ” 
  &&  “ (cm_stride_pre = cm_stride_pre) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (a_stride_pre >= kc_pre) ” 
  &&  “ ((a_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (cm_stride_pre >= (4 * nc_pre )) ” 
  &&  “ ((cm_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (0 < a_pre) ” 
  &&  “ (0 < w_pre) ” 
  &&  “ (0 < c_pre) ” 
  &&  “ (0 < params_pre) ” 
  &&  “ ((a_pre + ((row_alias (mr_pre) (0)) * a_stride_pre ) ) = (a_pre + ((row_alias (mr_pre) (0)) * a_stride_pre ) )) ” 
  &&  “ ((c_pre + ((row_alias (mr_pre) (0)) * cm_stride_pre ) ) = (c_pre + ((row_alias (mr_pre) (0)) * cm_stride_pre ) )) ” 
  &&  “ ((a_pre + ((row_alias (mr_pre) (1)) * a_stride_pre ) ) = (a_pre + ((row_alias (mr_pre) (1)) * a_stride_pre ) )) ” 
  &&  “ ((c_pre + ((row_alias (mr_pre) (1)) * cm_stride_pre ) ) = (c_pre + ((row_alias (mr_pre) (1)) * cm_stride_pre ) )) ” 
  &&  “ ((a_pre + ((row_alias (mr_pre) (2)) * a_stride_pre ) ) = (a_pre + ((row_alias (mr_pre) (2)) * a_stride_pre ) )) ” 
  &&  “ ((c_pre + ((row_alias (mr_pre) (2)) * cm_stride_pre ) ) = (c_pre + ((row_alias (mr_pre) (2)) * cm_stride_pre ) )) ” 
  &&  “ ((a_pre + ((row_alias (mr_pre) (3)) * a_stride_pre ) ) = (a_pre + ((row_alias (mr_pre) (3)) * a_stride_pre ) )) ” 
  &&  “ ((c_pre + ((row_alias (mr_pre) (3)) * cm_stride_pre ) ) = (c_pre + ((row_alias (mr_pre) (3)) * cm_stride_pre ) )) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (cn_aligned nc_pre 32 ) ” 
  &&  “ (rows_disjoint mr_pre nc_pre cm_stride_pre 32 ) ” 
  &&  “ (vsl_ok 16 canonical_vl16 ) ” 
  &&  “ (vsl_ok 8 canonical_vl8 ) ” 
  &&  “ ((row_alias (mr_pre) (3)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (3))) ” 
  &&  “ ((row_alias (mr_pre) (2)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (2))) ” 
  &&  “ ((row_alias (mr_pre) (1)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (1))) ” 
  &&  “ ((row_alias (mr_pre) (0)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (0))) ” 
  &&  “ (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre ) ”
) \/
(
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (0 < params_pre)) (PreH14 : (0 < c_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < a_pre)) (PreH17 : (vsl_ok 32 vf2 )) (PreH18 : (vsl_ok 64 vf4 )) (PreH19 : (1 <= mr_pre)) (PreH20 : (mr_pre <= 4)) (PreH21 : (0 < nc_pre)) (PreH22 : (4 <= kc_pre)) (PreH23 : ((kc_pre % ( 4 ) ) = 0)) (PreH24 : (a_stride_pre >= kc_pre)) (PreH25 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH26 : (cm_stride_pre >= (4 * nc_pre ))) (PreH27 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH28 : (cn_stride_pre = 32)) (PreH29 : (cn_aligned nc_pre cn_stride_pre )) (PreH30 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH31 : (a_pre <> 0)) (PreH32 : (w_pre <> 0)) (PreH33 : (c_pre <> 0)) (PreH34 : (params_pre <> 0)) (PreH35 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH36 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH37 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH38 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre ) ” 
  &&  “ (0 <= (row_alias (mr_pre) (0))) ” 
  &&  “ ((row_alias (mr_pre) (0)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (1))) ” 
  &&  “ ((row_alias (mr_pre) (1)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (2))) ” 
  &&  “ ((row_alias (mr_pre) (2)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (3))) ” 
  &&  “ ((row_alias (mr_pre) (3)) < mr_pre) ” 
  &&  “ (vsl_ok 8 canonical_vl8 ) ” 
  &&  “ (vsl_ok 16 canonical_vl16 ) ”
).

Definition verify_public_neon_partial_solve_wit_9_pure_split_goal_1 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (0 < params_pre)) (PreH14 : (0 < c_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < a_pre)) (PreH17 : (vsl_ok 32 vf2 )) (PreH18 : (vsl_ok 64 vf4 )) (PreH19 : (1 <= mr_pre)) (PreH20 : (mr_pre <= 4)) (PreH21 : (0 < nc_pre)) (PreH22 : (4 <= kc_pre)) (PreH23 : ((kc_pre % ( 4 ) ) = 0)) (PreH24 : (a_stride_pre >= kc_pre)) (PreH25 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH26 : (cm_stride_pre >= (4 * nc_pre ))) (PreH27 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH28 : (cn_stride_pre = 32)) (PreH29 : (cn_aligned nc_pre cn_stride_pre )) (PreH30 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH31 : (a_pre <> 0)) (PreH32 : (w_pre <> 0)) (PreH33 : (c_pre <> 0)) (PreH34 : (params_pre <> 0)) (PreH35 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH36 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH37 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH38 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre ) ”
.

Definition verify_public_neon_partial_solve_wit_9_pure_split_goal_2 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (0 < params_pre)) (PreH14 : (0 < c_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < a_pre)) (PreH17 : (vsl_ok 32 vf2 )) (PreH18 : (vsl_ok 64 vf4 )) (PreH19 : (1 <= mr_pre)) (PreH20 : (mr_pre <= 4)) (PreH21 : (0 < nc_pre)) (PreH22 : (4 <= kc_pre)) (PreH23 : ((kc_pre % ( 4 ) ) = 0)) (PreH24 : (a_stride_pre >= kc_pre)) (PreH25 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH26 : (cm_stride_pre >= (4 * nc_pre ))) (PreH27 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH28 : (cn_stride_pre = 32)) (PreH29 : (cn_aligned nc_pre cn_stride_pre )) (PreH30 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH31 : (a_pre <> 0)) (PreH32 : (w_pre <> 0)) (PreH33 : (c_pre <> 0)) (PreH34 : (params_pre <> 0)) (PreH35 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH36 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH37 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH38 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (0 <= (row_alias (mr_pre) (0))) ”
.

Definition verify_public_neon_partial_solve_wit_9_pure_split_goal_3 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (0 < params_pre)) (PreH14 : (0 < c_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < a_pre)) (PreH17 : (vsl_ok 32 vf2 )) (PreH18 : (vsl_ok 64 vf4 )) (PreH19 : (1 <= mr_pre)) (PreH20 : (mr_pre <= 4)) (PreH21 : (0 < nc_pre)) (PreH22 : (4 <= kc_pre)) (PreH23 : ((kc_pre % ( 4 ) ) = 0)) (PreH24 : (a_stride_pre >= kc_pre)) (PreH25 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH26 : (cm_stride_pre >= (4 * nc_pre ))) (PreH27 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH28 : (cn_stride_pre = 32)) (PreH29 : (cn_aligned nc_pre cn_stride_pre )) (PreH30 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH31 : (a_pre <> 0)) (PreH32 : (w_pre <> 0)) (PreH33 : (c_pre <> 0)) (PreH34 : (params_pre <> 0)) (PreH35 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH36 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH37 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH38 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ ((row_alias (mr_pre) (0)) < mr_pre) ”
.

Definition verify_public_neon_partial_solve_wit_9_pure_split_goal_4 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (0 < params_pre)) (PreH14 : (0 < c_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < a_pre)) (PreH17 : (vsl_ok 32 vf2 )) (PreH18 : (vsl_ok 64 vf4 )) (PreH19 : (1 <= mr_pre)) (PreH20 : (mr_pre <= 4)) (PreH21 : (0 < nc_pre)) (PreH22 : (4 <= kc_pre)) (PreH23 : ((kc_pre % ( 4 ) ) = 0)) (PreH24 : (a_stride_pre >= kc_pre)) (PreH25 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH26 : (cm_stride_pre >= (4 * nc_pre ))) (PreH27 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH28 : (cn_stride_pre = 32)) (PreH29 : (cn_aligned nc_pre cn_stride_pre )) (PreH30 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH31 : (a_pre <> 0)) (PreH32 : (w_pre <> 0)) (PreH33 : (c_pre <> 0)) (PreH34 : (params_pre <> 0)) (PreH35 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH36 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH37 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH38 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (0 <= (row_alias (mr_pre) (1))) ”
.

Definition verify_public_neon_partial_solve_wit_9_pure_split_goal_5 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (0 < params_pre)) (PreH14 : (0 < c_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < a_pre)) (PreH17 : (vsl_ok 32 vf2 )) (PreH18 : (vsl_ok 64 vf4 )) (PreH19 : (1 <= mr_pre)) (PreH20 : (mr_pre <= 4)) (PreH21 : (0 < nc_pre)) (PreH22 : (4 <= kc_pre)) (PreH23 : ((kc_pre % ( 4 ) ) = 0)) (PreH24 : (a_stride_pre >= kc_pre)) (PreH25 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH26 : (cm_stride_pre >= (4 * nc_pre ))) (PreH27 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH28 : (cn_stride_pre = 32)) (PreH29 : (cn_aligned nc_pre cn_stride_pre )) (PreH30 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH31 : (a_pre <> 0)) (PreH32 : (w_pre <> 0)) (PreH33 : (c_pre <> 0)) (PreH34 : (params_pre <> 0)) (PreH35 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH36 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH37 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH38 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ ((row_alias (mr_pre) (1)) < mr_pre) ”
.

Definition verify_public_neon_partial_solve_wit_9_pure_split_goal_6 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (0 < params_pre)) (PreH14 : (0 < c_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < a_pre)) (PreH17 : (vsl_ok 32 vf2 )) (PreH18 : (vsl_ok 64 vf4 )) (PreH19 : (1 <= mr_pre)) (PreH20 : (mr_pre <= 4)) (PreH21 : (0 < nc_pre)) (PreH22 : (4 <= kc_pre)) (PreH23 : ((kc_pre % ( 4 ) ) = 0)) (PreH24 : (a_stride_pre >= kc_pre)) (PreH25 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH26 : (cm_stride_pre >= (4 * nc_pre ))) (PreH27 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH28 : (cn_stride_pre = 32)) (PreH29 : (cn_aligned nc_pre cn_stride_pre )) (PreH30 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH31 : (a_pre <> 0)) (PreH32 : (w_pre <> 0)) (PreH33 : (c_pre <> 0)) (PreH34 : (params_pre <> 0)) (PreH35 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH36 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH37 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH38 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (0 <= (row_alias (mr_pre) (2))) ”
.

Definition verify_public_neon_partial_solve_wit_9_pure_split_goal_7 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (0 < params_pre)) (PreH14 : (0 < c_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < a_pre)) (PreH17 : (vsl_ok 32 vf2 )) (PreH18 : (vsl_ok 64 vf4 )) (PreH19 : (1 <= mr_pre)) (PreH20 : (mr_pre <= 4)) (PreH21 : (0 < nc_pre)) (PreH22 : (4 <= kc_pre)) (PreH23 : ((kc_pre % ( 4 ) ) = 0)) (PreH24 : (a_stride_pre >= kc_pre)) (PreH25 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH26 : (cm_stride_pre >= (4 * nc_pre ))) (PreH27 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH28 : (cn_stride_pre = 32)) (PreH29 : (cn_aligned nc_pre cn_stride_pre )) (PreH30 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH31 : (a_pre <> 0)) (PreH32 : (w_pre <> 0)) (PreH33 : (c_pre <> 0)) (PreH34 : (params_pre <> 0)) (PreH35 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH36 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH37 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH38 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ ((row_alias (mr_pre) (2)) < mr_pre) ”
.

Definition verify_public_neon_partial_solve_wit_9_pure_split_goal_8 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (0 < params_pre)) (PreH14 : (0 < c_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < a_pre)) (PreH17 : (vsl_ok 32 vf2 )) (PreH18 : (vsl_ok 64 vf4 )) (PreH19 : (1 <= mr_pre)) (PreH20 : (mr_pre <= 4)) (PreH21 : (0 < nc_pre)) (PreH22 : (4 <= kc_pre)) (PreH23 : ((kc_pre % ( 4 ) ) = 0)) (PreH24 : (a_stride_pre >= kc_pre)) (PreH25 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH26 : (cm_stride_pre >= (4 * nc_pre ))) (PreH27 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH28 : (cn_stride_pre = 32)) (PreH29 : (cn_aligned nc_pre cn_stride_pre )) (PreH30 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH31 : (a_pre <> 0)) (PreH32 : (w_pre <> 0)) (PreH33 : (c_pre <> 0)) (PreH34 : (params_pre <> 0)) (PreH35 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH36 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH37 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH38 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (0 <= (row_alias (mr_pre) (3))) ”
.

Definition verify_public_neon_partial_solve_wit_9_pure_split_goal_9 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (0 < params_pre)) (PreH14 : (0 < c_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < a_pre)) (PreH17 : (vsl_ok 32 vf2 )) (PreH18 : (vsl_ok 64 vf4 )) (PreH19 : (1 <= mr_pre)) (PreH20 : (mr_pre <= 4)) (PreH21 : (0 < nc_pre)) (PreH22 : (4 <= kc_pre)) (PreH23 : ((kc_pre % ( 4 ) ) = 0)) (PreH24 : (a_stride_pre >= kc_pre)) (PreH25 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH26 : (cm_stride_pre >= (4 * nc_pre ))) (PreH27 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH28 : (cn_stride_pre = 32)) (PreH29 : (cn_aligned nc_pre cn_stride_pre )) (PreH30 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH31 : (a_pre <> 0)) (PreH32 : (w_pre <> 0)) (PreH33 : (c_pre <> 0)) (PreH34 : (params_pre <> 0)) (PreH35 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH36 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH37 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH38 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ ((row_alias (mr_pre) (3)) < mr_pre) ”
.

Definition verify_public_neon_partial_solve_wit_9_pure_split_goal_10 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (0 < params_pre)) (PreH14 : (0 < c_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < a_pre)) (PreH17 : (vsl_ok 32 vf2 )) (PreH18 : (vsl_ok 64 vf4 )) (PreH19 : (1 <= mr_pre)) (PreH20 : (mr_pre <= 4)) (PreH21 : (0 < nc_pre)) (PreH22 : (4 <= kc_pre)) (PreH23 : ((kc_pre % ( 4 ) ) = 0)) (PreH24 : (a_stride_pre >= kc_pre)) (PreH25 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH26 : (cm_stride_pre >= (4 * nc_pre ))) (PreH27 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH28 : (cn_stride_pre = 32)) (PreH29 : (cn_aligned nc_pre cn_stride_pre )) (PreH30 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH31 : (a_pre <> 0)) (PreH32 : (w_pre <> 0)) (PreH33 : (c_pre <> 0)) (PreH34 : (params_pre <> 0)) (PreH35 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH36 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH37 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH38 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (vsl_ok 8 canonical_vl8 ) ”
.

Definition verify_public_neon_partial_solve_wit_9_pure_split_goal_11 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (0 < params_pre)) (PreH14 : (0 < c_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < a_pre)) (PreH17 : (vsl_ok 32 vf2 )) (PreH18 : (vsl_ok 64 vf4 )) (PreH19 : (1 <= mr_pre)) (PreH20 : (mr_pre <= 4)) (PreH21 : (0 < nc_pre)) (PreH22 : (4 <= kc_pre)) (PreH23 : ((kc_pre % ( 4 ) ) = 0)) (PreH24 : (a_stride_pre >= kc_pre)) (PreH25 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH26 : (cm_stride_pre >= (4 * nc_pre ))) (PreH27 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH28 : (cn_stride_pre = 32)) (PreH29 : (cn_aligned nc_pre cn_stride_pre )) (PreH30 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH31 : (a_pre <> 0)) (PreH32 : (w_pre <> 0)) (PreH33 : (c_pre <> 0)) (PreH34 : (params_pre <> 0)) (PreH35 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH36 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH37 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH38 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (vsl_ok 16 canonical_vl16 ) ”
.

Definition verify_public_neon_partial_solve_wit_9_aux := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 < params_pre)) (PreH2 : (0 < c_pre)) (PreH3 : (0 < w_pre)) (PreH4 : (0 < a_pre)) (PreH5 : (vsl_ok 32 vf2 )) (PreH6 : (vsl_ok 64 vf4 )) (PreH7 : (1 <= mr_pre)) (PreH8 : (mr_pre <= 4)) (PreH9 : (0 < nc_pre)) (PreH10 : (4 <= kc_pre)) (PreH11 : ((kc_pre % ( 4 ) ) = 0)) (PreH12 : (a_stride_pre >= kc_pre)) (PreH13 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH14 : (cm_stride_pre >= (4 * nc_pre ))) (PreH15 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH16 : (cn_stride_pre = 32)) (PreH17 : (cn_aligned nc_pre cn_stride_pre )) (PreH18 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH19 : (a_pre <> 0)) (PreH20 : (w_pre <> 0)) (PreH21 : (c_pre <> 0)) (PreH22 : (params_pre <> 0)) (PreH23 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH24 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH25 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH26 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (mr_pre = mr_pre) ” 
  &&  “ (nc_pre = nc_pre) ” 
  &&  “ (kc_pre = kc_pre) ” 
  &&  “ (a_stride_pre = a_stride_pre) ” 
  &&  “ (cm_stride_pre = cm_stride_pre) ” 
  &&  “ (a_pre = a_pre) ” 
  &&  “ (w_pre = w_pre) ” 
  &&  “ (c_pre = c_pre) ” 
  &&  “ (params_pre = params_pre) ” 
  &&  “ (1 <= mr_pre) ” 
  &&  “ (mr_pre <= 4) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (mr_pre = mr_pre) ” 
  &&  “ (kc_pre = kc_pre) ” 
  &&  “ (a_pre = a_pre) ” 
  &&  “ (c_pre = c_pre) ” 
  &&  “ (params_pre = params_pre) ” 
  &&  “ (a_stride_pre = a_stride_pre) ” 
  &&  “ (cm_stride_pre = cm_stride_pre) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (a_stride_pre >= kc_pre) ” 
  &&  “ ((a_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (cm_stride_pre >= (4 * nc_pre )) ” 
  &&  “ ((cm_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (0 < a_pre) ” 
  &&  “ (0 < w_pre) ” 
  &&  “ (0 < c_pre) ” 
  &&  “ (0 < params_pre) ” 
  &&  “ ((a_pre + ((row_alias (mr_pre) (0)) * a_stride_pre ) ) = (a_pre + ((row_alias (mr_pre) (0)) * a_stride_pre ) )) ” 
  &&  “ ((c_pre + ((row_alias (mr_pre) (0)) * cm_stride_pre ) ) = (c_pre + ((row_alias (mr_pre) (0)) * cm_stride_pre ) )) ” 
  &&  “ ((a_pre + ((row_alias (mr_pre) (1)) * a_stride_pre ) ) = (a_pre + ((row_alias (mr_pre) (1)) * a_stride_pre ) )) ” 
  &&  “ ((c_pre + ((row_alias (mr_pre) (1)) * cm_stride_pre ) ) = (c_pre + ((row_alias (mr_pre) (1)) * cm_stride_pre ) )) ” 
  &&  “ ((a_pre + ((row_alias (mr_pre) (2)) * a_stride_pre ) ) = (a_pre + ((row_alias (mr_pre) (2)) * a_stride_pre ) )) ” 
  &&  “ ((c_pre + ((row_alias (mr_pre) (2)) * cm_stride_pre ) ) = (c_pre + ((row_alias (mr_pre) (2)) * cm_stride_pre ) )) ” 
  &&  “ ((a_pre + ((row_alias (mr_pre) (3)) * a_stride_pre ) ) = (a_pre + ((row_alias (mr_pre) (3)) * a_stride_pre ) )) ” 
  &&  “ ((c_pre + ((row_alias (mr_pre) (3)) * cm_stride_pre ) ) = (c_pre + ((row_alias (mr_pre) (3)) * cm_stride_pre ) )) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (cn_aligned nc_pre 32 ) ” 
  &&  “ (rows_disjoint mr_pre nc_pre cm_stride_pre 32 ) ” 
  &&  “ (vsl_ok 16 canonical_vl16 ) ” 
  &&  “ (vsl_ok 8 canonical_vl8 ) ” 
  &&  “ ((row_alias (mr_pre) (3)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (3))) ” 
  &&  “ ((row_alias (mr_pre) (2)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (2))) ” 
  &&  “ ((row_alias (mr_pre) (1)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (1))) ” 
  &&  “ ((row_alias (mr_pre) (0)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (0))) ” 
  &&  “ (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre ) ” 
  &&  “ (0 < params_pre) ” 
  &&  “ (0 < c_pre) ” 
  &&  “ (0 < w_pre) ” 
  &&  “ (0 < a_pre) ” 
  &&  “ (vsl_ok 32 vf2 ) ” 
  &&  “ (vsl_ok 64 vf4 ) ” 
  &&  “ (1 <= mr_pre) ” 
  &&  “ (mr_pre <= 4) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (a_stride_pre >= kc_pre) ” 
  &&  “ ((a_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (cm_stride_pre >= (4 * nc_pre )) ” 
  &&  “ ((cm_stride_pre % ( 4 ) ) = 0) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (cn_aligned nc_pre cn_stride_pre ) ” 
  &&  “ (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre ) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (w_pre <> 0) ” 
  &&  “ (c_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ”
  &&  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
.

Definition verify_public_neon_partial_solve_wit_9 := verify_public_neon_partial_solve_wit_9_pure -> verify_public_neon_partial_solve_wit_9_aux.

Definition verify_public_neon_which_implies_wit_1 := 
(
forall (a_pre: Z) (PreH1 : (a_pre <> 0)) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
|--
  “ (0 < a_pre) ”
  &&  (pointer_slot ( &( "a" ) ) a_pre )
) \/
(
forall (a_pre: Z) (PreH1 : (a_pre <> 0)) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
|--
  “ (0 < a_pre) ”
  &&  (pointer_slot ( &( "a" ) ) a_pre )
).

Definition verify_public_neon_which_implies_wit_1_split_goal_1 := 
forall (a_pre: Z) (PreH1 : (a_pre <> 0)) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
|--
  “ (0 < a_pre) ”
.

Definition verify_public_neon_which_implies_wit_1_split_goal_spatial := 
forall (a_pre: Z) (PreH1 : (a_pre <> 0)) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
|--
  (pointer_slot ( &( "a" ) ) a_pre )
.

Definition verify_public_neon_which_implies_wit_2 := 
(
forall (a_pre: Z) ,
  (pointer_slot ( &( "a" ) ) a_pre )
|--
  ((( &( "a" ) )) # Ptr  |-> a_pre)
) \/
(
forall (a_pre: Z) ,
  (pointer_slot ( &( "a" ) ) a_pre )
|--
  ((( &( "a" ) )) # Ptr  |-> a_pre)
).

Definition verify_public_neon_which_implies_wit_2_split_goal_spatial := 
forall (a_pre: Z) ,
  (pointer_slot ( &( "a" ) ) a_pre )
|--
  ((( &( "a" ) )) # Ptr  |-> a_pre)
.

Definition verify_public_neon_which_implies_wit_3 := 
(
forall (w_pre: Z) (PreH1 : (w_pre <> 0)) ,
  ((( &( "w" ) )) # Ptr  |-> w_pre)
|--
  “ (0 < w_pre) ”
  &&  (pointer_slot ( &( "w" ) ) w_pre )
) \/
(
forall (w_pre: Z) (PreH1 : (w_pre <> 0)) ,
  ((( &( "w" ) )) # Ptr  |-> w_pre)
|--
  “ (0 < w_pre) ”
  &&  (pointer_slot ( &( "w" ) ) w_pre )
).

Definition verify_public_neon_which_implies_wit_3_split_goal_1 := 
forall (w_pre: Z) (PreH1 : (w_pre <> 0)) ,
  ((( &( "w" ) )) # Ptr  |-> w_pre)
|--
  “ (0 < w_pre) ”
.

Definition verify_public_neon_which_implies_wit_3_split_goal_spatial := 
forall (w_pre: Z) (PreH1 : (w_pre <> 0)) ,
  ((( &( "w" ) )) # Ptr  |-> w_pre)
|--
  (pointer_slot ( &( "w" ) ) w_pre )
.

Definition verify_public_neon_which_implies_wit_4 := 
(
forall (w_pre: Z) ,
  (pointer_slot ( &( "w" ) ) w_pre )
|--
  ((( &( "w" ) )) # Ptr  |-> w_pre)
) \/
(
forall (w_pre: Z) ,
  (pointer_slot ( &( "w" ) ) w_pre )
|--
  ((( &( "w" ) )) # Ptr  |-> w_pre)
).

Definition verify_public_neon_which_implies_wit_4_split_goal_spatial := 
forall (w_pre: Z) ,
  (pointer_slot ( &( "w" ) ) w_pre )
|--
  ((( &( "w" ) )) # Ptr  |-> w_pre)
.

Definition verify_public_neon_which_implies_wit_5 := 
(
forall (c_pre: Z) (PreH1 : (c_pre <> 0)) ,
  ((( &( "c" ) )) # Ptr  |-> c_pre)
|--
  “ (0 < c_pre) ”
  &&  (pointer_slot ( &( "c" ) ) c_pre )
) \/
(
forall (c_pre: Z) (PreH1 : (c_pre <> 0)) ,
  ((( &( "c" ) )) # Ptr  |-> c_pre)
|--
  “ (0 < c_pre) ”
  &&  (pointer_slot ( &( "c" ) ) c_pre )
).

Definition verify_public_neon_which_implies_wit_5_split_goal_1 := 
forall (c_pre: Z) (PreH1 : (c_pre <> 0)) ,
  ((( &( "c" ) )) # Ptr  |-> c_pre)
|--
  “ (0 < c_pre) ”
.

Definition verify_public_neon_which_implies_wit_5_split_goal_spatial := 
forall (c_pre: Z) (PreH1 : (c_pre <> 0)) ,
  ((( &( "c" ) )) # Ptr  |-> c_pre)
|--
  (pointer_slot ( &( "c" ) ) c_pre )
.

Definition verify_public_neon_which_implies_wit_6 := 
(
forall (c_pre: Z) ,
  (pointer_slot ( &( "c" ) ) c_pre )
|--
  ((( &( "c" ) )) # Ptr  |-> c_pre)
) \/
(
forall (c_pre: Z) ,
  (pointer_slot ( &( "c" ) ) c_pre )
|--
  ((( &( "c" ) )) # Ptr  |-> c_pre)
).

Definition verify_public_neon_which_implies_wit_6_split_goal_spatial := 
forall (c_pre: Z) ,
  (pointer_slot ( &( "c" ) ) c_pre )
|--
  ((( &( "c" ) )) # Ptr  |-> c_pre)
.

Definition verify_public_neon_which_implies_wit_7 := 
(
forall (params_pre: Z) (PreH1 : (params_pre <> 0)) ,
  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 < params_pre) ”
  &&  (pointer_slot ( &( "params" ) ) params_pre )
) \/
(
forall (params_pre: Z) (PreH1 : (params_pre <> 0)) ,
  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 < params_pre) ”
  &&  (pointer_slot ( &( "params" ) ) params_pre )
).

Definition verify_public_neon_which_implies_wit_7_split_goal_1 := 
forall (params_pre: Z) (PreH1 : (params_pre <> 0)) ,
  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 < params_pre) ”
.

Definition verify_public_neon_which_implies_wit_7_split_goal_spatial := 
forall (params_pre: Z) (PreH1 : (params_pre <> 0)) ,
  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  (pointer_slot ( &( "params" ) ) params_pre )
.

Definition verify_public_neon_which_implies_wit_8 := 
(
forall (params_pre: Z) ,
  (pointer_slot ( &( "params" ) ) params_pre )
|--
  ((( &( "params" ) )) # Ptr  |-> params_pre)
) \/
(
forall (params_pre: Z) ,
  (pointer_slot ( &( "params" ) ) params_pre )
|--
  ((( &( "params" ) )) # Ptr  |-> params_pre)
).

Definition verify_public_neon_which_implies_wit_8_split_goal_spatial := 
forall (params_pre: Z) ,
  (pointer_slot ( &( "params" ) ) params_pre )
|--
  ((( &( "params" ) )) # Ptr  |-> params_pre)
.

Module Type VC_Correct.


Axiom proof_of_verify_public_neon_return_wit_1 : verify_public_neon_return_wit_1.
Axiom proof_of_verify_public_neon_partial_solve_wit_1_pure : verify_public_neon_partial_solve_wit_1_pure.
Axiom proof_of_verify_public_neon_partial_solve_wit_1 : verify_public_neon_partial_solve_wit_1.
Axiom proof_of_verify_public_neon_partial_solve_wit_2 : verify_public_neon_partial_solve_wit_2.
Axiom proof_of_verify_public_neon_partial_solve_wit_3_pure : verify_public_neon_partial_solve_wit_3_pure.
Axiom proof_of_verify_public_neon_partial_solve_wit_3 : verify_public_neon_partial_solve_wit_3.
Axiom proof_of_verify_public_neon_partial_solve_wit_4 : verify_public_neon_partial_solve_wit_4.
Axiom proof_of_verify_public_neon_partial_solve_wit_5_pure : verify_public_neon_partial_solve_wit_5_pure.
Axiom proof_of_verify_public_neon_partial_solve_wit_5 : verify_public_neon_partial_solve_wit_5.
Axiom proof_of_verify_public_neon_partial_solve_wit_6 : verify_public_neon_partial_solve_wit_6.
Axiom proof_of_verify_public_neon_partial_solve_wit_7_pure : verify_public_neon_partial_solve_wit_7_pure.
Axiom proof_of_verify_public_neon_partial_solve_wit_7 : verify_public_neon_partial_solve_wit_7.
Axiom proof_of_verify_public_neon_partial_solve_wit_8 : verify_public_neon_partial_solve_wit_8.
Axiom proof_of_verify_public_neon_partial_solve_wit_9_pure : verify_public_neon_partial_solve_wit_9_pure.
Axiom proof_of_verify_public_neon_partial_solve_wit_9 : verify_public_neon_partial_solve_wit_9.
Axiom proof_of_verify_public_neon_which_implies_wit_1 : verify_public_neon_which_implies_wit_1.
Axiom proof_of_verify_public_neon_which_implies_wit_2 : verify_public_neon_which_implies_wit_2.
Axiom proof_of_verify_public_neon_which_implies_wit_3 : verify_public_neon_which_implies_wit_3.
Axiom proof_of_verify_public_neon_which_implies_wit_4 : verify_public_neon_which_implies_wit_4.
Axiom proof_of_verify_public_neon_which_implies_wit_5 : verify_public_neon_which_implies_wit_5.
Axiom proof_of_verify_public_neon_which_implies_wit_6 : verify_public_neon_which_implies_wit_6.
Axiom proof_of_verify_public_neon_which_implies_wit_7 : verify_public_neon_which_implies_wit_7.
Axiom proof_of_verify_public_neon_which_implies_wit_8 : verify_public_neon_which_implies_wit_8.

End VC_Correct.
