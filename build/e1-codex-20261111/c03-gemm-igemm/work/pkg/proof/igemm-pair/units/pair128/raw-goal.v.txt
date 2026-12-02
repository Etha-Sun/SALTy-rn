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
Require Import NeonLib.NeonLib.
Require Import C03Gemm.OutputState.
Require Import NeonLib.NeonLib.
Require Import FloatIndirect.InputMapping C03Gemm.RowsHeap IgemmCursor.
Require Import C03Gemm.KernelSpec C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress IgemmModel.
Require Import FloatIndirect.InputMapping C03Gemm.KernelSpec IgemmConditions.
Require Import VektoRvv.RvvModel C03Msg35Support.Pairing C03Msg35Support.PairOutput.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.

(*----- Function equivalent_igemm -----*)

Definition equivalent_igemm_return_wit_1 := 
(
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (Y: (@list fp32)) (X: (@list fp32)) (retval: Z) (PreH1 : (comparator_success retval )) (PreH2 : (comparator_success retval )) (PreH3 : (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W X lo hi )) (PreH4 : (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W Y lo hi )) (PreH5 : (values_agree nc_pre X Y )) (PreH6 : (mr_pre = 1)) (PreH7 : (0 < nc_pre)) (PreH8 : (4 <= kc_pre)) (PreH9 : ((kc_pre % ( 4 ) ) = 0)) (PreH10 : (8 <= ks_pre)) (PreH11 : ((ks_pre % ( 8 ) ) = 0)) (PreH12 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH13 : (cn_stride_pre = 32)) (PreH14 : (vsl_ok 16 vf4 )) (PreH15 : (a_pre <> 0)) (PreH16 : (w_pre <> 0)) (PreH17 : (c_neon_pre <> 0)) (PreH18 : (params_pre <> 0)) (PreH19 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH20 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH21 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH22 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH23 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH24 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH25 : ((c_neon_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH26 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) (PreH27 : (c_rvv_pre <> 0)) (PreH28 : ((c_rvv_pre + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  (outputs_paired nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W lo hi c_neon_pre c_rvv_pre )
  **  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (retval = 1) ”
  &&  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  (outputs_paired nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W lo hi c_neon_pre c_rvv_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
) \/
(
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (Y: (@list fp32)) (X: (@list fp32)) (retval: Z) (PreH1 : (comparator_success retval )) (PreH2 : (comparator_success retval )) (PreH3 : (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W X lo hi )) (PreH4 : (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W Y lo hi )) (PreH5 : (values_agree nc_pre X Y )) (PreH6 : (mr_pre = 1)) (PreH7 : (0 < nc_pre)) (PreH8 : (4 <= kc_pre)) (PreH9 : ((kc_pre % ( 4 ) ) = 0)) (PreH10 : (8 <= ks_pre)) (PreH11 : ((ks_pre % ( 8 ) ) = 0)) (PreH12 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH13 : (cn_stride_pre = 32)) (PreH14 : (vsl_ok 16 vf4 )) (PreH15 : (a_pre <> 0)) (PreH16 : (w_pre <> 0)) (PreH17 : (c_neon_pre <> 0)) (PreH18 : (params_pre <> 0)) (PreH19 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH20 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH21 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH22 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH23 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH24 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH25 : ((c_neon_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH26 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) (PreH27 : (c_rvv_pre <> 0)) (PreH28 : ((c_rvv_pre + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  TT && emp 
|--
  “ (retval = 1) ”
  &&  emp
).

Definition equivalent_igemm_return_wit_1_split_goal_1 := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (Y: (@list fp32)) (X: (@list fp32)) (retval: Z) (PreH1 : (comparator_success retval )) (PreH2 : (comparator_success retval )) (PreH3 : (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W X lo hi )) (PreH4 : (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W Y lo hi )) (PreH5 : (values_agree nc_pre X Y )) (PreH6 : (mr_pre = 1)) (PreH7 : (0 < nc_pre)) (PreH8 : (4 <= kc_pre)) (PreH9 : ((kc_pre % ( 4 ) ) = 0)) (PreH10 : (8 <= ks_pre)) (PreH11 : ((ks_pre % ( 8 ) ) = 0)) (PreH12 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH13 : (cn_stride_pre = 32)) (PreH14 : (vsl_ok 16 vf4 )) (PreH15 : (a_pre <> 0)) (PreH16 : (w_pre <> 0)) (PreH17 : (c_neon_pre <> 0)) (PreH18 : (params_pre <> 0)) (PreH19 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH20 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH21 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH22 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH23 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH24 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH25 : ((c_neon_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH26 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) (PreH27 : (c_rvv_pre <> 0)) (PreH28 : ((c_rvv_pre + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  (retval = 1)
.

Definition equivalent_igemm_partial_solve_wit_1_pure := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (PreH1 : (mr_pre = 1)) (PreH2 : (0 < nc_pre)) (PreH3 : (4 <= kc_pre)) (PreH4 : ((kc_pre % ( 4 ) ) = 0)) (PreH5 : (8 <= ks_pre)) (PreH6 : ((ks_pre % ( 8 ) ) = 0)) (PreH7 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH8 : (cn_stride_pre = 32)) (PreH9 : (vsl_ok 16 vf4 )) (PreH10 : (a_pre <> 0)) (PreH11 : (w_pre <> 0)) (PreH12 : (c_neon_pre <> 0)) (PreH13 : (params_pre <> 0)) (PreH14 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH15 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH16 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH17 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH18 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH19 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH20 : ((c_neon_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH21 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) (PreH22 : (c_rvv_pre <> 0)) (PreH23 : ((c_rvv_pre + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "ks" ) )) # UInt64  |-> ks_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c_neon" ) )) # Ptr  |-> c_neon_pre)
  **  ((( &( "c_rvv" ) )) # Ptr  |-> c_rvv_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "a_offset" ) )) # UInt64  |-> a_offset_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  (output_rows 1 c_neon_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_rows 1 c_rvv_pre cm_stride_pre nc_pre )
|--
  “ (mr_pre = 1) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (8 <= ks_pre) ” 
  &&  “ ((ks_pre % ( 8 ) ) = 0) ” 
  &&  “ ((a_offset_pre % ( 4 ) ) = 0) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (vsl_ok 16 vf4 ) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (w_pre <> 0) ” 
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ ((Zlength (Entries)) = (ks_pre ÷ 8 )) ” 
  &&  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks ) ” 
  &&  “ (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M ) ” 
  &&  “ (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi ) ” 
  &&  “ ((a_pre + ks_pre ) <= UINT64_MAX) ” 
  &&  “ ((c_neon_pre + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX) ”
.

Definition equivalent_igemm_partial_solve_wit_1_aux := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (PreH1 : (mr_pre = 1)) (PreH2 : (0 < nc_pre)) (PreH3 : (4 <= kc_pre)) (PreH4 : ((kc_pre % ( 4 ) ) = 0)) (PreH5 : (8 <= ks_pre)) (PreH6 : ((ks_pre % ( 8 ) ) = 0)) (PreH7 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH8 : (cn_stride_pre = 32)) (PreH9 : (vsl_ok 16 vf4 )) (PreH10 : (a_pre <> 0)) (PreH11 : (w_pre <> 0)) (PreH12 : (c_neon_pre <> 0)) (PreH13 : (params_pre <> 0)) (PreH14 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH15 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH16 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH17 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH18 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH19 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH20 : ((c_neon_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH21 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) (PreH22 : (c_rvv_pre <> 0)) (PreH23 : ((c_rvv_pre + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  (output_rows 1 c_neon_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_rows 1 c_rvv_pre cm_stride_pre nc_pre )
|--
  “ (mr_pre = 1) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (8 <= ks_pre) ” 
  &&  “ ((ks_pre % ( 8 ) ) = 0) ” 
  &&  “ ((a_offset_pre % ( 4 ) ) = 0) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (vsl_ok 16 vf4 ) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (w_pre <> 0) ” 
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ ((Zlength (Entries)) = (ks_pre ÷ 8 )) ” 
  &&  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks ) ” 
  &&  “ (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M ) ” 
  &&  “ (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi ) ” 
  &&  “ ((a_pre + ks_pre ) <= UINT64_MAX) ” 
  &&  “ ((c_neon_pre + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (mr_pre = 1) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (8 <= ks_pre) ” 
  &&  “ ((ks_pre % ( 8 ) ) = 0) ” 
  &&  “ ((a_offset_pre % ( 4 ) ) = 0) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (vsl_ok 16 vf4 ) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (w_pre <> 0) ” 
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ ((Zlength (Entries)) = (ks_pre ÷ 8 )) ” 
  &&  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks ) ” 
  &&  “ (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M ) ” 
  &&  “ (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi ) ” 
  &&  “ ((a_pre + ks_pre ) <= UINT64_MAX) ” 
  &&  “ ((c_neon_pre + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ ((c_rvv_pre + (4 * nc_pre ) ) <= UINT64_MAX) ”
  &&  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  (output_rows 1 c_neon_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_rows 1 c_rvv_pre cm_stride_pre nc_pre )
.

Definition equivalent_igemm_partial_solve_wit_1 := equivalent_igemm_partial_solve_wit_1_pure -> equivalent_igemm_partial_solve_wit_1_aux.

Definition equivalent_igemm_partial_solve_wit_2_pure := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (PreH1 : (mr_pre = 1)) (PreH2 : (0 < nc_pre)) (PreH3 : (4 <= kc_pre)) (PreH4 : ((kc_pre % ( 4 ) ) = 0)) (PreH5 : (8 <= ks_pre)) (PreH6 : ((ks_pre % ( 8 ) ) = 0)) (PreH7 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH8 : (cn_stride_pre = 32)) (PreH9 : (vsl_ok 16 vf4 )) (PreH10 : (a_pre <> 0)) (PreH11 : (w_pre <> 0)) (PreH12 : (c_neon_pre <> 0)) (PreH13 : (params_pre <> 0)) (PreH14 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH15 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH16 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH17 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH18 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH19 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH20 : ((c_neon_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH21 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) (PreH22 : (c_rvv_pre <> 0)) (PreH23 : ((c_rvv_pre + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  (output_done 1 c_neon_pre cm_stride_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (cons ((flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "ks" ) )) # UInt64  |-> ks_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c_neon" ) )) # Ptr  |-> c_neon_pre)
  **  ((( &( "c_rvv" ) )) # Ptr  |-> c_rvv_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "a_offset" ) )) # UInt64  |-> a_offset_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (output_rows 1 c_rvv_pre cm_stride_pre nc_pre )
|--
  “ (mr_pre = 1) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (8 <= ks_pre) ” 
  &&  “ ((ks_pre % ( 8 ) ) = 0) ” 
  &&  “ ((a_offset_pre % ( 4 ) ) = 0) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (vsl_ok 16 vf4 ) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (w_pre <> 0) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ ((Zlength (Entries)) = (ks_pre ÷ 8 )) ” 
  &&  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks ) ” 
  &&  “ (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M ) ” 
  &&  “ (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi ) ” 
  &&  “ ((a_pre + ks_pre ) <= UINT64_MAX) ” 
  &&  “ ((c_rvv_pre + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX) ”
.

Definition equivalent_igemm_partial_solve_wit_2_aux := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (PreH1 : (mr_pre = 1)) (PreH2 : (0 < nc_pre)) (PreH3 : (4 <= kc_pre)) (PreH4 : ((kc_pre % ( 4 ) ) = 0)) (PreH5 : (8 <= ks_pre)) (PreH6 : ((ks_pre % ( 8 ) ) = 0)) (PreH7 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH8 : (cn_stride_pre = 32)) (PreH9 : (vsl_ok 16 vf4 )) (PreH10 : (a_pre <> 0)) (PreH11 : (w_pre <> 0)) (PreH12 : (c_neon_pre <> 0)) (PreH13 : (params_pre <> 0)) (PreH14 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH15 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH16 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH17 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH18 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH19 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH20 : ((c_neon_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH21 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) (PreH22 : (c_rvv_pre <> 0)) (PreH23 : ((c_rvv_pre + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  (output_done 1 c_neon_pre cm_stride_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (cons ((flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_rows 1 c_rvv_pre cm_stride_pre nc_pre )
|--
  “ (mr_pre = 1) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (8 <= ks_pre) ” 
  &&  “ ((ks_pre % ( 8 ) ) = 0) ” 
  &&  “ ((a_offset_pre % ( 4 ) ) = 0) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (vsl_ok 16 vf4 ) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (w_pre <> 0) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ ((Zlength (Entries)) = (ks_pre ÷ 8 )) ” 
  &&  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks ) ” 
  &&  “ (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M ) ” 
  &&  “ (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi ) ” 
  &&  “ ((a_pre + ks_pre ) <= UINT64_MAX) ” 
  &&  “ ((c_rvv_pre + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (mr_pre = 1) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (8 <= ks_pre) ” 
  &&  “ ((ks_pre % ( 8 ) ) = 0) ” 
  &&  “ ((a_offset_pre % ( 4 ) ) = 0) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (vsl_ok 16 vf4 ) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (w_pre <> 0) ” 
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ ((Zlength (Entries)) = (ks_pre ÷ 8 )) ” 
  &&  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks ) ” 
  &&  “ (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M ) ” 
  &&  “ (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi ) ” 
  &&  “ ((a_pre + ks_pre ) <= UINT64_MAX) ” 
  &&  “ ((c_neon_pre + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ ((c_rvv_pre + (4 * nc_pre ) ) <= UINT64_MAX) ”
  &&  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  (output_rows 1 c_rvv_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_done 1 c_neon_pre cm_stride_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (cons ((flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
.

Definition equivalent_igemm_partial_solve_wit_2 := equivalent_igemm_partial_solve_wit_2_pure -> equivalent_igemm_partial_solve_wit_2_aux.

Definition equivalent_igemm_partial_solve_wit_3 := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (PreH1 : (mr_pre = 1)) (PreH2 : (0 < nc_pre)) (PreH3 : (4 <= kc_pre)) (PreH4 : ((kc_pre % ( 4 ) ) = 0)) (PreH5 : (8 <= ks_pre)) (PreH6 : ((ks_pre % ( 8 ) ) = 0)) (PreH7 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH8 : (cn_stride_pre = 32)) (PreH9 : (vsl_ok 16 vf4 )) (PreH10 : (a_pre <> 0)) (PreH11 : (w_pre <> 0)) (PreH12 : (c_neon_pre <> 0)) (PreH13 : (params_pre <> 0)) (PreH14 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH15 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH16 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH17 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH18 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH19 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH20 : ((c_neon_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH21 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) (PreH22 : (c_rvv_pre <> 0)) (PreH23 : ((c_rvv_pre + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  (output_done 1 c_rvv_pre cm_stride_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (cons ((flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_done 1 c_neon_pre cm_stride_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (cons ((flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
|--
  “ (mr_pre = 1) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (8 <= ks_pre) ” 
  &&  “ ((ks_pre % ( 8 ) ) = 0) ” 
  &&  “ ((a_offset_pre % ( 4 ) ) = 0) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (vsl_ok 16 vf4 ) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (w_pre <> 0) ” 
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ ((Zlength (Entries)) = (ks_pre ÷ 8 )) ” 
  &&  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks ) ” 
  &&  “ (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M ) ” 
  &&  “ (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi ) ” 
  &&  “ ((a_pre + ks_pre ) <= UINT64_MAX) ” 
  &&  “ ((c_neon_pre + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ ((c_rvv_pre + (4 * nc_pre ) ) <= UINT64_MAX) ”
  &&  (output_done 1 c_neon_pre cm_stride_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (cons ((flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
  **  (output_done 1 c_rvv_pre cm_stride_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (cons ((flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
  **  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition equivalent_igemm_partial_solve_wit_4_pure := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (Y: (@list fp32)) (X: (@list fp32)) (PreH1 : (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W X lo hi )) (PreH2 : (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W Y lo hi )) (PreH3 : (values_agree nc_pre X Y )) (PreH4 : (mr_pre = 1)) (PreH5 : (0 < nc_pre)) (PreH6 : (4 <= kc_pre)) (PreH7 : ((kc_pre % ( 4 ) ) = 0)) (PreH8 : (8 <= ks_pre)) (PreH9 : ((ks_pre % ( 8 ) ) = 0)) (PreH10 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH11 : (cn_stride_pre = 32)) (PreH12 : (vsl_ok 16 vf4 )) (PreH13 : (a_pre <> 0)) (PreH14 : (w_pre <> 0)) (PreH15 : (c_neon_pre <> 0)) (PreH16 : (params_pre <> 0)) (PreH17 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH18 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH19 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH20 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH21 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH22 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH23 : ((c_neon_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH24 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) (PreH25 : (c_rvv_pre <> 0)) (PreH26 : ((c_rvv_pre + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "ks" ) )) # UInt64  |-> ks_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c_neon" ) )) # Ptr  |-> c_neon_pre)
  **  ((( &( "c_rvv" ) )) # Ptr  |-> c_rvv_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "a_offset" ) )) # UInt64  |-> a_offset_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full c_neon_pre nc_pre X )
  **  (FloatArray.full c_rvv_pre nc_pre Y )
  **  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (0 <= nc_pre) ” 
  &&  “ (values_agree nc_pre X Y ) ” 
  &&  “ (nc_pre <= UINT64_MAX) ”
.

Definition equivalent_igemm_partial_solve_wit_4_aux := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (Y: (@list fp32)) (X: (@list fp32)) (PreH1 : (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W X lo hi )) (PreH2 : (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W Y lo hi )) (PreH3 : (values_agree nc_pre X Y )) (PreH4 : (mr_pre = 1)) (PreH5 : (0 < nc_pre)) (PreH6 : (4 <= kc_pre)) (PreH7 : ((kc_pre % ( 4 ) ) = 0)) (PreH8 : (8 <= ks_pre)) (PreH9 : ((ks_pre % ( 8 ) ) = 0)) (PreH10 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH11 : (cn_stride_pre = 32)) (PreH12 : (vsl_ok 16 vf4 )) (PreH13 : (a_pre <> 0)) (PreH14 : (w_pre <> 0)) (PreH15 : (c_neon_pre <> 0)) (PreH16 : (params_pre <> 0)) (PreH17 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH18 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH19 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH20 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH21 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH22 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH23 : ((c_neon_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH24 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) (PreH25 : (c_rvv_pre <> 0)) (PreH26 : ((c_rvv_pre + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  (FloatArray.full c_neon_pre nc_pre X )
  **  (FloatArray.full c_rvv_pre nc_pre Y )
  **  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (0 <= nc_pre) ” 
  &&  “ (values_agree nc_pre X Y ) ” 
  &&  “ (nc_pre <= UINT64_MAX) ” 
  &&  “ (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W X lo hi ) ” 
  &&  “ (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W Y lo hi ) ” 
  &&  “ (values_agree nc_pre X Y ) ” 
  &&  “ (mr_pre = 1) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (8 <= ks_pre) ” 
  &&  “ ((ks_pre % ( 8 ) ) = 0) ” 
  &&  “ ((a_offset_pre % ( 4 ) ) = 0) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (vsl_ok 16 vf4 ) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (w_pre <> 0) ” 
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ ((Zlength (Entries)) = (ks_pre ÷ 8 )) ” 
  &&  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks ) ” 
  &&  “ (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M ) ” 
  &&  “ (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi ) ” 
  &&  “ ((a_pre + ks_pre ) <= UINT64_MAX) ” 
  &&  “ ((c_neon_pre + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ ((c_rvv_pre + (4 * nc_pre ) ) <= UINT64_MAX) ”
  &&  (FloatArray.full c_neon_pre nc_pre X )
  **  (FloatArray.full c_rvv_pre nc_pre Y )
  **  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition equivalent_igemm_partial_solve_wit_4 := equivalent_igemm_partial_solve_wit_4_pure -> equivalent_igemm_partial_solve_wit_4_aux.

Definition equivalent_igemm_partial_solve_wit_5_pure := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (Y: (@list fp32)) (X: (@list fp32)) (retval: Z) (PreH1 : (comparator_success retval )) (PreH2 : (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W X lo hi )) (PreH3 : (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W Y lo hi )) (PreH4 : (values_agree nc_pre X Y )) (PreH5 : (mr_pre = 1)) (PreH6 : (0 < nc_pre)) (PreH7 : (4 <= kc_pre)) (PreH8 : ((kc_pre % ( 4 ) ) = 0)) (PreH9 : (8 <= ks_pre)) (PreH10 : ((ks_pre % ( 8 ) ) = 0)) (PreH11 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH12 : (cn_stride_pre = 32)) (PreH13 : (vsl_ok 16 vf4 )) (PreH14 : (a_pre <> 0)) (PreH15 : (w_pre <> 0)) (PreH16 : (c_neon_pre <> 0)) (PreH17 : (params_pre <> 0)) (PreH18 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH19 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH20 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH21 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH22 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH23 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH24 : ((c_neon_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH25 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) (PreH26 : (c_rvv_pre <> 0)) (PreH27 : ((c_rvv_pre + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  (FloatArray.full c_neon_pre nc_pre X )
  **  (FloatArray.full c_rvv_pre nc_pre Y )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "ks" ) )) # UInt64  |-> ks_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c_neon" ) )) # Ptr  |-> c_neon_pre)
  **  ((( &( "c_rvv" ) )) # Ptr  |-> c_rvv_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "a_offset" ) )) # UInt64  |-> a_offset_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (comparator_success retval ) ” 
  &&  “ (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W X lo hi ) ” 
  &&  “ (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W Y lo hi ) ” 
  &&  “ (values_agree nc_pre X Y ) ”
.

Definition equivalent_igemm_partial_solve_wit_5_aux := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (Y: (@list fp32)) (X: (@list fp32)) (retval: Z) (PreH1 : (comparator_success retval )) (PreH2 : (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W X lo hi )) (PreH3 : (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W Y lo hi )) (PreH4 : (values_agree nc_pre X Y )) (PreH5 : (mr_pre = 1)) (PreH6 : (0 < nc_pre)) (PreH7 : (4 <= kc_pre)) (PreH8 : ((kc_pre % ( 4 ) ) = 0)) (PreH9 : (8 <= ks_pre)) (PreH10 : ((ks_pre % ( 8 ) ) = 0)) (PreH11 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH12 : (cn_stride_pre = 32)) (PreH13 : (vsl_ok 16 vf4 )) (PreH14 : (a_pre <> 0)) (PreH15 : (w_pre <> 0)) (PreH16 : (c_neon_pre <> 0)) (PreH17 : (params_pre <> 0)) (PreH18 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH19 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH20 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH21 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH22 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH23 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH24 : ((c_neon_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH25 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) (PreH26 : (c_rvv_pre <> 0)) (PreH27 : ((c_rvv_pre + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  (FloatArray.full c_neon_pre nc_pre X )
  **  (FloatArray.full c_rvv_pre nc_pre Y )
  **  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (comparator_success retval ) ” 
  &&  “ (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W X lo hi ) ” 
  &&  “ (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W Y lo hi ) ” 
  &&  “ (values_agree nc_pre X Y ) ” 
  &&  “ (comparator_success retval ) ” 
  &&  “ (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W X lo hi ) ” 
  &&  “ (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W Y lo hi ) ” 
  &&  “ (values_agree nc_pre X Y ) ” 
  &&  “ (mr_pre = 1) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (8 <= ks_pre) ” 
  &&  “ ((ks_pre % ( 8 ) ) = 0) ” 
  &&  “ ((a_offset_pre % ( 4 ) ) = 0) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (vsl_ok 16 vf4 ) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (w_pre <> 0) ” 
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ ((Zlength (Entries)) = (ks_pre ÷ 8 )) ” 
  &&  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks ) ” 
  &&  “ (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M ) ” 
  &&  “ (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi ) ” 
  &&  “ ((a_pre + ks_pre ) <= UINT64_MAX) ” 
  &&  “ ((c_neon_pre + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ ((c_rvv_pre + (4 * nc_pre ) ) <= UINT64_MAX) ”
  &&  (FloatArray.full c_neon_pre nc_pre X )
  **  (FloatArray.full c_rvv_pre nc_pre Y )
  **  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition equivalent_igemm_partial_solve_wit_5 := equivalent_igemm_partial_solve_wit_5_pure -> equivalent_igemm_partial_solve_wit_5_aux.

Definition equivalent_igemm_which_implies_wit_1 := 
(
forall (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (kc_pre: Z) (nc_pre: Z) (hi: fp32) (lo: fp32) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) ,
  (output_done 1 c_neon_pre cm_stride_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (cons ((flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
  **  (output_done 1 c_rvv_pre cm_stride_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (cons ((flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
|--
  EX (Y: (@list fp32))  (X: (@list fp32)) ,
  “ (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W X lo hi ) ” 
  &&  “ (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W Y lo hi ) ” 
  &&  “ (values_agree nc_pre X Y ) ”
  &&  (FloatArray.full c_neon_pre nc_pre X )
  **  (FloatArray.full c_rvv_pre nc_pre Y )
) \/
(
forall (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (kc_pre: Z) (nc_pre: Z) (hi: fp32) (lo: fp32) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) ,
  (output_done 1 c_neon_pre cm_stride_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (cons ((flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
  **  (output_done 1 c_rvv_pre cm_stride_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (cons ((flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
|--
  EX (Y: (@list fp32))  (X: (@list fp32)) ,
  “ (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W X lo hi ) ” 
  &&  “ (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W Y lo hi ) ” 
  &&  “ (values_agree nc_pre X Y ) ”
  &&  (FloatArray.full c_neon_pre nc_pre X )
  **  (FloatArray.full c_rvv_pre nc_pre Y )
).

Definition equivalent_igemm_which_implies_wit_2 := 
(
forall (c_rvv_pre: Z) (c_neon_pre: Z) (kc_pre: Z) (nc_pre: Z) (hi: fp32) (lo: fp32) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Y: (@list fp32)) (X: (@list fp32)) (r: Z) (PreH1 : (comparator_success r )) (PreH2 : (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W X lo hi )) (PreH3 : (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W Y lo hi )) (PreH4 : (values_agree nc_pre X Y )) ,
  (FloatArray.full c_neon_pre nc_pre X )
  **  (FloatArray.full c_rvv_pre nc_pre Y )
|--
  “ (comparator_success r ) ”
  &&  (outputs_paired nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W lo hi c_neon_pre c_rvv_pre )
) \/
(
forall (c_rvv_pre: Z) (c_neon_pre: Z) (kc_pre: Z) (nc_pre: Z) (hi: fp32) (lo: fp32) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Y: (@list fp32)) (X: (@list fp32)) (r: Z) (PreH1 : (comparator_success r )) (PreH2 : (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W X lo hi )) (PreH3 : (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W Y lo hi )) (PreH4 : (values_agree nc_pre X Y )) ,
  (FloatArray.full c_neon_pre nc_pre X )
  **  (FloatArray.full c_rvv_pre nc_pre Y )
|--
  (outputs_paired nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W lo hi c_neon_pre c_rvv_pre )
).

Definition equivalent_igemm_which_implies_wit_2_split_goal_spatial := 
forall (c_rvv_pre: Z) (c_neon_pre: Z) (kc_pre: Z) (nc_pre: Z) (hi: fp32) (lo: fp32) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Y: (@list fp32)) (X: (@list fp32)) (r: Z) (PreH1 : (comparator_success r )) (PreH2 : (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W X lo hi )) (PreH3 : (row_ok nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W Y lo hi )) (PreH4 : (values_agree nc_pre X Y )) ,
  (FloatArray.full c_neon_pre nc_pre X )
  **  (FloatArray.full c_rvv_pre nc_pre Y )
|--
  (outputs_paired nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 ))) W lo hi c_neon_pre c_rvv_pre )
.

Module Type VC_Correct.

Include exact_array_Strategy_Correct.
Include neon_array_Strategy_Correct.

Axiom proof_of_equivalent_igemm_return_wit_1 : equivalent_igemm_return_wit_1.
Axiom proof_of_equivalent_igemm_partial_solve_wit_1_pure : equivalent_igemm_partial_solve_wit_1_pure.
Axiom proof_of_equivalent_igemm_partial_solve_wit_1 : equivalent_igemm_partial_solve_wit_1.
Axiom proof_of_equivalent_igemm_partial_solve_wit_2_pure : equivalent_igemm_partial_solve_wit_2_pure.
Axiom proof_of_equivalent_igemm_partial_solve_wit_2 : equivalent_igemm_partial_solve_wit_2.
Axiom proof_of_equivalent_igemm_partial_solve_wit_3 : equivalent_igemm_partial_solve_wit_3.
Axiom proof_of_equivalent_igemm_partial_solve_wit_4_pure : equivalent_igemm_partial_solve_wit_4_pure.
Axiom proof_of_equivalent_igemm_partial_solve_wit_4 : equivalent_igemm_partial_solve_wit_4.
Axiom proof_of_equivalent_igemm_partial_solve_wit_5_pure : equivalent_igemm_partial_solve_wit_5_pure.
Axiom proof_of_equivalent_igemm_partial_solve_wit_5 : equivalent_igemm_partial_solve_wit_5.
Axiom proof_of_equivalent_igemm_which_implies_wit_1 : equivalent_igemm_which_implies_wit_1.
Axiom proof_of_equivalent_igemm_which_implies_wit_2 : equivalent_igemm_which_implies_wit_2.

End VC_Correct.
