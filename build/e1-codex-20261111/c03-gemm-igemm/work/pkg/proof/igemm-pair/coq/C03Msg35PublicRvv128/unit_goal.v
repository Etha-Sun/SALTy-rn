Require Import VektoRvv.RvvModel C03IgemmNew.Layouts.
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
Require Import VektoRvv.RvvModel.
Require Import NeonLib.NeonLib.
Require Import C03Gemm.OutputState.
Require Import NeonLib.NeonLib.
Require Import FloatIndirect.InputMapping C03Gemm.RowsHeap IgemmCursor.
Require Import C03Gemm.KernelSpec C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress IgemmModel.
Require Import RvvVector RvvOriginalVector IgemmConditions.
Require Import VektoRvv.RvvModel.
Require Import FloatIndirect.InputMapping C03Gemm.KernelSpec IgemmConditions.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.

(*----- Function observe_pointer -----*)

Definition observe_pointer_return_wit_1 := 
(
forall (p_pre: Z) (V: Z) ,
  ((p_pre) # Ptr  |-> V)
|--
  “ (0 <= V) ”
  &&  ((p_pre) # Ptr  |-> V)
) \/
(
forall (V: Z) ,
  TT && emp 
|--
  “ (0 <= V) ”
  &&  emp
).

Definition observe_pointer_return_wit_1_split_goal_1 := 
forall (V: Z) ,
  (0 <= V)
.

(*----- Function public_rvv_igemm -----*)

Definition public_rvv_igemm_entail_wit_1 := 
(
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (PreH1 : (0 <= params_pre)) (PreH2 : (mr_pre = 1)) (PreH3 : (0 < nc_pre)) (PreH4 : (4 <= kc_pre)) (PreH5 : ((kc_pre % ( 4 ) ) = 0)) (PreH6 : (8 <= ks_pre)) (PreH7 : ((ks_pre % ( 8 ) ) = 0)) (PreH8 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH9 : (cn_stride_pre = 32)) (PreH10 : (vsl_ok 16 vf4 )) (PreH11 : (a_pre <> 0)) (PreH12 : (w_pre <> 0)) (PreH13 : (c_pre <> 0)) (PreH14 : (params_pre <> 0)) (PreH15 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH16 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH17 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH18 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH19 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH20 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH21 : ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH22 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) ,
  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  (output_rows 1 c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (params_pre = params_pre) ” 
  &&  “ (0 <= a_offset_pre) ” 
  &&  “ (0 < a_pre) ” 
  &&  “ (0 < w_pre) ” 
  &&  “ (0 < c_pre) ” 
  &&  “ (0 < params_pre) ” 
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
  &&  “ (c_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ ((Zlength (Entries)) = (ks_pre ÷ 8 )) ” 
  &&  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks ) ” 
  &&  “ (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M ) ” 
  &&  “ (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi ) ” 
  &&  “ ((a_pre + ks_pre ) <= UINT64_MAX) ” 
  &&  “ ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX) ”
  &&  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  (output_rows 1 c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
) \/
(
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (PreH1 : (0 <= params_pre)) (PreH2 : (mr_pre = 1)) (PreH3 : (0 < nc_pre)) (PreH4 : (4 <= kc_pre)) (PreH5 : ((kc_pre % ( 4 ) ) = 0)) (PreH6 : (8 <= ks_pre)) (PreH7 : ((ks_pre % ( 8 ) ) = 0)) (PreH8 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH9 : (cn_stride_pre = 32)) (PreH10 : (vsl_ok 16 vf4 )) (PreH11 : (a_pre <> 0)) (PreH12 : (w_pre <> 0)) (PreH13 : (c_pre <> 0)) (PreH14 : (params_pre <> 0)) (PreH15 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH16 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH17 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH18 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH19 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH20 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH21 : ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH22 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) ,
  TT && emp 
|--
  “ (0 < c_pre) ” 
  &&  “ (0 < w_pre) ” 
  &&  “ (0 < a_pre) ” 
  &&  “ (0 <= a_offset_pre) ”
  &&  emp
).

Definition public_rvv_igemm_entail_wit_1_split_goal_1 := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (PreH1 : (0 <= params_pre)) (PreH2 : (mr_pre = 1)) (PreH3 : (0 < nc_pre)) (PreH4 : (4 <= kc_pre)) (PreH5 : ((kc_pre % ( 4 ) ) = 0)) (PreH6 : (8 <= ks_pre)) (PreH7 : ((ks_pre % ( 8 ) ) = 0)) (PreH8 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH9 : (cn_stride_pre = 32)) (PreH10 : (vsl_ok 16 vf4 )) (PreH11 : (a_pre <> 0)) (PreH12 : (w_pre <> 0)) (PreH13 : (c_pre <> 0)) (PreH14 : (params_pre <> 0)) (PreH15 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH16 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH17 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH18 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH19 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH20 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH21 : ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH22 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) ,
  (0 < c_pre)
.

Definition public_rvv_igemm_entail_wit_1_split_goal_2 := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (PreH1 : (0 <= params_pre)) (PreH2 : (mr_pre = 1)) (PreH3 : (0 < nc_pre)) (PreH4 : (4 <= kc_pre)) (PreH5 : ((kc_pre % ( 4 ) ) = 0)) (PreH6 : (8 <= ks_pre)) (PreH7 : ((ks_pre % ( 8 ) ) = 0)) (PreH8 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH9 : (cn_stride_pre = 32)) (PreH10 : (vsl_ok 16 vf4 )) (PreH11 : (a_pre <> 0)) (PreH12 : (w_pre <> 0)) (PreH13 : (c_pre <> 0)) (PreH14 : (params_pre <> 0)) (PreH15 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH16 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH17 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH18 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH19 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH20 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH21 : ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH22 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) ,
  (0 < w_pre)
.

Definition public_rvv_igemm_entail_wit_1_split_goal_3 := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (PreH1 : (0 <= params_pre)) (PreH2 : (mr_pre = 1)) (PreH3 : (0 < nc_pre)) (PreH4 : (4 <= kc_pre)) (PreH5 : ((kc_pre % ( 4 ) ) = 0)) (PreH6 : (8 <= ks_pre)) (PreH7 : ((ks_pre % ( 8 ) ) = 0)) (PreH8 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH9 : (cn_stride_pre = 32)) (PreH10 : (vsl_ok 16 vf4 )) (PreH11 : (a_pre <> 0)) (PreH12 : (w_pre <> 0)) (PreH13 : (c_pre <> 0)) (PreH14 : (params_pre <> 0)) (PreH15 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH16 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH17 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH18 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH19 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH20 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH21 : ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH22 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) ,
  (0 < a_pre)
.

Definition public_rvv_igemm_entail_wit_1_split_goal_4 := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (PreH1 : (0 <= params_pre)) (PreH2 : (mr_pre = 1)) (PreH3 : (0 < nc_pre)) (PreH4 : (4 <= kc_pre)) (PreH5 : ((kc_pre % ( 4 ) ) = 0)) (PreH6 : (8 <= ks_pre)) (PreH7 : ((ks_pre % ( 8 ) ) = 0)) (PreH8 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH9 : (cn_stride_pre = 32)) (PreH10 : (vsl_ok 16 vf4 )) (PreH11 : (a_pre <> 0)) (PreH12 : (w_pre <> 0)) (PreH13 : (c_pre <> 0)) (PreH14 : (params_pre <> 0)) (PreH15 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH16 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH17 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH18 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH19 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH20 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH21 : ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH22 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) ,
  (0 <= a_offset_pre)
.

Definition public_rvv_igemm_return_wit_1 := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (params_copy: Z) (PreH1 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH2 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH3 : (packed_wf nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) W M )) (PreH4 : (params_copy = params_pre)) (PreH5 : (0 <= a_offset_pre)) (PreH6 : (0 < a_pre)) (PreH7 : (0 < w_pre)) (PreH8 : (0 < c_pre)) (PreH9 : (0 < params_pre)) (PreH10 : (mr_pre = 1)) (PreH11 : (0 < nc_pre)) (PreH12 : (4 <= kc_pre)) (PreH13 : ((kc_pre % ( 4 ) ) = 0)) (PreH14 : (8 <= ks_pre)) (PreH15 : ((ks_pre % ( 8 ) ) = 0)) (PreH16 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH17 : (cn_stride_pre = 32)) (PreH18 : (vsl_ok 16 vf4 )) (PreH19 : (a_pre <> 0)) (PreH20 : (w_pre <> 0)) (PreH21 : (c_pre <> 0)) (PreH22 : (params_pre <> 0)) (PreH23 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH24 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH25 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH26 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH27 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH28 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH29 : ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH30 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) ,
  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  (output_done 1 c_pre cm_stride_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (cons ((flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
  **  (input_pool Blocks )
  **  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  (output_done 1 c_pre cm_stride_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) (cons ((flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition public_rvv_igemm_partial_solve_wit_1 := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (PreH1 : (mr_pre = 1)) (PreH2 : (0 < nc_pre)) (PreH3 : (4 <= kc_pre)) (PreH4 : ((kc_pre % ( 4 ) ) = 0)) (PreH5 : (8 <= ks_pre)) (PreH6 : ((ks_pre % ( 8 ) ) = 0)) (PreH7 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH8 : (cn_stride_pre = 32)) (PreH9 : (vsl_ok 16 vf4 )) (PreH10 : (a_pre <> 0)) (PreH11 : (w_pre <> 0)) (PreH12 : (c_pre <> 0)) (PreH13 : (params_pre <> 0)) (PreH14 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH15 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH16 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH17 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH18 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH19 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH20 : ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH21 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) ,
  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  (output_rows 1 c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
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
  &&  “ (c_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ ((Zlength (Entries)) = (ks_pre ÷ 8 )) ” 
  &&  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks ) ” 
  &&  “ (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M ) ” 
  &&  “ (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi ) ” 
  &&  “ ((a_pre + ks_pre ) <= UINT64_MAX) ” 
  &&  “ ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX) ”
  &&  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  (output_rows 1 c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition public_rvv_igemm_partial_solve_wit_2_pure := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (params_copy: Z) (PreH1 : (params_copy = params_pre)) (PreH2 : (0 <= a_offset_pre)) (PreH3 : (0 < a_pre)) (PreH4 : (0 < w_pre)) (PreH5 : (0 < c_pre)) (PreH6 : (0 < params_pre)) (PreH7 : (mr_pre = 1)) (PreH8 : (0 < nc_pre)) (PreH9 : (4 <= kc_pre)) (PreH10 : ((kc_pre % ( 4 ) ) = 0)) (PreH11 : (8 <= ks_pre)) (PreH12 : ((ks_pre % ( 8 ) ) = 0)) (PreH13 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH14 : (cn_stride_pre = 32)) (PreH15 : (vsl_ok 16 vf4 )) (PreH16 : (a_pre <> 0)) (PreH17 : (w_pre <> 0)) (PreH18 : (c_pre <> 0)) (PreH19 : (params_pre <> 0)) (PreH20 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH21 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH22 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH23 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH24 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH25 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH26 : ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH27 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) ,
  ((( &( "params_copy" ) )) # Ptr  |-> params_copy)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "ks" ) )) # UInt64  |-> ks_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "a_offset" ) )) # UInt64  |-> a_offset_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
  **  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  (output_rows 1 c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M ) ”
.

Definition public_rvv_igemm_partial_solve_wit_2_aux := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (params_copy: Z) (PreH1 : (params_copy = params_pre)) (PreH2 : (0 <= a_offset_pre)) (PreH3 : (0 < a_pre)) (PreH4 : (0 < w_pre)) (PreH5 : (0 < c_pre)) (PreH6 : (0 < params_pre)) (PreH7 : (mr_pre = 1)) (PreH8 : (0 < nc_pre)) (PreH9 : (4 <= kc_pre)) (PreH10 : ((kc_pre % ( 4 ) ) = 0)) (PreH11 : (8 <= ks_pre)) (PreH12 : ((ks_pre % ( 8 ) ) = 0)) (PreH13 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH14 : (cn_stride_pre = 32)) (PreH15 : (vsl_ok 16 vf4 )) (PreH16 : (a_pre <> 0)) (PreH17 : (w_pre <> 0)) (PreH18 : (c_pre <> 0)) (PreH19 : (params_pre <> 0)) (PreH20 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH21 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH22 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH23 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH24 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH25 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH26 : ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH27 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) ,
  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  (output_rows 1 c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M ) ” 
  &&  “ (params_copy = params_pre) ” 
  &&  “ (0 <= a_offset_pre) ” 
  &&  “ (0 < a_pre) ” 
  &&  “ (0 < w_pre) ” 
  &&  “ (0 < c_pre) ” 
  &&  “ (0 < params_pre) ” 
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
  &&  “ (c_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ ((Zlength (Entries)) = (ks_pre ÷ 8 )) ” 
  &&  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks ) ” 
  &&  “ (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M ) ” 
  &&  “ (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi ) ” 
  &&  “ ((a_pre + ks_pre ) <= UINT64_MAX) ” 
  &&  “ ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX) ”
  &&  (packed_heap w_pre nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )
  **  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (output_rows 1 c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition public_rvv_igemm_partial_solve_wit_2 := public_rvv_igemm_partial_solve_wit_2_pure -> public_rvv_igemm_partial_solve_wit_2_aux.

Definition public_rvv_igemm_partial_solve_wit_3_pure := 
(
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (params_copy: Z) (PreH1 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH2 : (packed_wf nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) W M )) (PreH3 : (params_copy = params_pre)) (PreH4 : (0 <= a_offset_pre)) (PreH5 : (0 < a_pre)) (PreH6 : (0 < w_pre)) (PreH7 : (0 < c_pre)) (PreH8 : (0 < params_pre)) (PreH9 : (mr_pre = 1)) (PreH10 : (0 < nc_pre)) (PreH11 : (4 <= kc_pre)) (PreH12 : ((kc_pre % ( 4 ) ) = 0)) (PreH13 : (8 <= ks_pre)) (PreH14 : ((ks_pre % ( 8 ) ) = 0)) (PreH15 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH16 : (cn_stride_pre = 32)) (PreH17 : (vsl_ok 16 vf4 )) (PreH18 : (a_pre <> 0)) (PreH19 : (w_pre <> 0)) (PreH20 : (c_pre <> 0)) (PreH21 : (params_pre <> 0)) (PreH22 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH23 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH24 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH25 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH26 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH27 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH28 : ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH29 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) ,
  ((( &( "ks" ) )) # UInt64  |-> ks_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  (packed_heap w_pre nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) W M )
  **  ((( &( "params_copy" ) )) # Ptr  |-> params_copy)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "a_offset" ) )) # UInt64  |-> a_offset_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
  **  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (output_rows 1 c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (vsl_ok 16 vf4 ) ” 
  &&  “ (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi ) ” 
  &&  “ (packed_wf nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) W M ) ” 
  &&  “ (mr_pre = mr_pre) ” 
  &&  “ (nc_pre = nc_pre) ” 
  &&  “ (kc_pre = kc_pre) ” 
  &&  “ (ks_pre = ks_pre) ” 
  &&  “ (a_pre = a_pre) ” 
  &&  “ (w_pre = w_pre) ” 
  &&  “ (c_pre = c_pre) ” 
  &&  “ (cm_stride_pre = cm_stride_pre) ” 
  &&  “ (cn_stride_pre = cn_stride_pre) ” 
  &&  “ (a_offset_pre = a_offset_pre) ” 
  &&  “ (zero_pre = zero_pre) ” 
  &&  “ (params_pre = params_pre) ” 
  &&  “ (mr_pre = mr_pre) ” 
  &&  “ (mr_pre = 1) ” 
  &&  “ (kc_pre = kc_pre) ” 
  &&  “ (ks_pre = ks_pre) ” 
  &&  “ (c_pre = c_pre) ” 
  &&  “ (cm_stride_pre = cm_stride_pre) ” 
  &&  “ (cn_stride_pre = cn_stride_pre) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (a_offset_pre = a_offset_pre) ” 
  &&  “ (zero_pre = zero_pre) ” 
  &&  “ (params_pre = params_pre) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (8 <= ks_pre) ” 
  &&  “ ((ks_pre % ( 8 ) ) = 0) ” 
  &&  “ (0 <= a_offset_pre) ” 
  &&  “ ((a_offset_pre % ( 4 ) ) = 0) ” 
  &&  “ (0 < a_pre) ” 
  &&  “ (0 < w_pre) ” 
  &&  “ (0 < c_pre) ” 
  &&  “ (0 < params_pre) ” 
  &&  “ ((Zlength (Entries)) = (ks_pre ÷ 8 )) ” 
  &&  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks ) ” 
  &&  “ ((a_pre + ks_pre ) <= UINT64_MAX) ” 
  &&  “ ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + (4 * ((8 * ((nc_pre + 7 ) ÷ 8 ) ) * (((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) + 1 ) ) ) ) <= UINT64_MAX) ”
) \/
(
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (params_copy: Z) (PreH1 : (a_offset_pre <= UINT64_MAX)) (PreH2 : (cn_stride_pre <= UINT64_MAX)) (PreH3 : (cm_stride_pre <= UINT64_MAX)) (PreH4 : (mr_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (kc_pre <= UINT64_MAX)) (PreH7 : (ks_pre <= UINT64_MAX)) (PreH8 : (a_offset_pre >= 0)) (PreH9 : (cn_stride_pre >= 0)) (PreH10 : (cm_stride_pre >= 0)) (PreH11 : (mr_pre >= 0)) (PreH12 : (nc_pre >= 0)) (PreH13 : (kc_pre >= 0)) (PreH14 : (ks_pre >= 0)) (PreH15 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH16 : (packed_wf nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) W M )) (PreH17 : (params_copy = params_pre)) (PreH18 : (0 <= a_offset_pre)) (PreH19 : (0 < a_pre)) (PreH20 : (0 < w_pre)) (PreH21 : (0 < c_pre)) (PreH22 : (0 < params_pre)) (PreH23 : (mr_pre = 1)) (PreH24 : (0 < nc_pre)) (PreH25 : (4 <= kc_pre)) (PreH26 : ((kc_pre % ( 4 ) ) = 0)) (PreH27 : (8 <= ks_pre)) (PreH28 : ((ks_pre % ( 8 ) ) = 0)) (PreH29 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH30 : (cn_stride_pre = 32)) (PreH31 : (vsl_ok 16 vf4 )) (PreH32 : (a_pre <> 0)) (PreH33 : (w_pre <> 0)) (PreH34 : (c_pre <> 0)) (PreH35 : (params_pre <> 0)) (PreH36 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH37 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH38 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH39 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH40 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH41 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH42 : ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH43 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) ,
  ((( &( "ks" ) )) # UInt64  |-> ks_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  (packed_heap w_pre nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) W M )
  **  ((( &( "params_copy" ) )) # Ptr  |-> params_copy)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "a_offset" ) )) # UInt64  |-> a_offset_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
  **  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (output_rows 1 c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ ((w_pre + (4 * ((8 * ((nc_pre + 7 ) ÷ 8 ) ) * (((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) + 1 ) ) ) ) <= UINT64_MAX) ”
).

Definition public_rvv_igemm_partial_solve_wit_3_pure_split_goal_1 := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (params_copy: Z) (PreH1 : (a_offset_pre <= UINT64_MAX)) (PreH2 : (cn_stride_pre <= UINT64_MAX)) (PreH3 : (cm_stride_pre <= UINT64_MAX)) (PreH4 : (mr_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (kc_pre <= UINT64_MAX)) (PreH7 : (ks_pre <= UINT64_MAX)) (PreH8 : (a_offset_pre >= 0)) (PreH9 : (cn_stride_pre >= 0)) (PreH10 : (cm_stride_pre >= 0)) (PreH11 : (mr_pre >= 0)) (PreH12 : (nc_pre >= 0)) (PreH13 : (kc_pre >= 0)) (PreH14 : (ks_pre >= 0)) (PreH15 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH16 : (packed_wf nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) W M )) (PreH17 : (params_copy = params_pre)) (PreH18 : (0 <= a_offset_pre)) (PreH19 : (0 < a_pre)) (PreH20 : (0 < w_pre)) (PreH21 : (0 < c_pre)) (PreH22 : (0 < params_pre)) (PreH23 : (mr_pre = 1)) (PreH24 : (0 < nc_pre)) (PreH25 : (4 <= kc_pre)) (PreH26 : ((kc_pre % ( 4 ) ) = 0)) (PreH27 : (8 <= ks_pre)) (PreH28 : ((ks_pre % ( 8 ) ) = 0)) (PreH29 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH30 : (cn_stride_pre = 32)) (PreH31 : (vsl_ok 16 vf4 )) (PreH32 : (a_pre <> 0)) (PreH33 : (w_pre <> 0)) (PreH34 : (c_pre <> 0)) (PreH35 : (params_pre <> 0)) (PreH36 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH37 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH38 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH39 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH40 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH41 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH42 : ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH43 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) ,
  ((( &( "ks" ) )) # UInt64  |-> ks_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  (packed_heap w_pre nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) W M )
  **  ((( &( "params_copy" ) )) # Ptr  |-> params_copy)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "a_offset" ) )) # UInt64  |-> a_offset_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
  **  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (output_rows 1 c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ ((w_pre + (4 * ((8 * ((nc_pre + 7 ) ÷ 8 ) ) * (((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) + 1 ) ) ) ) <= UINT64_MAX) ”
.

Definition public_rvv_igemm_partial_solve_wit_3_aux := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (params_copy: Z) (PreH1 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH2 : (packed_wf nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) W M )) (PreH3 : (params_copy = params_pre)) (PreH4 : (0 <= a_offset_pre)) (PreH5 : (0 < a_pre)) (PreH6 : (0 < w_pre)) (PreH7 : (0 < c_pre)) (PreH8 : (0 < params_pre)) (PreH9 : (mr_pre = 1)) (PreH10 : (0 < nc_pre)) (PreH11 : (4 <= kc_pre)) (PreH12 : ((kc_pre % ( 4 ) ) = 0)) (PreH13 : (8 <= ks_pre)) (PreH14 : ((ks_pre % ( 8 ) ) = 0)) (PreH15 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH16 : (cn_stride_pre = 32)) (PreH17 : (vsl_ok 16 vf4 )) (PreH18 : (a_pre <> 0)) (PreH19 : (w_pre <> 0)) (PreH20 : (c_pre <> 0)) (PreH21 : (params_pre <> 0)) (PreH22 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH23 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH24 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH25 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH26 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH27 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH28 : ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH29 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) ,
  (packed_heap w_pre nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) W M )
  **  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (input_pool Blocks )
  **  (output_rows 1 c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (vsl_ok 16 vf4 ) ” 
  &&  “ (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi ) ” 
  &&  “ (packed_wf nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) W M ) ” 
  &&  “ (mr_pre = mr_pre) ” 
  &&  “ (nc_pre = nc_pre) ” 
  &&  “ (kc_pre = kc_pre) ” 
  &&  “ (ks_pre = ks_pre) ” 
  &&  “ (a_pre = a_pre) ” 
  &&  “ (w_pre = w_pre) ” 
  &&  “ (c_pre = c_pre) ” 
  &&  “ (cm_stride_pre = cm_stride_pre) ” 
  &&  “ (cn_stride_pre = cn_stride_pre) ” 
  &&  “ (a_offset_pre = a_offset_pre) ” 
  &&  “ (zero_pre = zero_pre) ” 
  &&  “ (params_pre = params_pre) ” 
  &&  “ (mr_pre = mr_pre) ” 
  &&  “ (mr_pre = 1) ” 
  &&  “ (kc_pre = kc_pre) ” 
  &&  “ (ks_pre = ks_pre) ” 
  &&  “ (c_pre = c_pre) ” 
  &&  “ (cm_stride_pre = cm_stride_pre) ” 
  &&  “ (cn_stride_pre = cn_stride_pre) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (a_offset_pre = a_offset_pre) ” 
  &&  “ (zero_pre = zero_pre) ” 
  &&  “ (params_pre = params_pre) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (4 <= kc_pre) ” 
  &&  “ ((kc_pre % ( 4 ) ) = 0) ” 
  &&  “ (8 <= ks_pre) ” 
  &&  “ ((ks_pre % ( 8 ) ) = 0) ” 
  &&  “ (0 <= a_offset_pre) ” 
  &&  “ ((a_offset_pre % ( 4 ) ) = 0) ” 
  &&  “ (0 < a_pre) ” 
  &&  “ (0 < w_pre) ” 
  &&  “ (0 < c_pre) ” 
  &&  “ (0 < params_pre) ” 
  &&  “ ((Zlength (Entries)) = (ks_pre ÷ 8 )) ” 
  &&  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks ) ” 
  &&  “ ((a_pre + ks_pre ) <= UINT64_MAX) ” 
  &&  “ ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + (4 * ((8 * ((nc_pre + 7 ) ÷ 8 ) ) * (((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) + 1 ) ) ) ) <= UINT64_MAX) ” 
  &&  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ (packed_wf nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) W M ) ” 
  &&  “ (params_copy = params_pre) ” 
  &&  “ (0 <= a_offset_pre) ” 
  &&  “ (0 < a_pre) ” 
  &&  “ (0 < w_pre) ” 
  &&  “ (0 < c_pre) ” 
  &&  “ (0 < params_pre) ” 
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
  &&  “ (c_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ ((Zlength (Entries)) = (ks_pre ÷ 8 )) ” 
  &&  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks ) ” 
  &&  “ (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M ) ” 
  &&  “ (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi ) ” 
  &&  “ ((a_pre + ks_pre ) <= UINT64_MAX) ” 
  &&  “ ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX) ”
  &&  (input_pool Blocks )
  **  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (packed_heap w_pre nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) W M )
  **  (output_rows 1 c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition public_rvv_igemm_partial_solve_wit_3 := public_rvv_igemm_partial_solve_wit_3_pure -> public_rvv_igemm_partial_solve_wit_3_aux.

Definition public_rvv_igemm_partial_solve_wit_4_pure := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (params_copy: Z) (PreH1 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH2 : (packed_wf nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) W M )) (PreH3 : (params_copy = params_pre)) (PreH4 : (0 <= a_offset_pre)) (PreH5 : (0 < a_pre)) (PreH6 : (0 < w_pre)) (PreH7 : (0 < c_pre)) (PreH8 : (0 < params_pre)) (PreH9 : (mr_pre = 1)) (PreH10 : (0 < nc_pre)) (PreH11 : (4 <= kc_pre)) (PreH12 : ((kc_pre % ( 4 ) ) = 0)) (PreH13 : (8 <= ks_pre)) (PreH14 : ((ks_pre % ( 8 ) ) = 0)) (PreH15 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH16 : (cn_stride_pre = 32)) (PreH17 : (vsl_ok 16 vf4 )) (PreH18 : (a_pre <> 0)) (PreH19 : (w_pre <> 0)) (PreH20 : (c_pre <> 0)) (PreH21 : (params_pre <> 0)) (PreH22 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH23 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH24 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH25 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH26 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH27 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH28 : ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH29 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) ,
  (input_pool Blocks )
  **  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (packed_heap w_pre nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) W M )
  **  (output_done 1 c_pre cm_stride_pre nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) (cons ((flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  ((( &( "ks" ) )) # UInt64  |-> ks_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "params_copy" ) )) # Ptr  |-> params_copy)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "a_offset" ) )) # UInt64  |-> a_offset_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
|--
  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ”
.

Definition public_rvv_igemm_partial_solve_wit_4_aux := 
forall (params_pre: Z) (zero_pre: Z) (a_offset_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_pre: Z) (ks_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (Entries: (@list Z)) (params_copy: Z) (PreH1 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH2 : (packed_wf nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) W M )) (PreH3 : (params_copy = params_pre)) (PreH4 : (0 <= a_offset_pre)) (PreH5 : (0 < a_pre)) (PreH6 : (0 < w_pre)) (PreH7 : (0 < c_pre)) (PreH8 : (0 < params_pre)) (PreH9 : (mr_pre = 1)) (PreH10 : (0 < nc_pre)) (PreH11 : (4 <= kc_pre)) (PreH12 : ((kc_pre % ( 4 ) ) = 0)) (PreH13 : (8 <= ks_pre)) (PreH14 : ((ks_pre % ( 8 ) ) = 0)) (PreH15 : ((a_offset_pre % ( 4 ) ) = 0)) (PreH16 : (cn_stride_pre = 32)) (PreH17 : (vsl_ok 16 vf4 )) (PreH18 : (a_pre <> 0)) (PreH19 : (w_pre <> 0)) (PreH20 : (c_pre <> 0)) (PreH21 : (params_pre <> 0)) (PreH22 : ((Zlength (Entries)) = (ks_pre ÷ 8 ))) (PreH23 : ((Zlength (Refs)) = (ks_pre ÷ 8 ))) (PreH24 : (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks )) (PreH25 : (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M )) (PreH26 : (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi )) (PreH27 : ((a_pre + ks_pre ) <= UINT64_MAX)) (PreH28 : ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH29 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX)) ,
  (input_pool Blocks )
  **  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  (packed_heap w_pre nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) W M )
  **  (output_done 1 c_pre cm_stride_pre nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) (cons ((flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ (packed_wf nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) W M ) ” 
  &&  “ (params_copy = params_pre) ” 
  &&  “ (0 <= a_offset_pre) ” 
  &&  “ (0 < a_pre) ” 
  &&  “ (0 < w_pre) ” 
  &&  “ (0 < c_pre) ” 
  &&  “ (0 < params_pre) ” 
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
  &&  “ (c_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ ((Zlength (Entries)) = (ks_pre ÷ 8 )) ” 
  &&  “ ((Zlength (Refs)) = (ks_pre ÷ 8 )) ” 
  &&  “ (input_mapping (kc_pre ÷ 4 ) zero_pre a_offset_pre Entries Refs Blocks ) ” 
  &&  “ (packed_wf nc_pre (total_depth ((kc_pre ÷ 4 )) (Refs)) W M ) ” 
  &&  “ (igemm_nan_free nc_pre (kc_pre ÷ 4 ) zero_pre Entries Refs Blocks W lo hi ) ” 
  &&  “ ((a_pre + ks_pre ) <= UINT64_MAX) ” 
  &&  “ ((c_pre + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((total_depth ((kc_pre ÷ 4 )) (Refs)) + 1 ) ) ) <= UINT64_MAX) ”
  &&  (packed_heap w_pre nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) W M )
  **  (output_done 1 c_pre cm_stride_pre nc_pre ((ks_pre ÷ 8 ) * (kc_pre ÷ 4 ) ) (cons ((flat_inputs (Blocks) (Refs) ((kc_pre ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
  **  (input_pool Blocks )
  **  (PtrArray.full a_pre (ks_pre ÷ 8 ) Entries )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition public_rvv_igemm_partial_solve_wit_4 := public_rvv_igemm_partial_solve_wit_4_pure -> public_rvv_igemm_partial_solve_wit_4_aux.

Definition public_rvv_igemm_which_implies_wit_1 := 
(
forall (M: (@list Z)) (W: (@list fp32)) (Refs: (@list input_reference)) (ks: Z) (kc: Z) (nc: Z) (w: Z) (PreH1 : ((Zlength (Refs)) = (ks ÷ 8 ))) (PreH2 : (packed_wf nc (total_depth ((kc ÷ 4 )) (Refs)) W M )) ,
  (packed_heap w nc (total_depth ((kc ÷ 4 )) (Refs)) W M )
|--
  “ ((Zlength (Refs)) = (ks ÷ 8 )) ” 
  &&  “ (packed_wf nc ((ks ÷ 8 ) * (kc ÷ 4 ) ) W M ) ”
  &&  (packed_heap w nc ((ks ÷ 8 ) * (kc ÷ 4 ) ) W M )
) \/
(
forall (M: (@list Z)) (W: (@list fp32)) (Refs: (@list input_reference)) (ks: Z) (kc: Z) (nc: Z) (w: Z) (PreH1 : ((Zlength (Refs)) = (ks ÷ 8 ))) (PreH2 : (packed_wf nc (total_depth ((kc ÷ 4 )) (Refs)) W M )) ,
  (packed_heap w nc (total_depth ((kc ÷ 4 )) (Refs)) W M )
|--
  “ (packed_wf nc ((ks ÷ 8 ) * (kc ÷ 4 ) ) W M ) ”
  &&  (packed_heap w nc ((ks ÷ 8 ) * (kc ÷ 4 ) ) W M )
).

Definition public_rvv_igemm_which_implies_wit_1_split_goal_1 := 
forall (M: (@list Z)) (W: (@list fp32)) (Refs: (@list input_reference)) (ks: Z) (kc: Z) (nc: Z) (w: Z) (PreH1 : ((Zlength (Refs)) = (ks ÷ 8 ))) (PreH2 : (packed_wf nc (total_depth ((kc ÷ 4 )) (Refs)) W M )) ,
  (packed_heap w nc (total_depth ((kc ÷ 4 )) (Refs)) W M )
|--
  “ (packed_wf nc ((ks ÷ 8 ) * (kc ÷ 4 ) ) W M ) ”
.

Definition public_rvv_igemm_which_implies_wit_1_split_goal_spatial := 
forall (M: (@list Z)) (W: (@list fp32)) (Refs: (@list input_reference)) (ks: Z) (kc: Z) (nc: Z) (w: Z) (PreH1 : ((Zlength (Refs)) = (ks ÷ 8 ))) (PreH2 : (packed_wf nc (total_depth ((kc ÷ 4 )) (Refs)) W M )) ,
  (packed_heap w nc (total_depth ((kc ÷ 4 )) (Refs)) W M )
|--
  (packed_heap w nc ((ks ÷ 8 ) * (kc ÷ 4 ) ) W M )
.

Definition public_rvv_igemm_which_implies_wit_2 := 
(
forall (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (ks: Z) (kc: Z) (nc: Z) (w: Z) (cm_stride: Z) (c: Z) (PreH1 : ((Zlength (Refs)) = (ks ÷ 8 ))) ,
  (packed_heap w nc ((ks ÷ 8 ) * (kc ÷ 4 ) ) W M )
  **  (output_done 1 c cm_stride nc ((ks ÷ 8 ) * (kc ÷ 4 ) ) (cons ((flat_inputs (Blocks) (Refs) ((kc ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
|--
  “ ((Zlength (Refs)) = (ks ÷ 8 )) ”
  &&  (packed_heap w nc (total_depth ((kc ÷ 4 )) (Refs)) W M )
  **  (output_done 1 c cm_stride nc (total_depth ((kc ÷ 4 )) (Refs)) (cons ((flat_inputs (Blocks) (Refs) ((kc ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
) \/
(
forall (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (ks: Z) (kc: Z) (nc: Z) (w: Z) (cm_stride: Z) (c: Z) (PreH1 : ((Zlength (Refs)) = (ks ÷ 8 ))) ,
  (packed_heap w nc ((ks ÷ 8 ) * (kc ÷ 4 ) ) W M )
  **  (output_done 1 c cm_stride nc ((ks ÷ 8 ) * (kc ÷ 4 ) ) (cons ((flat_inputs (Blocks) (Refs) ((kc ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
|--
  (packed_heap w nc (total_depth ((kc ÷ 4 )) (Refs)) W M )
  **  (output_done 1 c cm_stride nc (total_depth ((kc ÷ 4 )) (Refs)) (cons ((flat_inputs (Blocks) (Refs) ((kc ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
).

Definition public_rvv_igemm_which_implies_wit_2_split_goal_spatial := 
forall (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (Blocks: (@list input_block)) (Refs: (@list input_reference)) (ks: Z) (kc: Z) (nc: Z) (w: Z) (cm_stride: Z) (c: Z) (PreH1 : ((Zlength (Refs)) = (ks ÷ 8 ))) ,
  (packed_heap w nc ((ks ÷ 8 ) * (kc ÷ 4 ) ) W M )
  **  (output_done 1 c cm_stride nc ((ks ÷ 8 ) * (kc ÷ 4 ) ) (cons ((flat_inputs (Blocks) (Refs) ((kc ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
|--
  (packed_heap w nc (total_depth ((kc ÷ 4 )) (Refs)) W M )
  **  (output_done 1 c cm_stride nc (total_depth ((kc ÷ 4 )) (Refs)) (cons ((flat_inputs (Blocks) (Refs) ((kc ÷ 4 )))) ((@nil (@list fp32)))) W lo hi )
.

Module Type VC_Correct.

Include exact_array_Strategy_Correct.
Include neon_array_Strategy_Correct.

Axiom proof_of_observe_pointer_return_wit_1 : observe_pointer_return_wit_1.
Axiom proof_of_public_rvv_igemm_entail_wit_1 : public_rvv_igemm_entail_wit_1.
Axiom proof_of_public_rvv_igemm_return_wit_1 : public_rvv_igemm_return_wit_1.
Axiom proof_of_public_rvv_igemm_partial_solve_wit_1 : public_rvv_igemm_partial_solve_wit_1.
Axiom proof_of_public_rvv_igemm_partial_solve_wit_2_pure : public_rvv_igemm_partial_solve_wit_2_pure.
Axiom proof_of_public_rvv_igemm_partial_solve_wit_2 : public_rvv_igemm_partial_solve_wit_2.
Axiom proof_of_public_rvv_igemm_partial_solve_wit_3_pure : public_rvv_igemm_partial_solve_wit_3_pure.
Axiom proof_of_public_rvv_igemm_partial_solve_wit_3 : public_rvv_igemm_partial_solve_wit_3.
Axiom proof_of_public_rvv_igemm_partial_solve_wit_4_pure : public_rvv_igemm_partial_solve_wit_4_pure.
Axiom proof_of_public_rvv_igemm_partial_solve_wit_4 : public_rvv_igemm_partial_solve_wit_4.
Axiom proof_of_public_rvv_igemm_which_implies_wit_1 : public_rvv_igemm_which_implies_wit_1.
Axiom proof_of_public_rvv_igemm_which_implies_wit_2 : public_rvv_igemm_which_implies_wit_2.

End VC_Correct.
