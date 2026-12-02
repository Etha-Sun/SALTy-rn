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
Require Import C03Gemm.KernelSpec C03Gemm.ProbeGeometry C03Gemm.CursorModel C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress VektoRvv.RvvModel.
Require Import C03Gemm.KernelSpec C03Conditions.Conditions VektoRvv.RvvModel.
Require Import C03Msg35Support.Pairing C03Msg47Public.RowPair.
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

(*----- Function equivalent_gemm -----*)

Definition equivalent_gemm_safety_wit_1 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 <= c_rvv_pre)) (PreH2 : (0 <= c_neon_pre)) (PreH3 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH4 : (vsl_ok 32 vf2 )) (PreH5 : (vsl_ok 64 vf4 )) (PreH6 : (1 <= mr_pre)) (PreH7 : (mr_pre <= 4)) (PreH8 : (0 < nc_pre)) (PreH9 : (4 <= kc_pre)) (PreH10 : ((kc_pre % ( 4 ) ) = 0)) (PreH11 : (a_stride_pre >= kc_pre)) (PreH12 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH13 : (cm_stride_pre >= (4 * nc_pre ))) (PreH14 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH15 : (cn_stride_pre = 32)) (PreH16 : (cn_aligned nc_pre cn_stride_pre )) (PreH17 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH18 : (a_pre <> 0)) (PreH19 : (w_pre <> 0)) (PreH20 : (c_neon_pre <> 0)) (PreH21 : (params_pre <> 0)) (PreH22 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH23 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH24 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH25 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH26 : (c_rvv_pre <> 0)) (PreH27 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  ((( &( "equal" ) )) # Int  |->_)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_done mr_pre c_rvv_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_done mr_pre c_neon_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  ((( &( "address_copy" ) )) # Ptr  |-> c_rvv_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c_neon" ) )) # Ptr  |-> c_neon_pre)
  **  ((( &( "c_rvv" ) )) # Ptr  |-> c_rvv_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition equivalent_gemm_safety_wit_2 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 <= c_rvv_pre)) (PreH2 : (0 <= c_neon_pre)) (PreH3 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH4 : (vsl_ok 32 vf2 )) (PreH5 : (vsl_ok 64 vf4 )) (PreH6 : (1 <= mr_pre)) (PreH7 : (mr_pre <= 4)) (PreH8 : (0 < nc_pre)) (PreH9 : (4 <= kc_pre)) (PreH10 : ((kc_pre % ( 4 ) ) = 0)) (PreH11 : (a_stride_pre >= kc_pre)) (PreH12 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH13 : (cm_stride_pre >= (4 * nc_pre ))) (PreH14 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH15 : (cn_stride_pre = 32)) (PreH16 : (cn_aligned nc_pre cn_stride_pre )) (PreH17 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH18 : (a_pre <> 0)) (PreH19 : (w_pre <> 0)) (PreH20 : (c_neon_pre <> 0)) (PreH21 : (params_pre <> 0)) (PreH22 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH23 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH24 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH25 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH26 : (c_rvv_pre <> 0)) (PreH27 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  ((( &( "row" ) )) # UInt64  |->_)
  **  ((( &( "equal" ) )) # Int  |-> 1)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_done mr_pre c_rvv_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_done mr_pre c_neon_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  ((( &( "address_copy" ) )) # Ptr  |-> c_rvv_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c_neon" ) )) # Ptr  |-> c_neon_pre)
  **  ((( &( "c_rvv" ) )) # Ptr  |-> c_rvv_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition equivalent_gemm_entail_wit_1 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 <= c_rvv_pre)) (PreH2 : (0 <= c_neon_pre)) (PreH3 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH4 : (vsl_ok 32 vf2 )) (PreH5 : (vsl_ok 64 vf4 )) (PreH6 : (1 <= mr_pre)) (PreH7 : (mr_pre <= 4)) (PreH8 : (0 < nc_pre)) (PreH9 : (4 <= kc_pre)) (PreH10 : ((kc_pre % ( 4 ) ) = 0)) (PreH11 : (a_stride_pre >= kc_pre)) (PreH12 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH13 : (cm_stride_pre >= (4 * nc_pre ))) (PreH14 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH15 : (cn_stride_pre = 32)) (PreH16 : (cn_aligned nc_pre cn_stride_pre )) (PreH17 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH18 : (a_pre <> 0)) (PreH19 : (w_pre <> 0)) (PreH20 : (c_neon_pre <> 0)) (PreH21 : (params_pre <> 0)) (PreH22 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH23 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH24 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH25 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH26 : (c_rvv_pre <> 0)) (PreH27 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_done mr_pre c_rvv_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_done mr_pre c_neon_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
|--
  “ (c_rvv_pre = c_rvv_pre) ” 
  &&  “ (0 < c_neon_pre) ” 
  &&  “ (0 < c_rvv_pre) ” 
  &&  “ (1 = 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= mr_pre) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ (0 <= c_rvv_pre) ” 
  &&  “ (0 <= c_neon_pre) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ”
  &&  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_done mr_pre c_neon_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_done mr_pre c_rvv_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
.

Definition equivalent_gemm_entail_wit_2 := 
(
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (row: Z) (equal: Z) (address_copy: Z) (Y_2: (@list (@list fp32))) (X_2: (@list (@list fp32))) (PreH1 : (0 < c_neon_pre)) (PreH2 : (0 < c_rvv_pre)) (PreH3 : (0 <= row)) (PreH4 : (row < mr_pre)) (PreH5 : (0 < nc_pre)) (PreH6 : (cm_stride_pre >= (4 * nc_pre ))) (PreH7 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH8 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH9 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W X_2 lo hi )) (PreH10 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W Y_2 lo hi )) (PreH11 : (values_agree nc_pre (Znth (row) (X_2) ((@nil fp32))) (Znth (row) (Y_2) ((@nil fp32))) )) (PreH12 : (row < mr_pre)) (PreH13 : (address_copy = c_rvv_pre)) (PreH14 : (0 < c_neon_pre)) (PreH15 : (0 < c_rvv_pre)) (PreH16 : (equal = 1)) (PreH17 : (0 <= row)) (PreH18 : (row <= mr_pre)) (PreH19 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH20 : (vsl_ok 32 vf2 )) (PreH21 : (vsl_ok 64 vf4 )) (PreH22 : (1 <= mr_pre)) (PreH23 : (mr_pre <= 4)) (PreH24 : (0 < nc_pre)) (PreH25 : (4 <= kc_pre)) (PreH26 : ((kc_pre % ( 4 ) ) = 0)) (PreH27 : (a_stride_pre >= kc_pre)) (PreH28 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH29 : (cm_stride_pre >= (4 * nc_pre ))) (PreH30 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH31 : (cn_stride_pre = 32)) (PreH32 : (cn_aligned nc_pre cn_stride_pre )) (PreH33 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH34 : (a_pre <> 0)) (PreH35 : (w_pre <> 0)) (PreH36 : (c_neon_pre <> 0)) (PreH37 : (params_pre <> 0)) (PreH38 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH39 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH40 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH41 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH42 : (c_rvv_pre <> 0)) (PreH43 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH44 : (0 <= c_rvv_pre)) (PreH45 : (0 <= c_neon_pre)) (PreH46 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH47 : (vsl_ok 32 vf2 )) (PreH48 : (vsl_ok 64 vf4 )) (PreH49 : (1 <= mr_pre)) (PreH50 : (mr_pre <= 4)) (PreH51 : (0 < nc_pre)) (PreH52 : (4 <= kc_pre)) (PreH53 : ((kc_pre % ( 4 ) ) = 0)) (PreH54 : (a_stride_pre >= kc_pre)) (PreH55 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH56 : (cm_stride_pre >= (4 * nc_pre ))) (PreH57 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH58 : (cn_stride_pre = 32)) (PreH59 : (cn_aligned nc_pre cn_stride_pre )) (PreH60 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH61 : (a_pre <> 0)) (PreH62 : (w_pre <> 0)) (PreH63 : (c_neon_pre <> 0)) (PreH64 : (params_pre <> 0)) (PreH65 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH66 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH67 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH68 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH69 : (c_rvv_pre <> 0)) (PreH70 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  (FloatArray.full (c_neon_pre + (row * cm_stride_pre ) ) nc_pre (Znth (row) (X_2) ((@nil fp32))) )
  **  (FloatArray.full (c_rvv_pre + (row * cm_stride_pre ) ) nc_pre (Znth (row) (Y_2) ((@nil fp32))) )
  **  (input_except mr_pre c_neon_pre cm_stride_pre nc_pre X_2 row )
  **  (input_except mr_pre c_rvv_pre cm_stride_pre nc_pre Y_2 row )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  EX (Y: (@list (@list fp32)))  (X: (@list (@list fp32))) ,
  “ (address_copy = c_rvv_pre) ” 
  &&  “ ((unsigned_last_nbits ((c_neon_pre + (unsigned_last_nbits ((row * cm_stride_pre )) (64)) )) (64)) = (c_neon_pre + (row * cm_stride_pre ) )) ” 
  &&  “ ((unsigned_last_nbits ((c_rvv_pre + (unsigned_last_nbits ((row * cm_stride_pre )) (64)) )) (64)) = (c_rvv_pre + (row * cm_stride_pre ) )) ” 
  &&  “ (0 < c_neon_pre) ” 
  &&  “ (0 < c_rvv_pre) ” 
  &&  “ (equal = 1) ” 
  &&  “ (0 <= row) ” 
  &&  “ (row <= mr_pre) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ (0 <= row) ” 
  &&  “ (row < mr_pre) ” 
  &&  “ (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W X lo hi ) ” 
  &&  “ (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W Y lo hi ) ” 
  &&  “ (values_agree nc_pre (Znth (row) (X) ((@nil fp32))) (Znth (row) (Y) ((@nil fp32))) ) ”
  &&  (FloatArray.full (c_neon_pre + (row * cm_stride_pre ) ) nc_pre (Znth (row) (X) ((@nil fp32))) )
  **  (FloatArray.full (c_rvv_pre + (row * cm_stride_pre ) ) nc_pre (Znth (row) (Y) ((@nil fp32))) )
  **  (input_except mr_pre c_neon_pre cm_stride_pre nc_pre X row )
  **  (input_except mr_pre c_rvv_pre cm_stride_pre nc_pre Y row )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
) \/
(
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (row: Z) (equal: Z) (address_copy: Z) (Y_2: (@list (@list fp32))) (X_2: (@list (@list fp32))) (PreH1 : (0 < c_neon_pre)) (PreH2 : (0 < c_rvv_pre)) (PreH3 : (0 <= row)) (PreH4 : (row < mr_pre)) (PreH5 : (0 < nc_pre)) (PreH6 : (cm_stride_pre >= (4 * nc_pre ))) (PreH7 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH8 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH9 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W X_2 lo hi )) (PreH10 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W Y_2 lo hi )) (PreH11 : (values_agree nc_pre (Znth (row) (X_2) ((@nil fp32))) (Znth (row) (Y_2) ((@nil fp32))) )) (PreH12 : (row < mr_pre)) (PreH13 : (address_copy = c_rvv_pre)) (PreH14 : (0 < c_neon_pre)) (PreH15 : (0 < c_rvv_pre)) (PreH16 : (equal = 1)) (PreH17 : (0 <= row)) (PreH18 : (row <= mr_pre)) (PreH19 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH20 : (vsl_ok 32 vf2 )) (PreH21 : (vsl_ok 64 vf4 )) (PreH22 : (1 <= mr_pre)) (PreH23 : (mr_pre <= 4)) (PreH24 : (0 < nc_pre)) (PreH25 : (4 <= kc_pre)) (PreH26 : ((kc_pre % ( 4 ) ) = 0)) (PreH27 : (a_stride_pre >= kc_pre)) (PreH28 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH29 : (cm_stride_pre >= (4 * nc_pre ))) (PreH30 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH31 : (cn_stride_pre = 32)) (PreH32 : (cn_aligned nc_pre cn_stride_pre )) (PreH33 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH34 : (a_pre <> 0)) (PreH35 : (w_pre <> 0)) (PreH36 : (c_neon_pre <> 0)) (PreH37 : (params_pre <> 0)) (PreH38 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH39 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH40 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH41 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH42 : (c_rvv_pre <> 0)) (PreH43 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH44 : (0 <= c_rvv_pre)) (PreH45 : (0 <= c_neon_pre)) (PreH46 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH47 : (vsl_ok 32 vf2 )) (PreH48 : (vsl_ok 64 vf4 )) (PreH49 : (1 <= mr_pre)) (PreH50 : (mr_pre <= 4)) (PreH51 : (0 < nc_pre)) (PreH52 : (4 <= kc_pre)) (PreH53 : ((kc_pre % ( 4 ) ) = 0)) (PreH54 : (a_stride_pre >= kc_pre)) (PreH55 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH56 : (cm_stride_pre >= (4 * nc_pre ))) (PreH57 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH58 : (cn_stride_pre = 32)) (PreH59 : (cn_aligned nc_pre cn_stride_pre )) (PreH60 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH61 : (a_pre <> 0)) (PreH62 : (w_pre <> 0)) (PreH63 : (c_neon_pre <> 0)) (PreH64 : (params_pre <> 0)) (PreH65 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH66 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH67 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH68 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH69 : (c_rvv_pre <> 0)) (PreH70 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  TT && emp 
|--
  “ ((unsigned_last_nbits ((c_rvv_pre + (unsigned_last_nbits ((row * cm_stride_pre )) (64)) )) (64)) = (c_rvv_pre + (row * cm_stride_pre ) )) ” 
  &&  “ ((unsigned_last_nbits ((c_neon_pre + (unsigned_last_nbits ((row * cm_stride_pre )) (64)) )) (64)) = (c_neon_pre + (row * cm_stride_pre ) )) ”
  &&  emp
).

Definition equivalent_gemm_entail_wit_2_split_goal_1 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (row: Z) (equal: Z) (address_copy: Z) (Y_2: (@list (@list fp32))) (X_2: (@list (@list fp32))) (PreH1 : (0 < c_neon_pre)) (PreH2 : (0 < c_rvv_pre)) (PreH3 : (0 <= row)) (PreH4 : (row < mr_pre)) (PreH5 : (0 < nc_pre)) (PreH6 : (cm_stride_pre >= (4 * nc_pre ))) (PreH7 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH8 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH9 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W X_2 lo hi )) (PreH10 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W Y_2 lo hi )) (PreH11 : (values_agree nc_pre (Znth (row) (X_2) ((@nil fp32))) (Znth (row) (Y_2) ((@nil fp32))) )) (PreH12 : (row < mr_pre)) (PreH13 : (address_copy = c_rvv_pre)) (PreH14 : (0 < c_neon_pre)) (PreH15 : (0 < c_rvv_pre)) (PreH16 : (equal = 1)) (PreH17 : (0 <= row)) (PreH18 : (row <= mr_pre)) (PreH19 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH20 : (vsl_ok 32 vf2 )) (PreH21 : (vsl_ok 64 vf4 )) (PreH22 : (1 <= mr_pre)) (PreH23 : (mr_pre <= 4)) (PreH24 : (0 < nc_pre)) (PreH25 : (4 <= kc_pre)) (PreH26 : ((kc_pre % ( 4 ) ) = 0)) (PreH27 : (a_stride_pre >= kc_pre)) (PreH28 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH29 : (cm_stride_pre >= (4 * nc_pre ))) (PreH30 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH31 : (cn_stride_pre = 32)) (PreH32 : (cn_aligned nc_pre cn_stride_pre )) (PreH33 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH34 : (a_pre <> 0)) (PreH35 : (w_pre <> 0)) (PreH36 : (c_neon_pre <> 0)) (PreH37 : (params_pre <> 0)) (PreH38 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH39 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH40 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH41 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH42 : (c_rvv_pre <> 0)) (PreH43 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH44 : (0 <= c_rvv_pre)) (PreH45 : (0 <= c_neon_pre)) (PreH46 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH47 : (vsl_ok 32 vf2 )) (PreH48 : (vsl_ok 64 vf4 )) (PreH49 : (1 <= mr_pre)) (PreH50 : (mr_pre <= 4)) (PreH51 : (0 < nc_pre)) (PreH52 : (4 <= kc_pre)) (PreH53 : ((kc_pre % ( 4 ) ) = 0)) (PreH54 : (a_stride_pre >= kc_pre)) (PreH55 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH56 : (cm_stride_pre >= (4 * nc_pre ))) (PreH57 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH58 : (cn_stride_pre = 32)) (PreH59 : (cn_aligned nc_pre cn_stride_pre )) (PreH60 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH61 : (a_pre <> 0)) (PreH62 : (w_pre <> 0)) (PreH63 : (c_neon_pre <> 0)) (PreH64 : (params_pre <> 0)) (PreH65 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH66 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH67 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH68 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH69 : (c_rvv_pre <> 0)) (PreH70 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  ((unsigned_last_nbits ((c_rvv_pre + (unsigned_last_nbits ((row * cm_stride_pre )) (64)) )) (64)) = (c_rvv_pre + (row * cm_stride_pre ) ))
.

Definition equivalent_gemm_entail_wit_2_split_goal_2 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (row: Z) (equal: Z) (address_copy: Z) (Y_2: (@list (@list fp32))) (X_2: (@list (@list fp32))) (PreH1 : (0 < c_neon_pre)) (PreH2 : (0 < c_rvv_pre)) (PreH3 : (0 <= row)) (PreH4 : (row < mr_pre)) (PreH5 : (0 < nc_pre)) (PreH6 : (cm_stride_pre >= (4 * nc_pre ))) (PreH7 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH8 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH9 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W X_2 lo hi )) (PreH10 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W Y_2 lo hi )) (PreH11 : (values_agree nc_pre (Znth (row) (X_2) ((@nil fp32))) (Znth (row) (Y_2) ((@nil fp32))) )) (PreH12 : (row < mr_pre)) (PreH13 : (address_copy = c_rvv_pre)) (PreH14 : (0 < c_neon_pre)) (PreH15 : (0 < c_rvv_pre)) (PreH16 : (equal = 1)) (PreH17 : (0 <= row)) (PreH18 : (row <= mr_pre)) (PreH19 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH20 : (vsl_ok 32 vf2 )) (PreH21 : (vsl_ok 64 vf4 )) (PreH22 : (1 <= mr_pre)) (PreH23 : (mr_pre <= 4)) (PreH24 : (0 < nc_pre)) (PreH25 : (4 <= kc_pre)) (PreH26 : ((kc_pre % ( 4 ) ) = 0)) (PreH27 : (a_stride_pre >= kc_pre)) (PreH28 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH29 : (cm_stride_pre >= (4 * nc_pre ))) (PreH30 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH31 : (cn_stride_pre = 32)) (PreH32 : (cn_aligned nc_pre cn_stride_pre )) (PreH33 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH34 : (a_pre <> 0)) (PreH35 : (w_pre <> 0)) (PreH36 : (c_neon_pre <> 0)) (PreH37 : (params_pre <> 0)) (PreH38 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH39 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH40 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH41 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH42 : (c_rvv_pre <> 0)) (PreH43 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH44 : (0 <= c_rvv_pre)) (PreH45 : (0 <= c_neon_pre)) (PreH46 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH47 : (vsl_ok 32 vf2 )) (PreH48 : (vsl_ok 64 vf4 )) (PreH49 : (1 <= mr_pre)) (PreH50 : (mr_pre <= 4)) (PreH51 : (0 < nc_pre)) (PreH52 : (4 <= kc_pre)) (PreH53 : ((kc_pre % ( 4 ) ) = 0)) (PreH54 : (a_stride_pre >= kc_pre)) (PreH55 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH56 : (cm_stride_pre >= (4 * nc_pre ))) (PreH57 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH58 : (cn_stride_pre = 32)) (PreH59 : (cn_aligned nc_pre cn_stride_pre )) (PreH60 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH61 : (a_pre <> 0)) (PreH62 : (w_pre <> 0)) (PreH63 : (c_neon_pre <> 0)) (PreH64 : (params_pre <> 0)) (PreH65 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH66 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH67 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH68 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH69 : (c_rvv_pre <> 0)) (PreH70 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  ((unsigned_last_nbits ((c_neon_pre + (unsigned_last_nbits ((row * cm_stride_pre )) (64)) )) (64)) = (c_neon_pre + (row * cm_stride_pre ) ))
.

Definition equivalent_gemm_entail_wit_3_1 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (X: (@list (@list fp32))) (Y: (@list (@list fp32))) (address_copy: Z) (left_row: Z) (row: Z) (right_row: Z) (equal: Z) (retval: Z) (PreH1 : (equal = 0)) (PreH2 : (retval = 1)) (PreH3 : (comparator_success retval )) (PreH4 : (address_copy = c_rvv_pre)) (PreH5 : (left_row = (c_neon_pre + (row * cm_stride_pre ) ))) (PreH6 : (right_row = (c_rvv_pre + (row * cm_stride_pre ) ))) (PreH7 : (0 < c_neon_pre)) (PreH8 : (0 < c_rvv_pre)) (PreH9 : (equal = 1)) (PreH10 : (0 <= row)) (PreH11 : (row <= mr_pre)) (PreH12 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH13 : (vsl_ok 32 vf2 )) (PreH14 : (vsl_ok 64 vf4 )) (PreH15 : (1 <= mr_pre)) (PreH16 : (mr_pre <= 4)) (PreH17 : (0 < nc_pre)) (PreH18 : (4 <= kc_pre)) (PreH19 : ((kc_pre % ( 4 ) ) = 0)) (PreH20 : (a_stride_pre >= kc_pre)) (PreH21 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH22 : (cm_stride_pre >= (4 * nc_pre ))) (PreH23 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH24 : (cn_stride_pre = 32)) (PreH25 : (cn_aligned nc_pre cn_stride_pre )) (PreH26 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH27 : (a_pre <> 0)) (PreH28 : (w_pre <> 0)) (PreH29 : (c_neon_pre <> 0)) (PreH30 : (params_pre <> 0)) (PreH31 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH32 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH33 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH34 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH35 : (c_rvv_pre <> 0)) (PreH36 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH37 : (0 <= row)) (PreH38 : (row < mr_pre)) (PreH39 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W X lo hi )) (PreH40 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W Y lo hi )) (PreH41 : (values_agree nc_pre (Znth (row) (X) ((@nil fp32))) (Znth (row) (Y) ((@nil fp32))) )) ,
  (FloatArray.full left_row nc_pre (Znth (row) (X) ((@nil fp32))) )
  **  (FloatArray.full right_row nc_pre (Znth (row) (Y) ((@nil fp32))) )
  **  (input_except mr_pre c_neon_pre cm_stride_pre nc_pre X row )
  **  (input_except mr_pre c_rvv_pre cm_stride_pre nc_pre Y row )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (row < mr_pre) ” 
  &&  “ (retval = 1) ” 
  &&  “ (left_row = (c_neon_pre + (row * cm_stride_pre ) )) ” 
  &&  “ (right_row = (c_rvv_pre + (row * cm_stride_pre ) )) ” 
  &&  “ (address_copy = c_rvv_pre) ” 
  &&  “ (0 < c_neon_pre) ” 
  &&  “ (0 < c_rvv_pre) ” 
  &&  “ (0 = 1) ” 
  &&  “ (0 <= row) ” 
  &&  “ (row <= mr_pre) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ”
  &&  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_done mr_pre c_neon_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_done mr_pre c_rvv_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
.

Definition equivalent_gemm_entail_wit_3_2 := 
(
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (X: (@list (@list fp32))) (Y: (@list (@list fp32))) (address_copy: Z) (left_row: Z) (row: Z) (right_row: Z) (equal: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (equal <> 0)) (PreH3 : (retval = 1)) (PreH4 : (comparator_success retval )) (PreH5 : (address_copy = c_rvv_pre)) (PreH6 : (left_row = (c_neon_pre + (row * cm_stride_pre ) ))) (PreH7 : (right_row = (c_rvv_pre + (row * cm_stride_pre ) ))) (PreH8 : (0 < c_neon_pre)) (PreH9 : (0 < c_rvv_pre)) (PreH10 : (equal = 1)) (PreH11 : (0 <= row)) (PreH12 : (row <= mr_pre)) (PreH13 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH14 : (vsl_ok 32 vf2 )) (PreH15 : (vsl_ok 64 vf4 )) (PreH16 : (1 <= mr_pre)) (PreH17 : (mr_pre <= 4)) (PreH18 : (0 < nc_pre)) (PreH19 : (4 <= kc_pre)) (PreH20 : ((kc_pre % ( 4 ) ) = 0)) (PreH21 : (a_stride_pre >= kc_pre)) (PreH22 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH23 : (cm_stride_pre >= (4 * nc_pre ))) (PreH24 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH25 : (cn_stride_pre = 32)) (PreH26 : (cn_aligned nc_pre cn_stride_pre )) (PreH27 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH28 : (a_pre <> 0)) (PreH29 : (w_pre <> 0)) (PreH30 : (c_neon_pre <> 0)) (PreH31 : (params_pre <> 0)) (PreH32 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH33 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH34 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH35 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH36 : (c_rvv_pre <> 0)) (PreH37 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH38 : (0 <= row)) (PreH39 : (row < mr_pre)) (PreH40 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W X lo hi )) (PreH41 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W Y lo hi )) (PreH42 : (values_agree nc_pre (Znth (row) (X) ((@nil fp32))) (Znth (row) (Y) ((@nil fp32))) )) ,
  (FloatArray.full left_row nc_pre (Znth (row) (X) ((@nil fp32))) )
  **  (FloatArray.full right_row nc_pre (Znth (row) (Y) ((@nil fp32))) )
  **  (input_except mr_pre c_neon_pre cm_stride_pre nc_pre X row )
  **  (input_except mr_pre c_rvv_pre cm_stride_pre nc_pre Y row )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (row < mr_pre) ” 
  &&  “ (retval = 1) ” 
  &&  “ (left_row = (c_neon_pre + (row * cm_stride_pre ) )) ” 
  &&  “ (right_row = (c_rvv_pre + (row * cm_stride_pre ) )) ” 
  &&  “ (address_copy = c_rvv_pre) ” 
  &&  “ (0 < c_neon_pre) ” 
  &&  “ (0 < c_rvv_pre) ” 
  &&  “ (1 = 1) ” 
  &&  “ (0 <= row) ” 
  &&  “ (row <= mr_pre) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ”
  &&  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_done mr_pre c_neon_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_done mr_pre c_rvv_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
) \/
(
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (X: (@list (@list fp32))) (Y: (@list (@list fp32))) (address_copy: Z) (left_row: Z) (row: Z) (right_row: Z) (equal: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (equal <> 0)) (PreH3 : (retval = 1)) (PreH4 : (comparator_success retval )) (PreH5 : (address_copy = c_rvv_pre)) (PreH6 : (left_row = (c_neon_pre + (row * cm_stride_pre ) ))) (PreH7 : (right_row = (c_rvv_pre + (row * cm_stride_pre ) ))) (PreH8 : (0 < c_neon_pre)) (PreH9 : (0 < c_rvv_pre)) (PreH10 : (equal = 1)) (PreH11 : (0 <= row)) (PreH12 : (row <= mr_pre)) (PreH13 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH14 : (vsl_ok 32 vf2 )) (PreH15 : (vsl_ok 64 vf4 )) (PreH16 : (1 <= mr_pre)) (PreH17 : (mr_pre <= 4)) (PreH18 : (0 < nc_pre)) (PreH19 : (4 <= kc_pre)) (PreH20 : ((kc_pre % ( 4 ) ) = 0)) (PreH21 : (a_stride_pre >= kc_pre)) (PreH22 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH23 : (cm_stride_pre >= (4 * nc_pre ))) (PreH24 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH25 : (cn_stride_pre = 32)) (PreH26 : (cn_aligned nc_pre cn_stride_pre )) (PreH27 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH28 : (a_pre <> 0)) (PreH29 : (w_pre <> 0)) (PreH30 : (c_neon_pre <> 0)) (PreH31 : (params_pre <> 0)) (PreH32 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH33 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH34 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH35 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH36 : (c_rvv_pre <> 0)) (PreH37 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH38 : (0 <= row)) (PreH39 : (row < mr_pre)) (PreH40 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W X lo hi )) (PreH41 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W Y lo hi )) (PreH42 : (values_agree nc_pre (Znth (row) (X) ((@nil fp32))) (Znth (row) (Y) ((@nil fp32))) )) ,
  (FloatArray.full left_row nc_pre (Znth (row) (X) ((@nil fp32))) )
  **  (FloatArray.full right_row nc_pre (Znth (row) (Y) ((@nil fp32))) )
  **  (input_except mr_pre c_neon_pre cm_stride_pre nc_pre X row )
  **  (input_except mr_pre c_rvv_pre cm_stride_pre nc_pre Y row )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
|--
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_done mr_pre c_neon_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  (output_done mr_pre c_rvv_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
).

Definition equivalent_gemm_entail_wit_3_2_split_goal_spatial := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (X: (@list (@list fp32))) (Y: (@list (@list fp32))) (address_copy: Z) (left_row: Z) (row: Z) (right_row: Z) (equal: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (equal <> 0)) (PreH3 : (retval = 1)) (PreH4 : (comparator_success retval )) (PreH5 : (address_copy = c_rvv_pre)) (PreH6 : (left_row = (c_neon_pre + (row * cm_stride_pre ) ))) (PreH7 : (right_row = (c_rvv_pre + (row * cm_stride_pre ) ))) (PreH8 : (0 < c_neon_pre)) (PreH9 : (0 < c_rvv_pre)) (PreH10 : (equal = 1)) (PreH11 : (0 <= row)) (PreH12 : (row <= mr_pre)) (PreH13 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH14 : (vsl_ok 32 vf2 )) (PreH15 : (vsl_ok 64 vf4 )) (PreH16 : (1 <= mr_pre)) (PreH17 : (mr_pre <= 4)) (PreH18 : (0 < nc_pre)) (PreH19 : (4 <= kc_pre)) (PreH20 : ((kc_pre % ( 4 ) ) = 0)) (PreH21 : (a_stride_pre >= kc_pre)) (PreH22 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH23 : (cm_stride_pre >= (4 * nc_pre ))) (PreH24 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH25 : (cn_stride_pre = 32)) (PreH26 : (cn_aligned nc_pre cn_stride_pre )) (PreH27 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH28 : (a_pre <> 0)) (PreH29 : (w_pre <> 0)) (PreH30 : (c_neon_pre <> 0)) (PreH31 : (params_pre <> 0)) (PreH32 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH33 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH34 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH35 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH36 : (c_rvv_pre <> 0)) (PreH37 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH38 : (0 <= row)) (PreH39 : (row < mr_pre)) (PreH40 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W X lo hi )) (PreH41 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W Y lo hi )) (PreH42 : (values_agree nc_pre (Znth (row) (X) ((@nil fp32))) (Znth (row) (Y) ((@nil fp32))) )) ,
  (FloatArray.full left_row nc_pre (Znth (row) (X) ((@nil fp32))) )
  **  (FloatArray.full right_row nc_pre (Znth (row) (Y) ((@nil fp32))) )
  **  (input_except mr_pre c_neon_pre cm_stride_pre nc_pre X row )
  **  (input_except mr_pre c_rvv_pre cm_stride_pre nc_pre Y row )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
|--
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_done mr_pre c_neon_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  (output_done mr_pre c_rvv_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
.

Definition equivalent_gemm_entail_wit_3_3 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (X: (@list (@list fp32))) (Y: (@list (@list fp32))) (address_copy: Z) (left_row: Z) (row: Z) (right_row: Z) (equal: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (equal <> 0)) (PreH3 : (retval = 1)) (PreH4 : (comparator_success retval )) (PreH5 : (address_copy = c_rvv_pre)) (PreH6 : (left_row = (c_neon_pre + (row * cm_stride_pre ) ))) (PreH7 : (right_row = (c_rvv_pre + (row * cm_stride_pre ) ))) (PreH8 : (0 < c_neon_pre)) (PreH9 : (0 < c_rvv_pre)) (PreH10 : (equal = 1)) (PreH11 : (0 <= row)) (PreH12 : (row <= mr_pre)) (PreH13 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH14 : (vsl_ok 32 vf2 )) (PreH15 : (vsl_ok 64 vf4 )) (PreH16 : (1 <= mr_pre)) (PreH17 : (mr_pre <= 4)) (PreH18 : (0 < nc_pre)) (PreH19 : (4 <= kc_pre)) (PreH20 : ((kc_pre % ( 4 ) ) = 0)) (PreH21 : (a_stride_pre >= kc_pre)) (PreH22 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH23 : (cm_stride_pre >= (4 * nc_pre ))) (PreH24 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH25 : (cn_stride_pre = 32)) (PreH26 : (cn_aligned nc_pre cn_stride_pre )) (PreH27 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH28 : (a_pre <> 0)) (PreH29 : (w_pre <> 0)) (PreH30 : (c_neon_pre <> 0)) (PreH31 : (params_pre <> 0)) (PreH32 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH33 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH34 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH35 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH36 : (c_rvv_pre <> 0)) (PreH37 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH38 : (0 <= row)) (PreH39 : (row < mr_pre)) (PreH40 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W X lo hi )) (PreH41 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W Y lo hi )) (PreH42 : (values_agree nc_pre (Znth (row) (X) ((@nil fp32))) (Znth (row) (Y) ((@nil fp32))) )) ,
  (FloatArray.full left_row nc_pre (Znth (row) (X) ((@nil fp32))) )
  **  (FloatArray.full right_row nc_pre (Znth (row) (Y) ((@nil fp32))) )
  **  (input_except mr_pre c_neon_pre cm_stride_pre nc_pre X row )
  **  (input_except mr_pre c_rvv_pre cm_stride_pre nc_pre Y row )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (row < mr_pre) ” 
  &&  “ (retval = 1) ” 
  &&  “ (left_row = (c_neon_pre + (row * cm_stride_pre ) )) ” 
  &&  “ (right_row = (c_rvv_pre + (row * cm_stride_pre ) )) ” 
  &&  “ (address_copy = c_rvv_pre) ” 
  &&  “ (0 < c_neon_pre) ” 
  &&  “ (0 < c_rvv_pre) ” 
  &&  “ (0 = 1) ” 
  &&  “ (0 <= row) ” 
  &&  “ (row <= mr_pre) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ”
  &&  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_done mr_pre c_neon_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_done mr_pre c_rvv_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
.

Definition equivalent_gemm_entail_wit_4 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (row: Z) (result: Z) (left_row: Z) (right_row: Z) (address_copy: Z) (equal: Z) (PreH1 : (row < mr_pre)) (PreH2 : (result = 1)) (PreH3 : (left_row = (c_neon_pre + (row * cm_stride_pre ) ))) (PreH4 : (right_row = (c_rvv_pre + (row * cm_stride_pre ) ))) (PreH5 : (address_copy = c_rvv_pre)) (PreH6 : (0 < c_neon_pre)) (PreH7 : (0 < c_rvv_pre)) (PreH8 : (equal = 1)) (PreH9 : (0 <= row)) (PreH10 : (row <= mr_pre)) (PreH11 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH12 : (vsl_ok 32 vf2 )) (PreH13 : (vsl_ok 64 vf4 )) (PreH14 : (1 <= mr_pre)) (PreH15 : (mr_pre <= 4)) (PreH16 : (0 < nc_pre)) (PreH17 : (4 <= kc_pre)) (PreH18 : ((kc_pre % ( 4 ) ) = 0)) (PreH19 : (a_stride_pre >= kc_pre)) (PreH20 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH21 : (cm_stride_pre >= (4 * nc_pre ))) (PreH22 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH23 : (cn_stride_pre = 32)) (PreH24 : (cn_aligned nc_pre cn_stride_pre )) (PreH25 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH26 : (a_pre <> 0)) (PreH27 : (w_pre <> 0)) (PreH28 : (c_neon_pre <> 0)) (PreH29 : (params_pre <> 0)) (PreH30 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH31 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH32 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH33 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH34 : (c_rvv_pre <> 0)) (PreH35 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_done mr_pre c_neon_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_done mr_pre c_rvv_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
|--
  “ (address_copy = c_rvv_pre) ” 
  &&  “ (0 < c_neon_pre) ” 
  &&  “ (0 < c_rvv_pre) ” 
  &&  “ (equal = 1) ” 
  &&  “ (0 <= (row + 1 )) ” 
  &&  “ ((row + 1 ) <= mr_pre) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ (0 <= c_rvv_pre) ” 
  &&  “ (0 <= c_neon_pre) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ”
  &&  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_done mr_pre c_neon_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_done mr_pre c_rvv_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
.

Definition equivalent_gemm_return_wit_1 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (row: Z) (equal: Z) (address_copy: Z) (PreH1 : (row >= mr_pre)) (PreH2 : (address_copy = c_rvv_pre)) (PreH3 : (0 < c_neon_pre)) (PreH4 : (0 < c_rvv_pre)) (PreH5 : (equal = 1)) (PreH6 : (0 <= row)) (PreH7 : (row <= mr_pre)) (PreH8 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH9 : (vsl_ok 32 vf2 )) (PreH10 : (vsl_ok 64 vf4 )) (PreH11 : (1 <= mr_pre)) (PreH12 : (mr_pre <= 4)) (PreH13 : (0 < nc_pre)) (PreH14 : (4 <= kc_pre)) (PreH15 : ((kc_pre % ( 4 ) ) = 0)) (PreH16 : (a_stride_pre >= kc_pre)) (PreH17 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH18 : (cm_stride_pre >= (4 * nc_pre ))) (PreH19 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH20 : (cn_stride_pre = 32)) (PreH21 : (cn_aligned nc_pre cn_stride_pre )) (PreH22 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH23 : (a_pre <> 0)) (PreH24 : (w_pre <> 0)) (PreH25 : (c_neon_pre <> 0)) (PreH26 : (params_pre <> 0)) (PreH27 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH28 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH29 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH30 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH31 : (c_rvv_pre <> 0)) (PreH32 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH33 : (0 <= c_rvv_pre)) (PreH34 : (0 <= c_neon_pre)) (PreH35 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH36 : (vsl_ok 32 vf2 )) (PreH37 : (vsl_ok 64 vf4 )) (PreH38 : (1 <= mr_pre)) (PreH39 : (mr_pre <= 4)) (PreH40 : (0 < nc_pre)) (PreH41 : (4 <= kc_pre)) (PreH42 : ((kc_pre % ( 4 ) ) = 0)) (PreH43 : (a_stride_pre >= kc_pre)) (PreH44 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH45 : (cm_stride_pre >= (4 * nc_pre ))) (PreH46 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH47 : (cn_stride_pre = 32)) (PreH48 : (cn_aligned nc_pre cn_stride_pre )) (PreH49 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH50 : (a_pre <> 0)) (PreH51 : (w_pre <> 0)) (PreH52 : (c_neon_pre <> 0)) (PreH53 : (params_pre <> 0)) (PreH54 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH55 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH56 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH57 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH58 : (c_rvv_pre <> 0)) (PreH59 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_done mr_pre c_neon_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_done mr_pre c_rvv_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
|--
  “ (equal = 1) ”
  &&  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_done mr_pre c_neon_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_done mr_pre c_rvv_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
.

Definition equivalent_gemm_partial_solve_wit_1 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH2 : (vsl_ok 32 vf2 )) (PreH3 : (vsl_ok 64 vf4 )) (PreH4 : (1 <= mr_pre)) (PreH5 : (mr_pre <= 4)) (PreH6 : (0 < nc_pre)) (PreH7 : (4 <= kc_pre)) (PreH8 : ((kc_pre % ( 4 ) ) = 0)) (PreH9 : (a_stride_pre >= kc_pre)) (PreH10 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH11 : (cm_stride_pre >= (4 * nc_pre ))) (PreH12 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH13 : (cn_stride_pre = 32)) (PreH14 : (cn_aligned nc_pre cn_stride_pre )) (PreH15 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH16 : (a_pre <> 0)) (PreH17 : (w_pre <> 0)) (PreH18 : (c_neon_pre <> 0)) (PreH19 : (params_pre <> 0)) (PreH20 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH21 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH22 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH23 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH24 : (c_rvv_pre <> 0)) (PreH25 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_neon_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_rows mr_pre c_rvv_pre cm_stride_pre nc_pre )
|--
  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ”
  &&  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_neon_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_rows mr_pre c_rvv_pre cm_stride_pre nc_pre )
.

Definition equivalent_gemm_partial_solve_wit_2 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 <= c_neon_pre)) (PreH2 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH3 : (vsl_ok 32 vf2 )) (PreH4 : (vsl_ok 64 vf4 )) (PreH5 : (1 <= mr_pre)) (PreH6 : (mr_pre <= 4)) (PreH7 : (0 < nc_pre)) (PreH8 : (4 <= kc_pre)) (PreH9 : ((kc_pre % ( 4 ) ) = 0)) (PreH10 : (a_stride_pre >= kc_pre)) (PreH11 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH12 : (cm_stride_pre >= (4 * nc_pre ))) (PreH13 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH14 : (cn_stride_pre = 32)) (PreH15 : (cn_aligned nc_pre cn_stride_pre )) (PreH16 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH17 : (a_pre <> 0)) (PreH18 : (w_pre <> 0)) (PreH19 : (c_neon_pre <> 0)) (PreH20 : (params_pre <> 0)) (PreH21 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH22 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH23 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH24 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH25 : (c_rvv_pre <> 0)) (PreH26 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_neon_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_rows mr_pre c_rvv_pre cm_stride_pre nc_pre )
|--
  “ (0 <= c_neon_pre) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ”
  &&  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_neon_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_rows mr_pre c_rvv_pre cm_stride_pre nc_pre )
.

Definition equivalent_gemm_partial_solve_wit_3_pure := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 <= c_rvv_pre)) (PreH2 : (0 <= c_neon_pre)) (PreH3 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH4 : (vsl_ok 32 vf2 )) (PreH5 : (vsl_ok 64 vf4 )) (PreH6 : (1 <= mr_pre)) (PreH7 : (mr_pre <= 4)) (PreH8 : (0 < nc_pre)) (PreH9 : (4 <= kc_pre)) (PreH10 : ((kc_pre % ( 4 ) ) = 0)) (PreH11 : (a_stride_pre >= kc_pre)) (PreH12 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH13 : (cm_stride_pre >= (4 * nc_pre ))) (PreH14 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH15 : (cn_stride_pre = 32)) (PreH16 : (cn_aligned nc_pre cn_stride_pre )) (PreH17 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH18 : (a_pre <> 0)) (PreH19 : (w_pre <> 0)) (PreH20 : (c_neon_pre <> 0)) (PreH21 : (params_pre <> 0)) (PreH22 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH23 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH24 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH25 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH26 : (c_rvv_pre <> 0)) (PreH27 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  ((( &( "address_copy" ) )) # Ptr  |-> c_rvv_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c_neon" ) )) # Ptr  |-> c_neon_pre)
  **  ((( &( "c_rvv" ) )) # Ptr  |-> c_rvv_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_neon_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_rows mr_pre c_rvv_pre cm_stride_pre nc_pre )
|--
  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ”
.

Definition equivalent_gemm_partial_solve_wit_3_aux := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 <= c_rvv_pre)) (PreH2 : (0 <= c_neon_pre)) (PreH3 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH4 : (vsl_ok 32 vf2 )) (PreH5 : (vsl_ok 64 vf4 )) (PreH6 : (1 <= mr_pre)) (PreH7 : (mr_pre <= 4)) (PreH8 : (0 < nc_pre)) (PreH9 : (4 <= kc_pre)) (PreH10 : ((kc_pre % ( 4 ) ) = 0)) (PreH11 : (a_stride_pre >= kc_pre)) (PreH12 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH13 : (cm_stride_pre >= (4 * nc_pre ))) (PreH14 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH15 : (cn_stride_pre = 32)) (PreH16 : (cn_aligned nc_pre cn_stride_pre )) (PreH17 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH18 : (a_pre <> 0)) (PreH19 : (w_pre <> 0)) (PreH20 : (c_neon_pre <> 0)) (PreH21 : (params_pre <> 0)) (PreH22 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH23 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH24 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH25 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH26 : (c_rvv_pre <> 0)) (PreH27 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_neon_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_rows mr_pre c_rvv_pre cm_stride_pre nc_pre )
|--
  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (0 <= c_rvv_pre) ” 
  &&  “ (0 <= c_neon_pre) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ”
  &&  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_neon_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_rows mr_pre c_rvv_pre cm_stride_pre nc_pre )
.

Definition equivalent_gemm_partial_solve_wit_3 := equivalent_gemm_partial_solve_wit_3_pure -> equivalent_gemm_partial_solve_wit_3_aux.

Definition equivalent_gemm_partial_solve_wit_4_pure := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 <= c_rvv_pre)) (PreH2 : (0 <= c_neon_pre)) (PreH3 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH4 : (vsl_ok 32 vf2 )) (PreH5 : (vsl_ok 64 vf4 )) (PreH6 : (1 <= mr_pre)) (PreH7 : (mr_pre <= 4)) (PreH8 : (0 < nc_pre)) (PreH9 : (4 <= kc_pre)) (PreH10 : ((kc_pre % ( 4 ) ) = 0)) (PreH11 : (a_stride_pre >= kc_pre)) (PreH12 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH13 : (cm_stride_pre >= (4 * nc_pre ))) (PreH14 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH15 : (cn_stride_pre = 32)) (PreH16 : (cn_aligned nc_pre cn_stride_pre )) (PreH17 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH18 : (a_pre <> 0)) (PreH19 : (w_pre <> 0)) (PreH20 : (c_neon_pre <> 0)) (PreH21 : (params_pre <> 0)) (PreH22 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH23 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH24 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH25 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH26 : (c_rvv_pre <> 0)) (PreH27 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_done mr_pre c_neon_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  ((( &( "address_copy" ) )) # Ptr  |-> c_rvv_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c_neon" ) )) # Ptr  |-> c_neon_pre)
  **  ((( &( "c_rvv" ) )) # Ptr  |-> c_rvv_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (output_rows mr_pre c_rvv_pre cm_stride_pre nc_pre )
|--
  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ”
.

Definition equivalent_gemm_partial_solve_wit_4_aux := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 <= c_rvv_pre)) (PreH2 : (0 <= c_neon_pre)) (PreH3 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH4 : (vsl_ok 32 vf2 )) (PreH5 : (vsl_ok 64 vf4 )) (PreH6 : (1 <= mr_pre)) (PreH7 : (mr_pre <= 4)) (PreH8 : (0 < nc_pre)) (PreH9 : (4 <= kc_pre)) (PreH10 : ((kc_pre % ( 4 ) ) = 0)) (PreH11 : (a_stride_pre >= kc_pre)) (PreH12 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH13 : (cm_stride_pre >= (4 * nc_pre ))) (PreH14 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH15 : (cn_stride_pre = 32)) (PreH16 : (cn_aligned nc_pre cn_stride_pre )) (PreH17 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH18 : (a_pre <> 0)) (PreH19 : (w_pre <> 0)) (PreH20 : (c_neon_pre <> 0)) (PreH21 : (params_pre <> 0)) (PreH22 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH23 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH24 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH25 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH26 : (c_rvv_pre <> 0)) (PreH27 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_done mr_pre c_neon_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_rows mr_pre c_rvv_pre cm_stride_pre nc_pre )
|--
  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (0 <= c_rvv_pre) ” 
  &&  “ (0 <= c_neon_pre) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ”
  &&  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_rvv_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_done mr_pre c_neon_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
.

Definition equivalent_gemm_partial_solve_wit_4 := equivalent_gemm_partial_solve_wit_4_pure -> equivalent_gemm_partial_solve_wit_4_aux.

Definition equivalent_gemm_partial_solve_wit_5_pure := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (row: Z) (equal: Z) (address_copy: Z) (PreH1 : (row < mr_pre)) (PreH2 : (address_copy = c_rvv_pre)) (PreH3 : (0 < c_neon_pre)) (PreH4 : (0 < c_rvv_pre)) (PreH5 : (equal = 1)) (PreH6 : (0 <= row)) (PreH7 : (row <= mr_pre)) (PreH8 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH9 : (vsl_ok 32 vf2 )) (PreH10 : (vsl_ok 64 vf4 )) (PreH11 : (1 <= mr_pre)) (PreH12 : (mr_pre <= 4)) (PreH13 : (0 < nc_pre)) (PreH14 : (4 <= kc_pre)) (PreH15 : ((kc_pre % ( 4 ) ) = 0)) (PreH16 : (a_stride_pre >= kc_pre)) (PreH17 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH18 : (cm_stride_pre >= (4 * nc_pre ))) (PreH19 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH20 : (cn_stride_pre = 32)) (PreH21 : (cn_aligned nc_pre cn_stride_pre )) (PreH22 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH23 : (a_pre <> 0)) (PreH24 : (w_pre <> 0)) (PreH25 : (c_neon_pre <> 0)) (PreH26 : (params_pre <> 0)) (PreH27 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH28 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH29 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH30 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH31 : (c_rvv_pre <> 0)) (PreH32 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH33 : (0 <= c_rvv_pre)) (PreH34 : (0 <= c_neon_pre)) (PreH35 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH36 : (vsl_ok 32 vf2 )) (PreH37 : (vsl_ok 64 vf4 )) (PreH38 : (1 <= mr_pre)) (PreH39 : (mr_pre <= 4)) (PreH40 : (0 < nc_pre)) (PreH41 : (4 <= kc_pre)) (PreH42 : ((kc_pre % ( 4 ) ) = 0)) (PreH43 : (a_stride_pre >= kc_pre)) (PreH44 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH45 : (cm_stride_pre >= (4 * nc_pre ))) (PreH46 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH47 : (cn_stride_pre = 32)) (PreH48 : (cn_aligned nc_pre cn_stride_pre )) (PreH49 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH50 : (a_pre <> 0)) (PreH51 : (w_pre <> 0)) (PreH52 : (c_neon_pre <> 0)) (PreH53 : (params_pre <> 0)) (PreH54 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH55 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH56 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH57 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH58 : (c_rvv_pre <> 0)) (PreH59 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  ((( &( "address_copy" ) )) # Ptr  |-> address_copy)
  **  ((( &( "c_rvv" ) )) # Ptr  |-> c_rvv_pre)
  **  ((( &( "c_neon" ) )) # Ptr  |-> c_neon_pre)
  **  ((( &( "equal" ) )) # Int  |-> equal)
  **  ((( &( "row" ) )) # UInt64  |-> row)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_done mr_pre c_neon_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_done mr_pre c_rvv_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
|--
  “ (0 <= row) ” 
  &&  “ (row < mr_pre) ”
.

Definition equivalent_gemm_partial_solve_wit_5_aux := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (row: Z) (equal: Z) (address_copy: Z) (PreH1 : (row < mr_pre)) (PreH2 : (address_copy = c_rvv_pre)) (PreH3 : (0 < c_neon_pre)) (PreH4 : (0 < c_rvv_pre)) (PreH5 : (equal = 1)) (PreH6 : (0 <= row)) (PreH7 : (row <= mr_pre)) (PreH8 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH9 : (vsl_ok 32 vf2 )) (PreH10 : (vsl_ok 64 vf4 )) (PreH11 : (1 <= mr_pre)) (PreH12 : (mr_pre <= 4)) (PreH13 : (0 < nc_pre)) (PreH14 : (4 <= kc_pre)) (PreH15 : ((kc_pre % ( 4 ) ) = 0)) (PreH16 : (a_stride_pre >= kc_pre)) (PreH17 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH18 : (cm_stride_pre >= (4 * nc_pre ))) (PreH19 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH20 : (cn_stride_pre = 32)) (PreH21 : (cn_aligned nc_pre cn_stride_pre )) (PreH22 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH23 : (a_pre <> 0)) (PreH24 : (w_pre <> 0)) (PreH25 : (c_neon_pre <> 0)) (PreH26 : (params_pre <> 0)) (PreH27 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH28 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH29 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH30 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH31 : (c_rvv_pre <> 0)) (PreH32 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH33 : (0 <= c_rvv_pre)) (PreH34 : (0 <= c_neon_pre)) (PreH35 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH36 : (vsl_ok 32 vf2 )) (PreH37 : (vsl_ok 64 vf4 )) (PreH38 : (1 <= mr_pre)) (PreH39 : (mr_pre <= 4)) (PreH40 : (0 < nc_pre)) (PreH41 : (4 <= kc_pre)) (PreH42 : ((kc_pre % ( 4 ) ) = 0)) (PreH43 : (a_stride_pre >= kc_pre)) (PreH44 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH45 : (cm_stride_pre >= (4 * nc_pre ))) (PreH46 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH47 : (cn_stride_pre = 32)) (PreH48 : (cn_aligned nc_pre cn_stride_pre )) (PreH49 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH50 : (a_pre <> 0)) (PreH51 : (w_pre <> 0)) (PreH52 : (c_neon_pre <> 0)) (PreH53 : (params_pre <> 0)) (PreH54 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH55 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH56 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH57 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH58 : (c_rvv_pre <> 0)) (PreH59 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_done mr_pre c_neon_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (output_done mr_pre c_rvv_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
|--
  “ (0 <= row) ” 
  &&  “ (row < mr_pre) ” 
  &&  “ (row < mr_pre) ” 
  &&  “ (address_copy = c_rvv_pre) ” 
  &&  “ (0 < c_neon_pre) ” 
  &&  “ (0 < c_rvv_pre) ” 
  &&  “ (equal = 1) ” 
  &&  “ (0 <= row) ” 
  &&  “ (row <= mr_pre) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ (0 <= c_rvv_pre) ” 
  &&  “ (0 <= c_neon_pre) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ”
  &&  (output_done mr_pre c_neon_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  (output_done mr_pre c_rvv_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition equivalent_gemm_partial_solve_wit_5 := equivalent_gemm_partial_solve_wit_5_pure -> equivalent_gemm_partial_solve_wit_5_aux.

Definition equivalent_gemm_partial_solve_wit_6_pure := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (row: Z) (equal: Z) (address_copy: Z) (PreH1 : (row < mr_pre)) (PreH2 : (address_copy = c_rvv_pre)) (PreH3 : (0 < c_neon_pre)) (PreH4 : (0 < c_rvv_pre)) (PreH5 : (equal = 1)) (PreH6 : (0 <= row)) (PreH7 : (row <= mr_pre)) (PreH8 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH9 : (vsl_ok 32 vf2 )) (PreH10 : (vsl_ok 64 vf4 )) (PreH11 : (1 <= mr_pre)) (PreH12 : (mr_pre <= 4)) (PreH13 : (0 < nc_pre)) (PreH14 : (4 <= kc_pre)) (PreH15 : ((kc_pre % ( 4 ) ) = 0)) (PreH16 : (a_stride_pre >= kc_pre)) (PreH17 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH18 : (cm_stride_pre >= (4 * nc_pre ))) (PreH19 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH20 : (cn_stride_pre = 32)) (PreH21 : (cn_aligned nc_pre cn_stride_pre )) (PreH22 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH23 : (a_pre <> 0)) (PreH24 : (w_pre <> 0)) (PreH25 : (c_neon_pre <> 0)) (PreH26 : (params_pre <> 0)) (PreH27 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH28 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH29 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH30 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH31 : (c_rvv_pre <> 0)) (PreH32 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH33 : (0 <= c_rvv_pre)) (PreH34 : (0 <= c_neon_pre)) (PreH35 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH36 : (vsl_ok 32 vf2 )) (PreH37 : (vsl_ok 64 vf4 )) (PreH38 : (1 <= mr_pre)) (PreH39 : (mr_pre <= 4)) (PreH40 : (0 < nc_pre)) (PreH41 : (4 <= kc_pre)) (PreH42 : ((kc_pre % ( 4 ) ) = 0)) (PreH43 : (a_stride_pre >= kc_pre)) (PreH44 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH45 : (cm_stride_pre >= (4 * nc_pre ))) (PreH46 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH47 : (cn_stride_pre = 32)) (PreH48 : (cn_aligned nc_pre cn_stride_pre )) (PreH49 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH50 : (a_pre <> 0)) (PreH51 : (w_pre <> 0)) (PreH52 : (c_neon_pre <> 0)) (PreH53 : (params_pre <> 0)) (PreH54 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH55 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH56 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH57 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH58 : (c_rvv_pre <> 0)) (PreH59 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  ((( &( "row" ) )) # UInt64  |-> row)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "c_rvv" ) )) # Ptr  |-> c_rvv_pre)
  **  ((( &( "c_neon" ) )) # Ptr  |-> c_neon_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  (paired_row mr_pre c_neon_pre cm_stride_pre c_rvv_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi row )
  **  ((( &( "address_copy" ) )) # Ptr  |-> address_copy)
  **  ((( &( "equal" ) )) # Int  |-> equal)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (0 < c_neon_pre) ” 
  &&  “ (0 < c_rvv_pre) ” 
  &&  “ (0 <= row) ” 
  &&  “ (row < mr_pre) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (cm_stride_pre >= (4 * nc_pre )) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ”
.

Definition equivalent_gemm_partial_solve_wit_6_aux := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (row: Z) (equal: Z) (address_copy: Z) (PreH1 : (row < mr_pre)) (PreH2 : (address_copy = c_rvv_pre)) (PreH3 : (0 < c_neon_pre)) (PreH4 : (0 < c_rvv_pre)) (PreH5 : (equal = 1)) (PreH6 : (0 <= row)) (PreH7 : (row <= mr_pre)) (PreH8 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH9 : (vsl_ok 32 vf2 )) (PreH10 : (vsl_ok 64 vf4 )) (PreH11 : (1 <= mr_pre)) (PreH12 : (mr_pre <= 4)) (PreH13 : (0 < nc_pre)) (PreH14 : (4 <= kc_pre)) (PreH15 : ((kc_pre % ( 4 ) ) = 0)) (PreH16 : (a_stride_pre >= kc_pre)) (PreH17 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH18 : (cm_stride_pre >= (4 * nc_pre ))) (PreH19 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH20 : (cn_stride_pre = 32)) (PreH21 : (cn_aligned nc_pre cn_stride_pre )) (PreH22 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH23 : (a_pre <> 0)) (PreH24 : (w_pre <> 0)) (PreH25 : (c_neon_pre <> 0)) (PreH26 : (params_pre <> 0)) (PreH27 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH28 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH29 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH30 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH31 : (c_rvv_pre <> 0)) (PreH32 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH33 : (0 <= c_rvv_pre)) (PreH34 : (0 <= c_neon_pre)) (PreH35 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH36 : (vsl_ok 32 vf2 )) (PreH37 : (vsl_ok 64 vf4 )) (PreH38 : (1 <= mr_pre)) (PreH39 : (mr_pre <= 4)) (PreH40 : (0 < nc_pre)) (PreH41 : (4 <= kc_pre)) (PreH42 : ((kc_pre % ( 4 ) ) = 0)) (PreH43 : (a_stride_pre >= kc_pre)) (PreH44 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH45 : (cm_stride_pre >= (4 * nc_pre ))) (PreH46 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH47 : (cn_stride_pre = 32)) (PreH48 : (cn_aligned nc_pre cn_stride_pre )) (PreH49 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH50 : (a_pre <> 0)) (PreH51 : (w_pre <> 0)) (PreH52 : (c_neon_pre <> 0)) (PreH53 : (params_pre <> 0)) (PreH54 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH55 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH56 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH57 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH58 : (c_rvv_pre <> 0)) (PreH59 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) ,
  (paired_row mr_pre c_neon_pre cm_stride_pre c_rvv_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi row )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (0 < c_neon_pre) ” 
  &&  “ (0 < c_rvv_pre) ” 
  &&  “ (0 <= row) ” 
  &&  “ (row < mr_pre) ” 
  &&  “ (0 < nc_pre) ” 
  &&  “ (cm_stride_pre >= (4 * nc_pre )) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ (row < mr_pre) ” 
  &&  “ (address_copy = c_rvv_pre) ” 
  &&  “ (0 < c_neon_pre) ” 
  &&  “ (0 < c_rvv_pre) ” 
  &&  “ (equal = 1) ” 
  &&  “ (0 <= row) ” 
  &&  “ (row <= mr_pre) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ (0 <= c_rvv_pre) ” 
  &&  “ (0 <= c_neon_pre) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ”
  &&  (paired_row mr_pre c_neon_pre cm_stride_pre c_rvv_pre cm_stride_pre nc_pre (kc_pre ÷ 4 ) A W lo hi row )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition equivalent_gemm_partial_solve_wit_6 := equivalent_gemm_partial_solve_wit_6_pure -> equivalent_gemm_partial_solve_wit_6_aux.

Definition equivalent_gemm_partial_solve_wit_7_pure := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (X: (@list (@list fp32))) (Y: (@list (@list fp32))) (address_copy: Z) (left_row: Z) (row: Z) (right_row: Z) (equal: Z) (PreH1 : (address_copy = c_rvv_pre)) (PreH2 : (left_row = (c_neon_pre + (row * cm_stride_pre ) ))) (PreH3 : (right_row = (c_rvv_pre + (row * cm_stride_pre ) ))) (PreH4 : (0 < c_neon_pre)) (PreH5 : (0 < c_rvv_pre)) (PreH6 : (equal = 1)) (PreH7 : (0 <= row)) (PreH8 : (row <= mr_pre)) (PreH9 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH10 : (vsl_ok 32 vf2 )) (PreH11 : (vsl_ok 64 vf4 )) (PreH12 : (1 <= mr_pre)) (PreH13 : (mr_pre <= 4)) (PreH14 : (0 < nc_pre)) (PreH15 : (4 <= kc_pre)) (PreH16 : ((kc_pre % ( 4 ) ) = 0)) (PreH17 : (a_stride_pre >= kc_pre)) (PreH18 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH19 : (cm_stride_pre >= (4 * nc_pre ))) (PreH20 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH21 : (cn_stride_pre = 32)) (PreH22 : (cn_aligned nc_pre cn_stride_pre )) (PreH23 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH24 : (a_pre <> 0)) (PreH25 : (w_pre <> 0)) (PreH26 : (c_neon_pre <> 0)) (PreH27 : (params_pre <> 0)) (PreH28 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH29 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH30 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH31 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH32 : (c_rvv_pre <> 0)) (PreH33 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH34 : (0 <= row)) (PreH35 : (row < mr_pre)) (PreH36 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W X lo hi )) (PreH37 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W Y lo hi )) (PreH38 : (values_agree nc_pre (Znth (row) (X) ((@nil fp32))) (Znth (row) (Y) ((@nil fp32))) )) ,
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "address_copy" ) )) # Ptr  |-> address_copy)
  **  ((( &( "c_rvv" ) )) # Ptr  |-> c_rvv_pre)
  **  ((( &( "left_row" ) )) # Ptr  |-> left_row)
  **  ((( &( "c_neon" ) )) # Ptr  |-> c_neon_pre)
  **  ((( &( "row" ) )) # UInt64  |-> row)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "right_row" ) )) # Ptr  |-> right_row)
  **  ((( &( "equal" ) )) # Int  |-> equal)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full (c_neon_pre + (row * cm_stride_pre ) ) nc_pre (Znth (row) (X) ((@nil fp32))) )
  **  (FloatArray.full (c_rvv_pre + (row * cm_stride_pre ) ) nc_pre (Znth (row) (Y) ((@nil fp32))) )
  **  (input_except mr_pre c_neon_pre cm_stride_pre nc_pre X row )
  **  (input_except mr_pre c_rvv_pre cm_stride_pre nc_pre Y row )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (0 <= nc_pre) ” 
  &&  “ (nc_pre <= UINT64_MAX) ” 
  &&  “ (values_agree nc_pre (Znth (row) (X) ((@nil fp32))) (Znth (row) (Y) ((@nil fp32))) ) ”
.

Definition equivalent_gemm_partial_solve_wit_7_aux := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (X: (@list (@list fp32))) (Y: (@list (@list fp32))) (address_copy: Z) (left_row: Z) (row: Z) (right_row: Z) (equal: Z) (PreH1 : (address_copy = c_rvv_pre)) (PreH2 : (left_row = (c_neon_pre + (row * cm_stride_pre ) ))) (PreH3 : (right_row = (c_rvv_pre + (row * cm_stride_pre ) ))) (PreH4 : (0 < c_neon_pre)) (PreH5 : (0 < c_rvv_pre)) (PreH6 : (equal = 1)) (PreH7 : (0 <= row)) (PreH8 : (row <= mr_pre)) (PreH9 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH10 : (vsl_ok 32 vf2 )) (PreH11 : (vsl_ok 64 vf4 )) (PreH12 : (1 <= mr_pre)) (PreH13 : (mr_pre <= 4)) (PreH14 : (0 < nc_pre)) (PreH15 : (4 <= kc_pre)) (PreH16 : ((kc_pre % ( 4 ) ) = 0)) (PreH17 : (a_stride_pre >= kc_pre)) (PreH18 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH19 : (cm_stride_pre >= (4 * nc_pre ))) (PreH20 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH21 : (cn_stride_pre = 32)) (PreH22 : (cn_aligned nc_pre cn_stride_pre )) (PreH23 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH24 : (a_pre <> 0)) (PreH25 : (w_pre <> 0)) (PreH26 : (c_neon_pre <> 0)) (PreH27 : (params_pre <> 0)) (PreH28 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH29 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH30 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH31 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH32 : (c_rvv_pre <> 0)) (PreH33 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH34 : (0 <= row)) (PreH35 : (row < mr_pre)) (PreH36 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W X lo hi )) (PreH37 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W Y lo hi )) (PreH38 : (values_agree nc_pre (Znth (row) (X) ((@nil fp32))) (Znth (row) (Y) ((@nil fp32))) )) ,
  (FloatArray.full (c_neon_pre + (row * cm_stride_pre ) ) nc_pre (Znth (row) (X) ((@nil fp32))) )
  **  (FloatArray.full (c_rvv_pre + (row * cm_stride_pre ) ) nc_pre (Znth (row) (Y) ((@nil fp32))) )
  **  (input_except mr_pre c_neon_pre cm_stride_pre nc_pre X row )
  **  (input_except mr_pre c_rvv_pre cm_stride_pre nc_pre Y row )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (0 <= nc_pre) ” 
  &&  “ (nc_pre <= UINT64_MAX) ” 
  &&  “ (values_agree nc_pre (Znth (row) (X) ((@nil fp32))) (Znth (row) (Y) ((@nil fp32))) ) ” 
  &&  “ (address_copy = c_rvv_pre) ” 
  &&  “ (left_row = (c_neon_pre + (row * cm_stride_pre ) )) ” 
  &&  “ (right_row = (c_rvv_pre + (row * cm_stride_pre ) )) ” 
  &&  “ (0 < c_neon_pre) ” 
  &&  “ (0 < c_rvv_pre) ” 
  &&  “ (equal = 1) ” 
  &&  “ (0 <= row) ” 
  &&  “ (row <= mr_pre) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ (0 <= row) ” 
  &&  “ (row < mr_pre) ” 
  &&  “ (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W X lo hi ) ” 
  &&  “ (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W Y lo hi ) ” 
  &&  “ (values_agree nc_pre (Znth (row) (X) ((@nil fp32))) (Znth (row) (Y) ((@nil fp32))) ) ”
  &&  (FloatArray.full left_row nc_pre (Znth (row) (X) ((@nil fp32))) )
  **  (FloatArray.full right_row nc_pre (Znth (row) (Y) ((@nil fp32))) )
  **  (input_except mr_pre c_neon_pre cm_stride_pre nc_pre X row )
  **  (input_except mr_pre c_rvv_pre cm_stride_pre nc_pre Y row )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition equivalent_gemm_partial_solve_wit_7 := equivalent_gemm_partial_solve_wit_7_pure -> equivalent_gemm_partial_solve_wit_7_aux.

Definition equivalent_gemm_partial_solve_wit_8_pure := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (X: (@list (@list fp32))) (Y: (@list (@list fp32))) (address_copy: Z) (left_row: Z) (row: Z) (right_row: Z) (equal: Z) (retval: Z) (PreH1 : (comparator_success retval )) (PreH2 : (address_copy = c_rvv_pre)) (PreH3 : (left_row = (c_neon_pre + (row * cm_stride_pre ) ))) (PreH4 : (right_row = (c_rvv_pre + (row * cm_stride_pre ) ))) (PreH5 : (0 < c_neon_pre)) (PreH6 : (0 < c_rvv_pre)) (PreH7 : (equal = 1)) (PreH8 : (0 <= row)) (PreH9 : (row <= mr_pre)) (PreH10 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH11 : (vsl_ok 32 vf2 )) (PreH12 : (vsl_ok 64 vf4 )) (PreH13 : (1 <= mr_pre)) (PreH14 : (mr_pre <= 4)) (PreH15 : (0 < nc_pre)) (PreH16 : (4 <= kc_pre)) (PreH17 : ((kc_pre % ( 4 ) ) = 0)) (PreH18 : (a_stride_pre >= kc_pre)) (PreH19 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH20 : (cm_stride_pre >= (4 * nc_pre ))) (PreH21 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH22 : (cn_stride_pre = 32)) (PreH23 : (cn_aligned nc_pre cn_stride_pre )) (PreH24 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH25 : (a_pre <> 0)) (PreH26 : (w_pre <> 0)) (PreH27 : (c_neon_pre <> 0)) (PreH28 : (params_pre <> 0)) (PreH29 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH30 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH31 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH32 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH33 : (c_rvv_pre <> 0)) (PreH34 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH35 : (0 <= row)) (PreH36 : (row < mr_pre)) (PreH37 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W X lo hi )) (PreH38 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W Y lo hi )) (PreH39 : (values_agree nc_pre (Znth (row) (X) ((@nil fp32))) (Znth (row) (Y) ((@nil fp32))) )) ,
  (FloatArray.full left_row nc_pre (Znth (row) (X) ((@nil fp32))) )
  **  (FloatArray.full right_row nc_pre (Znth (row) (Y) ((@nil fp32))) )
  **  ((( &( "result" ) )) # Int  |-> retval)
  **  ((( &( "address_copy" ) )) # Ptr  |-> address_copy)
  **  ((( &( "c_rvv" ) )) # Ptr  |-> c_rvv_pre)
  **  ((( &( "left_row" ) )) # Ptr  |-> left_row)
  **  ((( &( "c_neon" ) )) # Ptr  |-> c_neon_pre)
  **  ((( &( "row" ) )) # UInt64  |-> row)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "right_row" ) )) # Ptr  |-> right_row)
  **  ((( &( "equal" ) )) # Int  |-> equal)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (input_except mr_pre c_neon_pre cm_stride_pre nc_pre X row )
  **  (input_except mr_pre c_rvv_pre cm_stride_pre nc_pre Y row )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (comparator_success retval ) ”
.

Definition equivalent_gemm_partial_solve_wit_8_aux := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_rvv_pre: Z) (c_neon_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (X: (@list (@list fp32))) (Y: (@list (@list fp32))) (address_copy: Z) (left_row: Z) (row: Z) (right_row: Z) (equal: Z) (retval: Z) (PreH1 : (comparator_success retval )) (PreH2 : (address_copy = c_rvv_pre)) (PreH3 : (left_row = (c_neon_pre + (row * cm_stride_pre ) ))) (PreH4 : (right_row = (c_rvv_pre + (row * cm_stride_pre ) ))) (PreH5 : (0 < c_neon_pre)) (PreH6 : (0 < c_rvv_pre)) (PreH7 : (equal = 1)) (PreH8 : (0 <= row)) (PreH9 : (row <= mr_pre)) (PreH10 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH11 : (vsl_ok 32 vf2 )) (PreH12 : (vsl_ok 64 vf4 )) (PreH13 : (1 <= mr_pre)) (PreH14 : (mr_pre <= 4)) (PreH15 : (0 < nc_pre)) (PreH16 : (4 <= kc_pre)) (PreH17 : ((kc_pre % ( 4 ) ) = 0)) (PreH18 : (a_stride_pre >= kc_pre)) (PreH19 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH20 : (cm_stride_pre >= (4 * nc_pre ))) (PreH21 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH22 : (cn_stride_pre = 32)) (PreH23 : (cn_aligned nc_pre cn_stride_pre )) (PreH24 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH25 : (a_pre <> 0)) (PreH26 : (w_pre <> 0)) (PreH27 : (c_neon_pre <> 0)) (PreH28 : (params_pre <> 0)) (PreH29 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH30 : (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH31 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH32 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) (PreH33 : (c_rvv_pre <> 0)) (PreH34 : (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH35 : (0 <= row)) (PreH36 : (row < mr_pre)) (PreH37 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W X lo hi )) (PreH38 : (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W Y lo hi )) (PreH39 : (values_agree nc_pre (Znth (row) (X) ((@nil fp32))) (Znth (row) (Y) ((@nil fp32))) )) ,
  (FloatArray.full left_row nc_pre (Znth (row) (X) ((@nil fp32))) )
  **  (FloatArray.full right_row nc_pre (Znth (row) (Y) ((@nil fp32))) )
  **  (input_except mr_pre c_neon_pre cm_stride_pre nc_pre X row )
  **  (input_except mr_pre c_rvv_pre cm_stride_pre nc_pre Y row )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (comparator_success retval ) ” 
  &&  “ (comparator_success retval ) ” 
  &&  “ (address_copy = c_rvv_pre) ” 
  &&  “ (left_row = (c_neon_pre + (row * cm_stride_pre ) )) ” 
  &&  “ (right_row = (c_rvv_pre + (row * cm_stride_pre ) )) ” 
  &&  “ (0 < c_neon_pre) ” 
  &&  “ (0 < c_rvv_pre) ” 
  &&  “ (equal = 1) ” 
  &&  “ (0 <= row) ” 
  &&  “ (row <= mr_pre) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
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
  &&  “ (c_neon_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX) ” 
  &&  “ (((c_neon_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (c_rvv_pre <> 0) ” 
  &&  “ (((c_rvv_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX) ” 
  &&  “ (0 <= row) ” 
  &&  “ (row < mr_pre) ” 
  &&  “ (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W X lo hi ) ” 
  &&  “ (rows_ok mr_pre nc_pre (kc_pre ÷ 4 ) A W Y lo hi ) ” 
  &&  “ (values_agree nc_pre (Znth (row) (X) ((@nil fp32))) (Znth (row) (Y) ((@nil fp32))) ) ”
  &&  (FloatArray.full left_row nc_pre (Znth (row) (X) ((@nil fp32))) )
  **  (FloatArray.full right_row nc_pre (Znth (row) (Y) ((@nil fp32))) )
  **  (input_except mr_pre c_neon_pre cm_stride_pre nc_pre X row )
  **  (input_except mr_pre c_rvv_pre cm_stride_pre nc_pre Y row )
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition equivalent_gemm_partial_solve_wit_8 := equivalent_gemm_partial_solve_wit_8_pure -> equivalent_gemm_partial_solve_wit_8_aux.

Definition equivalent_gemm_which_implies_wit_1 := 
(
forall (hi: fp32) (lo: fp32) (W: (@list fp32)) (A: (@list (@list fp32))) (row: Z) (mr: Z) (kc: Z) (nc: Z) (cm_stride: Z) (c_neon: Z) (c_rvv: Z) (PreH1 : (0 <= row)) (PreH2 : (row < mr)) ,
  (output_done mr c_neon cm_stride nc (kc ÷ 4 ) A W lo hi )
  **  (output_done mr c_rvv cm_stride nc (kc ÷ 4 ) A W lo hi )
|--
  (paired_row mr c_neon cm_stride c_rvv cm_stride nc (kc ÷ 4 ) A W lo hi row )
) \/
(
forall (hi: fp32) (lo: fp32) (W: (@list fp32)) (A: (@list (@list fp32))) (row: Z) (mr: Z) (kc: Z) (nc: Z) (cm_stride: Z) (c_neon: Z) (c_rvv: Z) (PreH1 : (0 <= row)) (PreH2 : (row < mr)) ,
  (output_done mr c_neon cm_stride nc (kc ÷ 4 ) A W lo hi )
  **  (output_done mr c_rvv cm_stride nc (kc ÷ 4 ) A W lo hi )
|--
  (paired_row mr c_neon cm_stride c_rvv cm_stride nc (kc ÷ 4 ) A W lo hi row )
).

Definition equivalent_gemm_which_implies_wit_1_split_goal_spatial := 
forall (hi: fp32) (lo: fp32) (W: (@list fp32)) (A: (@list (@list fp32))) (row: Z) (mr: Z) (kc: Z) (nc: Z) (cm_stride: Z) (c_neon: Z) (c_rvv: Z) (PreH1 : (0 <= row)) (PreH2 : (row < mr)) ,
  (output_done mr c_neon cm_stride nc (kc ÷ 4 ) A W lo hi )
  **  (output_done mr c_rvv cm_stride nc (kc ÷ 4 ) A W lo hi )
|--
  (paired_row mr c_neon cm_stride c_rvv cm_stride nc (kc ÷ 4 ) A W lo hi row )
.

Definition equivalent_gemm_which_implies_wit_2 := 
(
forall (hi: fp32) (lo: fp32) (W: (@list fp32)) (A: (@list (@list fp32))) (c_neon: Z) (c_rvv: Z) (row: Z) (mr: Z) (nc: Z) (cm_stride: Z) (kc: Z) (PreH1 : (0 < c_neon)) (PreH2 : (0 < c_rvv)) (PreH3 : (0 <= row)) (PreH4 : (row < mr)) (PreH5 : (0 < nc)) (PreH6 : (cm_stride >= (4 * nc ))) (PreH7 : (((c_neon + ((mr - 1 ) * cm_stride ) ) + (4 * nc ) ) <= UINT64_MAX)) (PreH8 : (((c_rvv + ((mr - 1 ) * cm_stride ) ) + (4 * nc ) ) <= UINT64_MAX)) ,
  (paired_row mr c_neon cm_stride c_rvv cm_stride nc (kc ÷ 4 ) A W lo hi row )
|--
  EX (Y: (@list (@list fp32)))  (X: (@list (@list fp32))) ,
  “ (0 < c_neon) ” 
  &&  “ (0 < c_rvv) ” 
  &&  “ (0 <= row) ” 
  &&  “ (row < mr) ” 
  &&  “ (0 < nc) ” 
  &&  “ (cm_stride >= (4 * nc )) ” 
  &&  “ (((c_neon + ((mr - 1 ) * cm_stride ) ) + (4 * nc ) ) <= UINT64_MAX) ” 
  &&  “ (((c_rvv + ((mr - 1 ) * cm_stride ) ) + (4 * nc ) ) <= UINT64_MAX) ” 
  &&  “ (rows_ok mr nc (kc ÷ 4 ) A W X lo hi ) ” 
  &&  “ (rows_ok mr nc (kc ÷ 4 ) A W Y lo hi ) ” 
  &&  “ (values_agree nc (Znth (row) (X) ((@nil fp32))) (Znth (row) (Y) ((@nil fp32))) ) ”
  &&  (FloatArray.full (c_neon + (row * cm_stride ) ) nc (Znth (row) (X) ((@nil fp32))) )
  **  (FloatArray.full (c_rvv + (row * cm_stride ) ) nc (Znth (row) (Y) ((@nil fp32))) )
  **  (input_except mr c_neon cm_stride nc X row )
  **  (input_except mr c_rvv cm_stride nc Y row )
) \/
(
forall (hi: fp32) (lo: fp32) (W: (@list fp32)) (A: (@list (@list fp32))) (c_neon: Z) (c_rvv: Z) (row: Z) (mr: Z) (nc: Z) (cm_stride: Z) (kc: Z) (PreH1 : (0 < c_neon)) (PreH2 : (0 < c_rvv)) (PreH3 : (0 <= row)) (PreH4 : (row < mr)) (PreH5 : (0 < nc)) (PreH6 : (cm_stride >= (4 * nc ))) (PreH7 : (((c_neon + ((mr - 1 ) * cm_stride ) ) + (4 * nc ) ) <= UINT64_MAX)) (PreH8 : (((c_rvv + ((mr - 1 ) * cm_stride ) ) + (4 * nc ) ) <= UINT64_MAX)) ,
  (paired_row mr c_neon cm_stride c_rvv cm_stride nc (kc ÷ 4 ) A W lo hi row )
|--
  EX (Y: (@list (@list fp32)))  (X: (@list (@list fp32))) ,
  “ (0 < c_neon) ” 
  &&  “ (0 < c_rvv) ” 
  &&  “ (0 <= row) ” 
  &&  “ (row < mr) ” 
  &&  “ (0 < nc) ” 
  &&  “ (cm_stride >= (4 * nc )) ” 
  &&  “ (((c_neon + ((mr - 1 ) * cm_stride ) ) + (4 * nc ) ) <= UINT64_MAX) ” 
  &&  “ (((c_rvv + ((mr - 1 ) * cm_stride ) ) + (4 * nc ) ) <= UINT64_MAX) ” 
  &&  “ (rows_ok mr nc (kc ÷ 4 ) A W X lo hi ) ” 
  &&  “ (rows_ok mr nc (kc ÷ 4 ) A W Y lo hi ) ” 
  &&  “ (values_agree nc (Znth (row) (X) ((@nil fp32))) (Znth (row) (Y) ((@nil fp32))) ) ”
  &&  (FloatArray.full (c_neon + (row * cm_stride ) ) nc (Znth (row) (X) ((@nil fp32))) )
  **  (FloatArray.full (c_rvv + (row * cm_stride ) ) nc (Znth (row) (Y) ((@nil fp32))) )
  **  (input_except mr c_neon cm_stride nc X row )
  **  (input_except mr c_rvv cm_stride nc Y row )
).

Definition equivalent_gemm_which_implies_wit_3 := 
(
forall (result: Z) (PreH1 : (comparator_success result )) ,
  TT && emp 
|--
  “ (result = 1) ”
  &&  emp
) \/
(
forall (result: Z) (PreH1 : (comparator_success result )) ,
  TT && emp 
|--
  “ (result = 1) ”
  &&  emp
).

Definition equivalent_gemm_which_implies_wit_3_split_goal_1 := 
forall (result: Z) (PreH1 : (comparator_success result )) ,
  (result = 1)
.

Module Type VC_Correct.

Include exact_array_Strategy_Correct.
Include neon_array_Strategy_Correct.

Axiom proof_of_observe_pointer_return_wit_1 : observe_pointer_return_wit_1.
Axiom proof_of_equivalent_gemm_safety_wit_1 : equivalent_gemm_safety_wit_1.
Axiom proof_of_equivalent_gemm_safety_wit_2 : equivalent_gemm_safety_wit_2.
Axiom proof_of_equivalent_gemm_entail_wit_1 : equivalent_gemm_entail_wit_1.
Axiom proof_of_equivalent_gemm_entail_wit_2 : equivalent_gemm_entail_wit_2.
Axiom proof_of_equivalent_gemm_entail_wit_3_1 : equivalent_gemm_entail_wit_3_1.
Axiom proof_of_equivalent_gemm_entail_wit_3_2 : equivalent_gemm_entail_wit_3_2.
Axiom proof_of_equivalent_gemm_entail_wit_3_3 : equivalent_gemm_entail_wit_3_3.
Axiom proof_of_equivalent_gemm_entail_wit_4 : equivalent_gemm_entail_wit_4.
Axiom proof_of_equivalent_gemm_return_wit_1 : equivalent_gemm_return_wit_1.
Axiom proof_of_equivalent_gemm_partial_solve_wit_1 : equivalent_gemm_partial_solve_wit_1.
Axiom proof_of_equivalent_gemm_partial_solve_wit_2 : equivalent_gemm_partial_solve_wit_2.
Axiom proof_of_equivalent_gemm_partial_solve_wit_3_pure : equivalent_gemm_partial_solve_wit_3_pure.
Axiom proof_of_equivalent_gemm_partial_solve_wit_3 : equivalent_gemm_partial_solve_wit_3.
Axiom proof_of_equivalent_gemm_partial_solve_wit_4_pure : equivalent_gemm_partial_solve_wit_4_pure.
Axiom proof_of_equivalent_gemm_partial_solve_wit_4 : equivalent_gemm_partial_solve_wit_4.
Axiom proof_of_equivalent_gemm_partial_solve_wit_5_pure : equivalent_gemm_partial_solve_wit_5_pure.
Axiom proof_of_equivalent_gemm_partial_solve_wit_5 : equivalent_gemm_partial_solve_wit_5.
Axiom proof_of_equivalent_gemm_partial_solve_wit_6_pure : equivalent_gemm_partial_solve_wit_6_pure.
Axiom proof_of_equivalent_gemm_partial_solve_wit_6 : equivalent_gemm_partial_solve_wit_6.
Axiom proof_of_equivalent_gemm_partial_solve_wit_7_pure : equivalent_gemm_partial_solve_wit_7_pure.
Axiom proof_of_equivalent_gemm_partial_solve_wit_7 : equivalent_gemm_partial_solve_wit_7.
Axiom proof_of_equivalent_gemm_partial_solve_wit_8_pure : equivalent_gemm_partial_solve_wit_8_pure.
Axiom proof_of_equivalent_gemm_partial_solve_wit_8 : equivalent_gemm_partial_solve_wit_8.
Axiom proof_of_equivalent_gemm_which_implies_wit_1 : equivalent_gemm_which_implies_wit_1.
Axiom proof_of_equivalent_gemm_which_implies_wit_2 : equivalent_gemm_which_implies_wit_2.
Axiom proof_of_equivalent_gemm_which_implies_wit_3 : equivalent_gemm_which_implies_wit_3.

End VC_Correct.
