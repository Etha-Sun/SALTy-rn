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
Require Import C03Msg47Public.Facts.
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

(*----- Function public_rvv_gemm -----*)

Definition public_rvv_gemm_entail_wit_1 := 
(
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 <= params_pre)) (PreH2 : (0 <= c_pre)) (PreH3 : (0 <= w_pre)) (PreH4 : (0 <= a_pre)) (PreH5 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH6 : (vsl_ok 8 vf2 )) (PreH7 : (vsl_ok 16 vf4 )) (PreH8 : (1 <= mr_pre)) (PreH9 : (mr_pre <= 4)) (PreH10 : (0 < nc_pre)) (PreH11 : (4 <= kc_pre)) (PreH12 : ((kc_pre % ( 4 ) ) = 0)) (PreH13 : (a_stride_pre >= kc_pre)) (PreH14 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH15 : (cm_stride_pre >= (4 * nc_pre ))) (PreH16 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH17 : (cn_stride_pre = 32)) (PreH18 : (cn_aligned nc_pre cn_stride_pre )) (PreH19 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH20 : (a_pre <> 0)) (PreH21 : (w_pre <> 0)) (PreH22 : (c_pre <> 0)) (PreH23 : (params_pre <> 0)) (PreH24 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH25 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH26 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH27 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (params_pre = params_pre) ” 
  &&  “ (0 < a_pre) ” 
  &&  “ (0 < w_pre) ” 
  &&  “ (0 < c_pre) ” 
  &&  “ (0 < params_pre) ” 
  &&  “ (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre ) ” 
  &&  “ (vsl_ok 8 private_vf2 ) ” 
  &&  “ (vsl_ok 16 private_vf4 ) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
  &&  “ (vsl_ok 8 vf2 ) ” 
  &&  “ (vsl_ok 16 vf4 ) ” 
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
) \/
(
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 <= params_pre)) (PreH2 : (0 <= c_pre)) (PreH3 : (0 <= w_pre)) (PreH4 : (0 <= a_pre)) (PreH5 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH6 : (vsl_ok 8 vf2 )) (PreH7 : (vsl_ok 16 vf4 )) (PreH8 : (1 <= mr_pre)) (PreH9 : (mr_pre <= 4)) (PreH10 : (0 < nc_pre)) (PreH11 : (4 <= kc_pre)) (PreH12 : ((kc_pre % ( 4 ) ) = 0)) (PreH13 : (a_stride_pre >= kc_pre)) (PreH14 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH15 : (cm_stride_pre >= (4 * nc_pre ))) (PreH16 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH17 : (cn_stride_pre = 32)) (PreH18 : (cn_aligned nc_pre cn_stride_pre )) (PreH19 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH20 : (a_pre <> 0)) (PreH21 : (w_pre <> 0)) (PreH22 : (c_pre <> 0)) (PreH23 : (params_pre <> 0)) (PreH24 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH25 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH26 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH27 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  TT && emp 
|--
  “ (vsl_ok 16 private_vf4 ) ” 
  &&  “ (vsl_ok 8 private_vf2 ) ” 
  &&  “ (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre ) ”
  &&  emp
).

Definition public_rvv_gemm_entail_wit_1_split_goal_1 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 <= params_pre)) (PreH2 : (0 <= c_pre)) (PreH3 : (0 <= w_pre)) (PreH4 : (0 <= a_pre)) (PreH5 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH6 : (vsl_ok 8 vf2 )) (PreH7 : (vsl_ok 16 vf4 )) (PreH8 : (1 <= mr_pre)) (PreH9 : (mr_pre <= 4)) (PreH10 : (0 < nc_pre)) (PreH11 : (4 <= kc_pre)) (PreH12 : ((kc_pre % ( 4 ) ) = 0)) (PreH13 : (a_stride_pre >= kc_pre)) (PreH14 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH15 : (cm_stride_pre >= (4 * nc_pre ))) (PreH16 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH17 : (cn_stride_pre = 32)) (PreH18 : (cn_aligned nc_pre cn_stride_pre )) (PreH19 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH20 : (a_pre <> 0)) (PreH21 : (w_pre <> 0)) (PreH22 : (c_pre <> 0)) (PreH23 : (params_pre <> 0)) (PreH24 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH25 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH26 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH27 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  (vsl_ok 16 private_vf4 )
.

Definition public_rvv_gemm_entail_wit_1_split_goal_2 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 <= params_pre)) (PreH2 : (0 <= c_pre)) (PreH3 : (0 <= w_pre)) (PreH4 : (0 <= a_pre)) (PreH5 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH6 : (vsl_ok 8 vf2 )) (PreH7 : (vsl_ok 16 vf4 )) (PreH8 : (1 <= mr_pre)) (PreH9 : (mr_pre <= 4)) (PreH10 : (0 < nc_pre)) (PreH11 : (4 <= kc_pre)) (PreH12 : ((kc_pre % ( 4 ) ) = 0)) (PreH13 : (a_stride_pre >= kc_pre)) (PreH14 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH15 : (cm_stride_pre >= (4 * nc_pre ))) (PreH16 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH17 : (cn_stride_pre = 32)) (PreH18 : (cn_aligned nc_pre cn_stride_pre )) (PreH19 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH20 : (a_pre <> 0)) (PreH21 : (w_pre <> 0)) (PreH22 : (c_pre <> 0)) (PreH23 : (params_pre <> 0)) (PreH24 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH25 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH26 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH27 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  (vsl_ok 8 private_vf2 )
.

Definition public_rvv_gemm_entail_wit_1_split_goal_3 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 <= params_pre)) (PreH2 : (0 <= c_pre)) (PreH3 : (0 <= w_pre)) (PreH4 : (0 <= a_pre)) (PreH5 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH6 : (vsl_ok 8 vf2 )) (PreH7 : (vsl_ok 16 vf4 )) (PreH8 : (1 <= mr_pre)) (PreH9 : (mr_pre <= 4)) (PreH10 : (0 < nc_pre)) (PreH11 : (4 <= kc_pre)) (PreH12 : ((kc_pre % ( 4 ) ) = 0)) (PreH13 : (a_stride_pre >= kc_pre)) (PreH14 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH15 : (cm_stride_pre >= (4 * nc_pre ))) (PreH16 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH17 : (cn_stride_pre = 32)) (PreH18 : (cn_aligned nc_pre cn_stride_pre )) (PreH19 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH20 : (a_pre <> 0)) (PreH21 : (w_pre <> 0)) (PreH22 : (c_pre <> 0)) (PreH23 : (params_pre <> 0)) (PreH24 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH25 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH26 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH27 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre )
.

Definition public_rvv_gemm_return_wit_1 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (address_copy: Z) (PreH1 : (address_copy = params_pre)) (PreH2 : (0 < a_pre)) (PreH3 : (0 < w_pre)) (PreH4 : (0 < c_pre)) (PreH5 : (0 < params_pre)) (PreH6 : (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre )) (PreH7 : (vsl_ok 8 private_vf2 )) (PreH8 : (vsl_ok 16 private_vf4 )) (PreH9 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH10 : (vsl_ok 8 vf2 )) (PreH11 : (vsl_ok 16 vf4 )) (PreH12 : (1 <= mr_pre)) (PreH13 : (mr_pre <= 4)) (PreH14 : (0 < nc_pre)) (PreH15 : (4 <= kc_pre)) (PreH16 : ((kc_pre % ( 4 ) ) = 0)) (PreH17 : (a_stride_pre >= kc_pre)) (PreH18 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH19 : (cm_stride_pre >= (4 * nc_pre ))) (PreH20 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH21 : (cn_stride_pre = 32)) (PreH22 : (cn_aligned nc_pre cn_stride_pre )) (PreH23 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH24 : (a_pre <> 0)) (PreH25 : (w_pre <> 0)) (PreH26 : (c_pre <> 0)) (PreH27 : (params_pre <> 0)) (PreH28 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH29 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH30 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH31 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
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

Definition public_rvv_gemm_partial_solve_wit_1 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH2 : (vsl_ok 8 vf2 )) (PreH3 : (vsl_ok 16 vf4 )) (PreH4 : (1 <= mr_pre)) (PreH5 : (mr_pre <= 4)) (PreH6 : (0 < nc_pre)) (PreH7 : (4 <= kc_pre)) (PreH8 : ((kc_pre % ( 4 ) ) = 0)) (PreH9 : (a_stride_pre >= kc_pre)) (PreH10 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH11 : (cm_stride_pre >= (4 * nc_pre ))) (PreH12 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH13 : (cn_stride_pre = 32)) (PreH14 : (cn_aligned nc_pre cn_stride_pre )) (PreH15 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH16 : (a_pre <> 0)) (PreH17 : (w_pre <> 0)) (PreH18 : (c_pre <> 0)) (PreH19 : (params_pre <> 0)) (PreH20 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH21 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH22 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH23 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
  &&  “ (vsl_ok 8 vf2 ) ” 
  &&  “ (vsl_ok 16 vf4 ) ” 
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

Definition public_rvv_gemm_partial_solve_wit_2 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 <= a_pre)) (PreH2 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH3 : (vsl_ok 8 vf2 )) (PreH4 : (vsl_ok 16 vf4 )) (PreH5 : (1 <= mr_pre)) (PreH6 : (mr_pre <= 4)) (PreH7 : (0 < nc_pre)) (PreH8 : (4 <= kc_pre)) (PreH9 : ((kc_pre % ( 4 ) ) = 0)) (PreH10 : (a_stride_pre >= kc_pre)) (PreH11 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH12 : (cm_stride_pre >= (4 * nc_pre ))) (PreH13 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH14 : (cn_stride_pre = 32)) (PreH15 : (cn_aligned nc_pre cn_stride_pre )) (PreH16 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH17 : (a_pre <> 0)) (PreH18 : (w_pre <> 0)) (PreH19 : (c_pre <> 0)) (PreH20 : (params_pre <> 0)) (PreH21 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH22 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH23 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH24 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (0 <= a_pre) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
  &&  “ (vsl_ok 8 vf2 ) ” 
  &&  “ (vsl_ok 16 vf4 ) ” 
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

Definition public_rvv_gemm_partial_solve_wit_3 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 <= w_pre)) (PreH2 : (0 <= a_pre)) (PreH3 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH4 : (vsl_ok 8 vf2 )) (PreH5 : (vsl_ok 16 vf4 )) (PreH6 : (1 <= mr_pre)) (PreH7 : (mr_pre <= 4)) (PreH8 : (0 < nc_pre)) (PreH9 : (4 <= kc_pre)) (PreH10 : ((kc_pre % ( 4 ) ) = 0)) (PreH11 : (a_stride_pre >= kc_pre)) (PreH12 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH13 : (cm_stride_pre >= (4 * nc_pre ))) (PreH14 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH15 : (cn_stride_pre = 32)) (PreH16 : (cn_aligned nc_pre cn_stride_pre )) (PreH17 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH18 : (a_pre <> 0)) (PreH19 : (w_pre <> 0)) (PreH20 : (c_pre <> 0)) (PreH21 : (params_pre <> 0)) (PreH22 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH23 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH24 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH25 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (0 <= w_pre) ” 
  &&  “ (0 <= a_pre) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
  &&  “ (vsl_ok 8 vf2 ) ” 
  &&  “ (vsl_ok 16 vf4 ) ” 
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

Definition public_rvv_gemm_partial_solve_wit_4 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (PreH1 : (0 <= c_pre)) (PreH2 : (0 <= w_pre)) (PreH3 : (0 <= a_pre)) (PreH4 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH5 : (vsl_ok 8 vf2 )) (PreH6 : (vsl_ok 16 vf4 )) (PreH7 : (1 <= mr_pre)) (PreH8 : (mr_pre <= 4)) (PreH9 : (0 < nc_pre)) (PreH10 : (4 <= kc_pre)) (PreH11 : ((kc_pre % ( 4 ) ) = 0)) (PreH12 : (a_stride_pre >= kc_pre)) (PreH13 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH14 : (cm_stride_pre >= (4 * nc_pre ))) (PreH15 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH16 : (cn_stride_pre = 32)) (PreH17 : (cn_aligned nc_pre cn_stride_pre )) (PreH18 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH19 : (a_pre <> 0)) (PreH20 : (w_pre <> 0)) (PreH21 : (c_pre <> 0)) (PreH22 : (params_pre <> 0)) (PreH23 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH24 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH25 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH26 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (0 <= c_pre) ” 
  &&  “ (0 <= w_pre) ” 
  &&  “ (0 <= a_pre) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
  &&  “ (vsl_ok 8 vf2 ) ” 
  &&  “ (vsl_ok 16 vf4 ) ” 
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

Definition public_rvv_gemm_partial_solve_wit_5_pure := 
(
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (address_copy: Z) (PreH1 : (address_copy = params_pre)) (PreH2 : (0 < a_pre)) (PreH3 : (0 < w_pre)) (PreH4 : (0 < c_pre)) (PreH5 : (0 < params_pre)) (PreH6 : (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre )) (PreH7 : (vsl_ok 8 private_vf2 )) (PreH8 : (vsl_ok 16 private_vf4 )) (PreH9 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH10 : (vsl_ok 8 vf2 )) (PreH11 : (vsl_ok 16 vf4 )) (PreH12 : (1 <= mr_pre)) (PreH13 : (mr_pre <= 4)) (PreH14 : (0 < nc_pre)) (PreH15 : (4 <= kc_pre)) (PreH16 : ((kc_pre % ( 4 ) ) = 0)) (PreH17 : (a_stride_pre >= kc_pre)) (PreH18 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH19 : (cm_stride_pre >= (4 * nc_pre ))) (PreH20 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH21 : (cn_stride_pre = 32)) (PreH22 : (cn_aligned nc_pre cn_stride_pre )) (PreH23 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH24 : (a_pre <> 0)) (PreH25 : (w_pre <> 0)) (PreH26 : (c_pre <> 0)) (PreH27 : (params_pre <> 0)) (PreH28 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH29 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH30 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH31 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "address_copy" ) )) # Ptr  |-> address_copy)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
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
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
  &&  “ (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre ) ” 
  &&  “ ((a_pre + ((row_alias (mr_pre) (0)) * a_stride_pre ) ) = (a_pre + ((row_alias (mr_pre) (0)) * a_stride_pre ) )) ” 
  &&  “ ((c_pre + ((row_alias (mr_pre) (0)) * cm_stride_pre ) ) = (c_pre + ((row_alias (mr_pre) (0)) * cm_stride_pre ) )) ” 
  &&  “ ((a_pre + ((row_alias (mr_pre) (1)) * a_stride_pre ) ) = (a_pre + ((row_alias (mr_pre) (1)) * a_stride_pre ) )) ” 
  &&  “ ((c_pre + ((row_alias (mr_pre) (1)) * cm_stride_pre ) ) = (c_pre + ((row_alias (mr_pre) (1)) * cm_stride_pre ) )) ” 
  &&  “ ((a_pre + ((row_alias (mr_pre) (2)) * a_stride_pre ) ) = (a_pre + ((row_alias (mr_pre) (2)) * a_stride_pre ) )) ” 
  &&  “ ((c_pre + ((row_alias (mr_pre) (2)) * cm_stride_pre ) ) = (c_pre + ((row_alias (mr_pre) (2)) * cm_stride_pre ) )) ” 
  &&  “ ((a_pre + ((row_alias (mr_pre) (3)) * a_stride_pre ) ) = (a_pre + ((row_alias (mr_pre) (3)) * a_stride_pre ) )) ” 
  &&  “ ((c_pre + ((row_alias (mr_pre) (3)) * cm_stride_pre ) ) = (c_pre + ((row_alias (mr_pre) (3)) * cm_stride_pre ) )) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (vsl_ok 8 private_vf2 ) ” 
  &&  “ (vsl_ok 16 private_vf4 ) ” 
  &&  “ (cn_aligned nc_pre 32 ) ” 
  &&  “ (rows_disjoint mr_pre nc_pre cm_stride_pre 32 ) ” 
  &&  “ ((row_alias (mr_pre) (3)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (3))) ” 
  &&  “ ((row_alias (mr_pre) (2)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (2))) ” 
  &&  “ ((row_alias (mr_pre) (1)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (1))) ” 
  &&  “ ((row_alias (mr_pre) (0)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (0))) ”
) \/
(
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (address_copy: Z) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (address_copy = params_pre)) (PreH14 : (0 < a_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < c_pre)) (PreH17 : (0 < params_pre)) (PreH18 : (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre )) (PreH19 : (vsl_ok 8 private_vf2 )) (PreH20 : (vsl_ok 16 private_vf4 )) (PreH21 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH22 : (vsl_ok 8 vf2 )) (PreH23 : (vsl_ok 16 vf4 )) (PreH24 : (1 <= mr_pre)) (PreH25 : (mr_pre <= 4)) (PreH26 : (0 < nc_pre)) (PreH27 : (4 <= kc_pre)) (PreH28 : ((kc_pre % ( 4 ) ) = 0)) (PreH29 : (a_stride_pre >= kc_pre)) (PreH30 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH31 : (cm_stride_pre >= (4 * nc_pre ))) (PreH32 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH33 : (cn_stride_pre = 32)) (PreH34 : (cn_aligned nc_pre cn_stride_pre )) (PreH35 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH36 : (a_pre <> 0)) (PreH37 : (w_pre <> 0)) (PreH38 : (c_pre <> 0)) (PreH39 : (params_pre <> 0)) (PreH40 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH41 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH42 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH43 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "address_copy" ) )) # Ptr  |-> address_copy)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "cn_stride" ) )) # UInt64  |-> cn_stride_pre)
  **  (input_rows mr_pre a_pre a_stride_pre (kc_pre ÷ 4 ) A )
  **  (packed_heap w_pre nc_pre (kc_pre ÷ 4 ) W M )
  **  (output_rows mr_pre c_pre cm_stride_pre nc_pre )
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (0 <= (row_alias (mr_pre) (0))) ” 
  &&  “ ((row_alias (mr_pre) (0)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (1))) ” 
  &&  “ ((row_alias (mr_pre) (1)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (2))) ” 
  &&  “ ((row_alias (mr_pre) (2)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (3))) ” 
  &&  “ ((row_alias (mr_pre) (3)) < mr_pre) ”
).

Definition public_rvv_gemm_partial_solve_wit_5_pure_split_goal_1 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (address_copy: Z) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (address_copy = params_pre)) (PreH14 : (0 < a_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < c_pre)) (PreH17 : (0 < params_pre)) (PreH18 : (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre )) (PreH19 : (vsl_ok 8 private_vf2 )) (PreH20 : (vsl_ok 16 private_vf4 )) (PreH21 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH22 : (vsl_ok 8 vf2 )) (PreH23 : (vsl_ok 16 vf4 )) (PreH24 : (1 <= mr_pre)) (PreH25 : (mr_pre <= 4)) (PreH26 : (0 < nc_pre)) (PreH27 : (4 <= kc_pre)) (PreH28 : ((kc_pre % ( 4 ) ) = 0)) (PreH29 : (a_stride_pre >= kc_pre)) (PreH30 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH31 : (cm_stride_pre >= (4 * nc_pre ))) (PreH32 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH33 : (cn_stride_pre = 32)) (PreH34 : (cn_aligned nc_pre cn_stride_pre )) (PreH35 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH36 : (a_pre <> 0)) (PreH37 : (w_pre <> 0)) (PreH38 : (c_pre <> 0)) (PreH39 : (params_pre <> 0)) (PreH40 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH41 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH42 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH43 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "address_copy" ) )) # Ptr  |-> address_copy)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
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

Definition public_rvv_gemm_partial_solve_wit_5_pure_split_goal_2 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (address_copy: Z) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (address_copy = params_pre)) (PreH14 : (0 < a_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < c_pre)) (PreH17 : (0 < params_pre)) (PreH18 : (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre )) (PreH19 : (vsl_ok 8 private_vf2 )) (PreH20 : (vsl_ok 16 private_vf4 )) (PreH21 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH22 : (vsl_ok 8 vf2 )) (PreH23 : (vsl_ok 16 vf4 )) (PreH24 : (1 <= mr_pre)) (PreH25 : (mr_pre <= 4)) (PreH26 : (0 < nc_pre)) (PreH27 : (4 <= kc_pre)) (PreH28 : ((kc_pre % ( 4 ) ) = 0)) (PreH29 : (a_stride_pre >= kc_pre)) (PreH30 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH31 : (cm_stride_pre >= (4 * nc_pre ))) (PreH32 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH33 : (cn_stride_pre = 32)) (PreH34 : (cn_aligned nc_pre cn_stride_pre )) (PreH35 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH36 : (a_pre <> 0)) (PreH37 : (w_pre <> 0)) (PreH38 : (c_pre <> 0)) (PreH39 : (params_pre <> 0)) (PreH40 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH41 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH42 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH43 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "address_copy" ) )) # Ptr  |-> address_copy)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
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

Definition public_rvv_gemm_partial_solve_wit_5_pure_split_goal_3 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (address_copy: Z) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (address_copy = params_pre)) (PreH14 : (0 < a_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < c_pre)) (PreH17 : (0 < params_pre)) (PreH18 : (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre )) (PreH19 : (vsl_ok 8 private_vf2 )) (PreH20 : (vsl_ok 16 private_vf4 )) (PreH21 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH22 : (vsl_ok 8 vf2 )) (PreH23 : (vsl_ok 16 vf4 )) (PreH24 : (1 <= mr_pre)) (PreH25 : (mr_pre <= 4)) (PreH26 : (0 < nc_pre)) (PreH27 : (4 <= kc_pre)) (PreH28 : ((kc_pre % ( 4 ) ) = 0)) (PreH29 : (a_stride_pre >= kc_pre)) (PreH30 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH31 : (cm_stride_pre >= (4 * nc_pre ))) (PreH32 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH33 : (cn_stride_pre = 32)) (PreH34 : (cn_aligned nc_pre cn_stride_pre )) (PreH35 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH36 : (a_pre <> 0)) (PreH37 : (w_pre <> 0)) (PreH38 : (c_pre <> 0)) (PreH39 : (params_pre <> 0)) (PreH40 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH41 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH42 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH43 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "address_copy" ) )) # Ptr  |-> address_copy)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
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

Definition public_rvv_gemm_partial_solve_wit_5_pure_split_goal_4 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (address_copy: Z) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (address_copy = params_pre)) (PreH14 : (0 < a_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < c_pre)) (PreH17 : (0 < params_pre)) (PreH18 : (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre )) (PreH19 : (vsl_ok 8 private_vf2 )) (PreH20 : (vsl_ok 16 private_vf4 )) (PreH21 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH22 : (vsl_ok 8 vf2 )) (PreH23 : (vsl_ok 16 vf4 )) (PreH24 : (1 <= mr_pre)) (PreH25 : (mr_pre <= 4)) (PreH26 : (0 < nc_pre)) (PreH27 : (4 <= kc_pre)) (PreH28 : ((kc_pre % ( 4 ) ) = 0)) (PreH29 : (a_stride_pre >= kc_pre)) (PreH30 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH31 : (cm_stride_pre >= (4 * nc_pre ))) (PreH32 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH33 : (cn_stride_pre = 32)) (PreH34 : (cn_aligned nc_pre cn_stride_pre )) (PreH35 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH36 : (a_pre <> 0)) (PreH37 : (w_pre <> 0)) (PreH38 : (c_pre <> 0)) (PreH39 : (params_pre <> 0)) (PreH40 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH41 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH42 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH43 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "address_copy" ) )) # Ptr  |-> address_copy)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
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

Definition public_rvv_gemm_partial_solve_wit_5_pure_split_goal_5 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (address_copy: Z) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (address_copy = params_pre)) (PreH14 : (0 < a_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < c_pre)) (PreH17 : (0 < params_pre)) (PreH18 : (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre )) (PreH19 : (vsl_ok 8 private_vf2 )) (PreH20 : (vsl_ok 16 private_vf4 )) (PreH21 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH22 : (vsl_ok 8 vf2 )) (PreH23 : (vsl_ok 16 vf4 )) (PreH24 : (1 <= mr_pre)) (PreH25 : (mr_pre <= 4)) (PreH26 : (0 < nc_pre)) (PreH27 : (4 <= kc_pre)) (PreH28 : ((kc_pre % ( 4 ) ) = 0)) (PreH29 : (a_stride_pre >= kc_pre)) (PreH30 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH31 : (cm_stride_pre >= (4 * nc_pre ))) (PreH32 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH33 : (cn_stride_pre = 32)) (PreH34 : (cn_aligned nc_pre cn_stride_pre )) (PreH35 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH36 : (a_pre <> 0)) (PreH37 : (w_pre <> 0)) (PreH38 : (c_pre <> 0)) (PreH39 : (params_pre <> 0)) (PreH40 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH41 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH42 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH43 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "address_copy" ) )) # Ptr  |-> address_copy)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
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

Definition public_rvv_gemm_partial_solve_wit_5_pure_split_goal_6 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (address_copy: Z) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (address_copy = params_pre)) (PreH14 : (0 < a_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < c_pre)) (PreH17 : (0 < params_pre)) (PreH18 : (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre )) (PreH19 : (vsl_ok 8 private_vf2 )) (PreH20 : (vsl_ok 16 private_vf4 )) (PreH21 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH22 : (vsl_ok 8 vf2 )) (PreH23 : (vsl_ok 16 vf4 )) (PreH24 : (1 <= mr_pre)) (PreH25 : (mr_pre <= 4)) (PreH26 : (0 < nc_pre)) (PreH27 : (4 <= kc_pre)) (PreH28 : ((kc_pre % ( 4 ) ) = 0)) (PreH29 : (a_stride_pre >= kc_pre)) (PreH30 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH31 : (cm_stride_pre >= (4 * nc_pre ))) (PreH32 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH33 : (cn_stride_pre = 32)) (PreH34 : (cn_aligned nc_pre cn_stride_pre )) (PreH35 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH36 : (a_pre <> 0)) (PreH37 : (w_pre <> 0)) (PreH38 : (c_pre <> 0)) (PreH39 : (params_pre <> 0)) (PreH40 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH41 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH42 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH43 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "address_copy" ) )) # Ptr  |-> address_copy)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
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

Definition public_rvv_gemm_partial_solve_wit_5_pure_split_goal_7 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (address_copy: Z) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (address_copy = params_pre)) (PreH14 : (0 < a_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < c_pre)) (PreH17 : (0 < params_pre)) (PreH18 : (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre )) (PreH19 : (vsl_ok 8 private_vf2 )) (PreH20 : (vsl_ok 16 private_vf4 )) (PreH21 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH22 : (vsl_ok 8 vf2 )) (PreH23 : (vsl_ok 16 vf4 )) (PreH24 : (1 <= mr_pre)) (PreH25 : (mr_pre <= 4)) (PreH26 : (0 < nc_pre)) (PreH27 : (4 <= kc_pre)) (PreH28 : ((kc_pre % ( 4 ) ) = 0)) (PreH29 : (a_stride_pre >= kc_pre)) (PreH30 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH31 : (cm_stride_pre >= (4 * nc_pre ))) (PreH32 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH33 : (cn_stride_pre = 32)) (PreH34 : (cn_aligned nc_pre cn_stride_pre )) (PreH35 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH36 : (a_pre <> 0)) (PreH37 : (w_pre <> 0)) (PreH38 : (c_pre <> 0)) (PreH39 : (params_pre <> 0)) (PreH40 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH41 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH42 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH43 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "address_copy" ) )) # Ptr  |-> address_copy)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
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

Definition public_rvv_gemm_partial_solve_wit_5_pure_split_goal_8 := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (address_copy: Z) (PreH1 : (cn_stride_pre <= UINT64_MAX)) (PreH2 : (cm_stride_pre <= UINT64_MAX)) (PreH3 : (a_stride_pre <= UINT64_MAX)) (PreH4 : (kc_pre <= UINT64_MAX)) (PreH5 : (nc_pre <= UINT64_MAX)) (PreH6 : (mr_pre <= UINT64_MAX)) (PreH7 : (cn_stride_pre >= 0)) (PreH8 : (cm_stride_pre >= 0)) (PreH9 : (a_stride_pre >= 0)) (PreH10 : (kc_pre >= 0)) (PreH11 : (nc_pre >= 0)) (PreH12 : (mr_pre >= 0)) (PreH13 : (address_copy = params_pre)) (PreH14 : (0 < a_pre)) (PreH15 : (0 < w_pre)) (PreH16 : (0 < c_pre)) (PreH17 : (0 < params_pre)) (PreH18 : (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre )) (PreH19 : (vsl_ok 8 private_vf2 )) (PreH20 : (vsl_ok 16 private_vf4 )) (PreH21 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH22 : (vsl_ok 8 vf2 )) (PreH23 : (vsl_ok 16 vf4 )) (PreH24 : (1 <= mr_pre)) (PreH25 : (mr_pre <= 4)) (PreH26 : (0 < nc_pre)) (PreH27 : (4 <= kc_pre)) (PreH28 : ((kc_pre % ( 4 ) ) = 0)) (PreH29 : (a_stride_pre >= kc_pre)) (PreH30 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH31 : (cm_stride_pre >= (4 * nc_pre ))) (PreH32 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH33 : (cn_stride_pre = 32)) (PreH34 : (cn_aligned nc_pre cn_stride_pre )) (PreH35 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH36 : (a_pre <> 0)) (PreH37 : (w_pre <> 0)) (PreH38 : (c_pre <> 0)) (PreH39 : (params_pre <> 0)) (PreH40 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH41 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH42 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH43 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
  ((( &( "address_copy" ) )) # Ptr  |-> address_copy)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "w" ) )) # Ptr  |-> w_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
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

Definition public_rvv_gemm_partial_solve_wit_5_aux := 
forall (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (hi: fp32) (lo: fp32) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (address_copy: Z) (PreH1 : (address_copy = params_pre)) (PreH2 : (0 < a_pre)) (PreH3 : (0 < w_pre)) (PreH4 : (0 < c_pre)) (PreH5 : (0 < params_pre)) (PreH6 : (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre )) (PreH7 : (vsl_ok 8 private_vf2 )) (PreH8 : (vsl_ok 16 private_vf4 )) (PreH9 : (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi )) (PreH10 : (vsl_ok 8 vf2 )) (PreH11 : (vsl_ok 16 vf4 )) (PreH12 : (1 <= mr_pre)) (PreH13 : (mr_pre <= 4)) (PreH14 : (0 < nc_pre)) (PreH15 : (4 <= kc_pre)) (PreH16 : ((kc_pre % ( 4 ) ) = 0)) (PreH17 : (a_stride_pre >= kc_pre)) (PreH18 : ((a_stride_pre % ( 4 ) ) = 0)) (PreH19 : (cm_stride_pre >= (4 * nc_pre ))) (PreH20 : ((cm_stride_pre % ( 4 ) ) = 0)) (PreH21 : (cn_stride_pre = 32)) (PreH22 : (cn_aligned nc_pre cn_stride_pre )) (PreH23 : (rows_disjoint mr_pre nc_pre cm_stride_pre cn_stride_pre )) (PreH24 : (a_pre <> 0)) (PreH25 : (w_pre <> 0)) (PreH26 : (c_pre <> 0)) (PreH27 : (params_pre <> 0)) (PreH28 : (((a_pre + ((mr_pre - 1 ) * a_stride_pre ) ) + kc_pre ) <= UINT64_MAX)) (PreH29 : (((c_pre + ((mr_pre - 1 ) * cm_stride_pre ) ) + (4 * nc_pre ) ) <= UINT64_MAX)) (PreH30 : ((w_pre + ((32 * ((nc_pre + 7 ) ÷ 8 ) ) * ((kc_pre ÷ 4 ) + 1 ) ) ) <= UINT64_MAX)) (PreH31 : (packed_wf nc_pre (kc_pre ÷ 4 ) W M )) ,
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
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
  &&  “ (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre ) ” 
  &&  “ ((a_pre + ((row_alias (mr_pre) (0)) * a_stride_pre ) ) = (a_pre + ((row_alias (mr_pre) (0)) * a_stride_pre ) )) ” 
  &&  “ ((c_pre + ((row_alias (mr_pre) (0)) * cm_stride_pre ) ) = (c_pre + ((row_alias (mr_pre) (0)) * cm_stride_pre ) )) ” 
  &&  “ ((a_pre + ((row_alias (mr_pre) (1)) * a_stride_pre ) ) = (a_pre + ((row_alias (mr_pre) (1)) * a_stride_pre ) )) ” 
  &&  “ ((c_pre + ((row_alias (mr_pre) (1)) * cm_stride_pre ) ) = (c_pre + ((row_alias (mr_pre) (1)) * cm_stride_pre ) )) ” 
  &&  “ ((a_pre + ((row_alias (mr_pre) (2)) * a_stride_pre ) ) = (a_pre + ((row_alias (mr_pre) (2)) * a_stride_pre ) )) ” 
  &&  “ ((c_pre + ((row_alias (mr_pre) (2)) * cm_stride_pre ) ) = (c_pre + ((row_alias (mr_pre) (2)) * cm_stride_pre ) )) ” 
  &&  “ ((a_pre + ((row_alias (mr_pre) (3)) * a_stride_pre ) ) = (a_pre + ((row_alias (mr_pre) (3)) * a_stride_pre ) )) ” 
  &&  “ ((c_pre + ((row_alias (mr_pre) (3)) * cm_stride_pre ) ) = (c_pre + ((row_alias (mr_pre) (3)) * cm_stride_pre ) )) ” 
  &&  “ (packed_wf nc_pre (kc_pre ÷ 4 ) W M ) ” 
  &&  “ (vsl_ok 8 private_vf2 ) ” 
  &&  “ (vsl_ok 16 private_vf4 ) ” 
  &&  “ (cn_aligned nc_pre 32 ) ” 
  &&  “ (rows_disjoint mr_pre nc_pre cm_stride_pre 32 ) ” 
  &&  “ ((row_alias (mr_pre) (3)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (3))) ” 
  &&  “ ((row_alias (mr_pre) (2)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (2))) ” 
  &&  “ ((row_alias (mr_pre) (1)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (1))) ” 
  &&  “ ((row_alias (mr_pre) (0)) < mr_pre) ” 
  &&  “ (0 <= (row_alias (mr_pre) (0))) ” 
  &&  “ (address_copy = params_pre) ” 
  &&  “ (0 < a_pre) ” 
  &&  “ (0 < w_pre) ” 
  &&  “ (0 < c_pre) ” 
  &&  “ (0 < params_pre) ” 
  &&  “ (probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre ) ” 
  &&  “ (vsl_ok 8 private_vf2 ) ” 
  &&  “ (vsl_ok 16 private_vf4 ) ” 
  &&  “ (problem_nan_free mr_pre nc_pre (kc_pre ÷ 4 ) A W lo hi ) ” 
  &&  “ (vsl_ok 8 vf2 ) ” 
  &&  “ (vsl_ok 16 vf4 ) ” 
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

Definition public_rvv_gemm_partial_solve_wit_5 := public_rvv_gemm_partial_solve_wit_5_pure -> public_rvv_gemm_partial_solve_wit_5_aux.

Module Type VC_Correct.

Include exact_array_Strategy_Correct.
Include neon_array_Strategy_Correct.

Axiom proof_of_observe_pointer_return_wit_1 : observe_pointer_return_wit_1.
Axiom proof_of_public_rvv_gemm_entail_wit_1 : public_rvv_gemm_entail_wit_1.
Axiom proof_of_public_rvv_gemm_return_wit_1 : public_rvv_gemm_return_wit_1.
Axiom proof_of_public_rvv_gemm_partial_solve_wit_1 : public_rvv_gemm_partial_solve_wit_1.
Axiom proof_of_public_rvv_gemm_partial_solve_wit_2 : public_rvv_gemm_partial_solve_wit_2.
Axiom proof_of_public_rvv_gemm_partial_solve_wit_3 : public_rvv_gemm_partial_solve_wit_3.
Axiom proof_of_public_rvv_gemm_partial_solve_wit_4 : public_rvv_gemm_partial_solve_wit_4.
Axiom proof_of_public_rvv_gemm_partial_solve_wit_5_pure : public_rvv_gemm_partial_solve_wit_5_pure.
Axiom proof_of_public_rvv_gemm_partial_solve_wit_5 : public_rvv_gemm_partial_solve_wit_5.

End VC_Correct.
