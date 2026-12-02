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
Require Import C03Gemm.KernelSpec C03Conditions.Conditions VektoRvv.RvvModel.
Require Import NeonLib.NeonLib.
Require Import C03Gemm.OutputState.
Require Import NeonLib.NeonLib.
Require Import C03Gemm.ProbeGeometry C03Gemm.OutputFinish C03Gemm.Progress RvvVector RvvOriginalVector C03Conditions.Conditions.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.

(*----- Function gemm_unroll_probe -----*)

Definition gemm_unroll_probe_entail_wit_1 := 
forall (c3_pre: Z) (c2_pre: Z) (c1_pre: Z) (c0_pre: Z) (w1_pre: Z) (w0_pre: Z) (ak3_pre: Z) (ak2_pre: Z) (ak1_pre: Z) (ak0_pre: Z) (a3_pre: Z) (a2_pre: Z) (a1_pre: Z) (a0_pre: Z) (k_pre: Z) (vl_pre: Z) (tile_stride_pre: Z) (kc_elements_pre: Z) (max_v_pre: fp32) (min_v_pre: fp32) (params_pre: Z) (cn_stride_pre: Z) (cm_stride_pre: Z) (c_pre: Z) (w_pre: Z) (a_stride_pre: Z) (a_pre: Z) (kc_pre: Z) (nc_pre: Z) (mr_pre: Z) (CUT_NC: Z) (CB3: Z) (AB3: Z) (CB2: Z) (AB2: Z) (CB1: Z) (AB1: Z) (CB0: Z) (AB0: Z) (BP0: Z) (BC0: Z) (BW0: Z) (BA0: Z) (SC0: Z) (SA0: Z) (KC0: Z) (N0: Z) (MR0: Z) (hi: fp32) (lo: fp32) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (V0_0_2: (@list Z)) (V0_1_2: (@list Z)) (V1_0_2: (@list Z)) (V1_1_2: (@list Z)) (V2_0_2: (@list Z)) (V2_1_2: (@list Z)) (V3_0_2: (@list Z)) (V3_1_2: (@list Z)) (PreH1 : (nc_pre = CUT_NC)) (PreH2 : (k_pre >= 16)) (PreH3 : (mr_pre = MR0)) (PreH4 : (kc_pre = KC0)) (PreH5 : (a_stride_pre = SA0)) (PreH6 : (cm_stride_pre = SC0)) (PreH7 : (a_pre = BA0)) (PreH8 : (c_pre = BC0)) (PreH9 : (params_pre = BP0)) (PreH10 : (1 <= MR0)) (PreH11 : (MR0 <= 4)) (PreH12 : (0 < N0)) (PreH13 : (4 <= KC0)) (PreH14 : ((KC0 % ( 4 ) ) = 0)) (PreH15 : (mr_pre = MR0)) (PreH16 : (kc_pre = KC0)) (PreH17 : (a_pre = BA0)) (PreH18 : (c_pre = BC0)) (PreH19 : (params_pre = BP0)) (PreH20 : (a_stride_pre = SA0)) (PreH21 : (cm_stride_pre = SC0)) (PreH22 : (cn_stride_pre = 32)) (PreH23 : (SA0 >= KC0)) (PreH24 : ((SA0 % ( 4 ) ) = 0)) (PreH25 : (SC0 >= (4 * N0 ))) (PreH26 : ((SC0 % ( 4 ) ) = 0)) (PreH27 : (0 < BA0)) (PreH28 : (0 < BW0)) (PreH29 : (0 < BC0)) (PreH30 : (0 < BP0)) (PreH31 : (problem_nan_free MR0 N0 (KC0 ÷ 4 ) A W lo hi )) (PreH32 : (probe_geometry MR0 N0 KC0 SA0 SC0 BA0 BW0 BC0 BP0 )) (PreH33 : (AB0 = (BA0 + ((row_alias (MR0) (0)) * SA0 ) ))) (PreH34 : (CB0 = (BC0 + ((row_alias (MR0) (0)) * SC0 ) ))) (PreH35 : (0 <= (row_alias (MR0) (0)))) (PreH36 : ((row_alias (MR0) (0)) < MR0)) (PreH37 : (AB1 = (BA0 + ((row_alias (MR0) (1)) * SA0 ) ))) (PreH38 : (CB1 = (BC0 + ((row_alias (MR0) (1)) * SC0 ) ))) (PreH39 : (0 <= (row_alias (MR0) (1)))) (PreH40 : ((row_alias (MR0) (1)) < MR0)) (PreH41 : (AB2 = (BA0 + ((row_alias (MR0) (2)) * SA0 ) ))) (PreH42 : (CB2 = (BC0 + ((row_alias (MR0) (2)) * SC0 ) ))) (PreH43 : (0 <= (row_alias (MR0) (2)))) (PreH44 : ((row_alias (MR0) (2)) < MR0)) (PreH45 : (AB3 = (BA0 + ((row_alias (MR0) (3)) * SA0 ) ))) (PreH46 : (CB3 = (BC0 + ((row_alias (MR0) (3)) * SC0 ) ))) (PreH47 : (0 <= (row_alias (MR0) (3)))) (PreH48 : ((row_alias (MR0) (3)) < MR0)) (PreH49 : (packed_wf N0 (KC0 ÷ 4 ) W M )) (PreH50 : (vsl_ok 32 vf2 )) (PreH51 : (vsl_ok 64 vf4 )) (PreH52 : (cn_aligned N0 32 )) (PreH53 : (rows_disjoint MR0 N0 SC0 32 )) (PreH54 : (MR0 = 4)) (PreH55 : (fp32_eq min_v_pre lo)) (PreH56 : (fp32_eq max_v_pre hi)) (PreH57 : ((bits32 (min_v_pre)) = (bits32 (lo)))) (PreH58 : ((bits32 (max_v_pre)) = (bits32 (hi)))) (PreH59 : (kc_elements_pre = (KC0 ÷ 4 ))) (PreH60 : (tile_stride_pre = (8 + (8 * (KC0 ÷ 4 ) ) ))) (PreH61 : (a0_pre = (BA0 + (0 * SA0 ) ))) (PreH62 : (a1_pre = (BA0 + (1 * SA0 ) ))) (PreH63 : (a2_pre = (BA0 + (2 * SA0 ) ))) (PreH64 : (a3_pre = (BA0 + (3 * SA0 ) ))) (PreH65 : (0 < nc_pre)) (PreH66 : (nc_pre <= N0)) (PreH67 : (0 <= k_pre)) (PreH68 : (k_pre <= KC0)) (PreH69 : ((k_pre % ( 4 ) ) = 0)) (PreH70 : (vl_pre = 8)) (PreH71 : (16 <= nc_pre)) (PreH72 : (((N0 - nc_pre ) % ( 16 ) ) = 0)) (PreH73 : (c0_pre = ((BC0 + (0 * SC0 ) ) + (4 * (N0 - nc_pre ) ) ))) (PreH74 : (c1_pre = ((BC0 + (1 * SC0 ) ) + (4 * (N0 - nc_pre ) ) ))) (PreH75 : (c2_pre = ((BC0 + (2 * SC0 ) ) + (4 * (N0 - nc_pre ) ) ))) (PreH76 : (c3_pre = ((BC0 + (3 * SC0 ) ) + (4 * (N0 - nc_pre ) ) ))) (PreH77 : (ak0_pre = (((BA0 + (0 * SA0 ) ) + KC0 ) - k_pre ))) (PreH78 : (ak1_pre = (((BA0 + (1 * SA0 ) ) + KC0 ) - k_pre ))) (PreH79 : (ak2_pre = (((BA0 + (2 * SA0 ) ) + KC0 ) - k_pre ))) (PreH80 : (ak3_pre = (((BA0 + (3 * SA0 ) ) + KC0 ) - k_pre ))) (PreH81 : (w_pre = (BW0 + ((32 * ((KC0 ÷ 4 ) + 1 ) ) * ((N0 - nc_pre ) ÷ 8 ) ) ))) (PreH82 : (w0_pre = (BW0 + (32 * ((((((N0 - nc_pre ) ÷ 8 ) + 0 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k_pre ) ÷ 4 ) ) ) ))) (PreH83 : (w1_pre = (BW0 + (32 * ((((((N0 - nc_pre ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k_pre ) ÷ 4 ) ) ) ))) (PreH84 : (rvv_acc_vec vl_pre N0 (KC0 ÷ 4 ) ((KC0 - k_pre ) ÷ 4 ) ((N0 - nc_pre ) + 0 ) (Znth (0) (A) ((@nil fp32))) W V0_0_2 )) (PreH85 : (rvv_acc_vec vl_pre N0 (KC0 ÷ 4 ) ((KC0 - k_pre ) ÷ 4 ) ((N0 - nc_pre ) + 8 ) (Znth (0) (A) ((@nil fp32))) W V0_1_2 )) (PreH86 : (rvv_acc_vec vl_pre N0 (KC0 ÷ 4 ) ((KC0 - k_pre ) ÷ 4 ) ((N0 - nc_pre ) + 0 ) (Znth (1) (A) ((@nil fp32))) W V1_0_2 )) (PreH87 : (rvv_acc_vec vl_pre N0 (KC0 ÷ 4 ) ((KC0 - k_pre ) ÷ 4 ) ((N0 - nc_pre ) + 8 ) (Znth (1) (A) ((@nil fp32))) W V1_1_2 )) (PreH88 : (rvv_acc_vec vl_pre N0 (KC0 ÷ 4 ) ((KC0 - k_pre ) ÷ 4 ) ((N0 - nc_pre ) + 0 ) (Znth (2) (A) ((@nil fp32))) W V2_0_2 )) (PreH89 : (rvv_acc_vec vl_pre N0 (KC0 ÷ 4 ) ((KC0 - k_pre ) ÷ 4 ) ((N0 - nc_pre ) + 8 ) (Znth (2) (A) ((@nil fp32))) W V2_1_2 )) (PreH90 : (rvv_acc_vec vl_pre N0 (KC0 ÷ 4 ) ((KC0 - k_pre ) ÷ 4 ) ((N0 - nc_pre ) + 0 ) (Znth (3) (A) ((@nil fp32))) W V3_0_2 )) (PreH91 : (rvv_acc_vec vl_pre N0 (KC0 ÷ 4 ) ((KC0 - k_pre ) ÷ 4 ) ((N0 - nc_pre ) + 8 ) (Znth (3) (A) ((@nil fp32))) W V3_1_2 )) ,
  ((( &( "mr" ) )) # UInt64  |-> mr_pre)
  **  ((( &( "nc" ) )) # UInt64  |-> nc_pre)
  **  ((( &( "kc" ) )) # UInt64  |-> kc_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "a_stride" ) )) # UInt64  |-> a_stride_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> cm_stride_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  ((( &( "min_v" ) )) # Float  |-> min_v_pre)
  **  ((( &( "max_v" ) )) # Float  |-> max_v_pre)
  **  (input_rows MR0 BA0 SA0 (KC0 ÷ 4 ) A )
  **  (packed_heap BW0 N0 (KC0 ÷ 4 ) W M )
  **  ((&((BP0)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((BP0)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (out_state MR0 BC0 SC0 N0 (KC0 ÷ 4 ) A W lo hi (uniform ((N0 - nc_pre ))) )
  **  (UIntArray.full &(( &( "vacc00" ) )->ₛ "s") 32 V0_0_2 )
  **  (UIntArray.full &(( &( "vacc01" ) )->ₛ "s") 32 V0_1_2 )
  **  (UIntArray.full &(( &( "vacc10" ) )->ₛ "s") 32 V1_0_2 )
  **  (UIntArray.full &(( &( "vacc11" ) )->ₛ "s") 32 V1_1_2 )
  **  (UIntArray.full &(( &( "vacc20" ) )->ₛ "s") 32 V2_0_2 )
  **  (UIntArray.full &(( &( "vacc21" ) )->ₛ "s") 32 V2_1_2 )
  **  (UIntArray.full &(( &( "vacc30" ) )->ₛ "s") 32 V3_0_2 )
  **  (UIntArray.full &(( &( "vacc31" ) )->ₛ "s") 32 V3_1_2 )
|--
  EX (V3_1: (@list Z))  (V3_0: (@list Z))  (V2_1: (@list Z))  (V2_0: (@list Z))  (V1_1: (@list Z))  (V1_0: (@list Z))  (V0_1: (@list Z))  (V0_0: (@list Z)) ,
  “ (k_pre >= 16) ” 
  &&  “ (1 <= MR0) ” 
  &&  “ (MR0 <= 4) ” 
  &&  “ (0 < N0) ” 
  &&  “ (4 <= KC0) ” 
  &&  “ ((KC0 % ( 4 ) ) = 0) ” 
  &&  “ (cn_stride_pre = 32) ” 
  &&  “ (SA0 >= KC0) ” 
  &&  “ ((SA0 % ( 4 ) ) = 0) ” 
  &&  “ (SC0 >= (4 * N0 )) ” 
  &&  “ ((SC0 % ( 4 ) ) = 0) ” 
  &&  “ (0 < BA0) ” 
  &&  “ (0 < BW0) ” 
  &&  “ (0 < BC0) ” 
  &&  “ (0 < BP0) ” 
  &&  “ (problem_nan_free MR0 N0 (KC0 ÷ 4 ) A W lo hi ) ” 
  &&  “ (probe_geometry MR0 N0 KC0 SA0 SC0 BA0 BW0 BC0 BP0 ) ” 
  &&  “ (AB0 = (BA0 + ((row_alias (MR0) (0)) * SA0 ) )) ” 
  &&  “ (CB0 = (BC0 + ((row_alias (MR0) (0)) * SC0 ) )) ” 
  &&  “ (0 <= (row_alias (MR0) (0))) ” 
  &&  “ ((row_alias (MR0) (0)) < MR0) ” 
  &&  “ (AB1 = (BA0 + ((row_alias (MR0) (1)) * SA0 ) )) ” 
  &&  “ (CB1 = (BC0 + ((row_alias (MR0) (1)) * SC0 ) )) ” 
  &&  “ (0 <= (row_alias (MR0) (1))) ” 
  &&  “ ((row_alias (MR0) (1)) < MR0) ” 
  &&  “ (AB2 = (BA0 + ((row_alias (MR0) (2)) * SA0 ) )) ” 
  &&  “ (CB2 = (BC0 + ((row_alias (MR0) (2)) * SC0 ) )) ” 
  &&  “ (0 <= (row_alias (MR0) (2))) ” 
  &&  “ ((row_alias (MR0) (2)) < MR0) ” 
  &&  “ (AB3 = (BA0 + ((row_alias (MR0) (3)) * SA0 ) )) ” 
  &&  “ (CB3 = (BC0 + ((row_alias (MR0) (3)) * SC0 ) )) ” 
  &&  “ (0 <= (row_alias (MR0) (3))) ” 
  &&  “ ((row_alias (MR0) (3)) < MR0) ” 
  &&  “ (packed_wf N0 (KC0 ÷ 4 ) W M ) ” 
  &&  “ (vsl_ok 32 vf2 ) ” 
  &&  “ (vsl_ok 64 vf4 ) ” 
  &&  “ (cn_aligned N0 32 ) ” 
  &&  “ (rows_disjoint MR0 N0 SC0 32 ) ” 
  &&  “ (MR0 = 4) ” 
  &&  “ (kc_elements_pre = (KC0 ÷ 4 )) ” 
  &&  “ (tile_stride_pre = (8 + (8 * (KC0 ÷ 4 ) ) )) ” 
  &&  “ (a0_pre = (BA0 + (0 * SA0 ) )) ” 
  &&  “ (a1_pre = (BA0 + (1 * SA0 ) )) ” 
  &&  “ (a2_pre = (BA0 + (2 * SA0 ) )) ” 
  &&  “ (a3_pre = (BA0 + (3 * SA0 ) )) ” 
  &&  “ (0 < CUT_NC) ” 
  &&  “ (CUT_NC <= N0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= KC0) ” 
  &&  “ ((k_pre % ( 4 ) ) = 0) ” 
  &&  “ (vl_pre = 8) ” 
  &&  “ (16 <= CUT_NC) ” 
  &&  “ (((N0 - CUT_NC ) % ( 16 ) ) = 0) ” 
  &&  “ (c0_pre = ((BC0 + (0 * SC0 ) ) + (4 * (N0 - CUT_NC ) ) )) ” 
  &&  “ (c1_pre = ((BC0 + (1 * SC0 ) ) + (4 * (N0 - CUT_NC ) ) )) ” 
  &&  “ (c2_pre = ((BC0 + (2 * SC0 ) ) + (4 * (N0 - CUT_NC ) ) )) ” 
  &&  “ (c3_pre = ((BC0 + (3 * SC0 ) ) + (4 * (N0 - CUT_NC ) ) )) ” 
  &&  “ (ak0_pre = (((BA0 + (0 * SA0 ) ) + KC0 ) - k_pre )) ” 
  &&  “ (ak1_pre = (((BA0 + (1 * SA0 ) ) + KC0 ) - k_pre )) ” 
  &&  “ (ak2_pre = (((BA0 + (2 * SA0 ) ) + KC0 ) - k_pre )) ” 
  &&  “ (ak3_pre = (((BA0 + (3 * SA0 ) ) + KC0 ) - k_pre )) ” 
  &&  “ (w_pre = (BW0 + ((32 * ((KC0 ÷ 4 ) + 1 ) ) * ((N0 - CUT_NC ) ÷ 8 ) ) )) ” 
  &&  “ (w0_pre = (BW0 + (32 * ((((((N0 - CUT_NC ) ÷ 8 ) + 0 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k_pre ) ÷ 4 ) ) ) )) ” 
  &&  “ (w1_pre = (BW0 + (32 * ((((((N0 - CUT_NC ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k_pre ) ÷ 4 ) ) ) )) ” 
  &&  “ (rvv_acc_vec vl_pre N0 (KC0 ÷ 4 ) ((KC0 - k_pre ) ÷ 4 ) ((N0 - CUT_NC ) + 0 ) (Znth (0) (A) ((@nil fp32))) W V0_0 ) ” 
  &&  “ (rvv_acc_vec vl_pre N0 (KC0 ÷ 4 ) ((KC0 - k_pre ) ÷ 4 ) ((N0 - CUT_NC ) + 8 ) (Znth (0) (A) ((@nil fp32))) W V0_1 ) ” 
  &&  “ (rvv_acc_vec vl_pre N0 (KC0 ÷ 4 ) ((KC0 - k_pre ) ÷ 4 ) ((N0 - CUT_NC ) + 0 ) (Znth (1) (A) ((@nil fp32))) W V1_0 ) ” 
  &&  “ (rvv_acc_vec vl_pre N0 (KC0 ÷ 4 ) ((KC0 - k_pre ) ÷ 4 ) ((N0 - CUT_NC ) + 8 ) (Znth (1) (A) ((@nil fp32))) W V1_1 ) ” 
  &&  “ (rvv_acc_vec vl_pre N0 (KC0 ÷ 4 ) ((KC0 - k_pre ) ÷ 4 ) ((N0 - CUT_NC ) + 0 ) (Znth (2) (A) ((@nil fp32))) W V2_0 ) ” 
  &&  “ (rvv_acc_vec vl_pre N0 (KC0 ÷ 4 ) ((KC0 - k_pre ) ÷ 4 ) ((N0 - CUT_NC ) + 8 ) (Znth (2) (A) ((@nil fp32))) W V2_1 ) ” 
  &&  “ (rvv_acc_vec vl_pre N0 (KC0 ÷ 4 ) ((KC0 - k_pre ) ÷ 4 ) ((N0 - CUT_NC ) + 0 ) (Znth (3) (A) ((@nil fp32))) W V3_0 ) ” 
  &&  “ (rvv_acc_vec vl_pre N0 (KC0 ÷ 4 ) ((KC0 - k_pre ) ÷ 4 ) ((N0 - CUT_NC ) + 8 ) (Znth (3) (A) ((@nil fp32))) W V3_1 ) ”
  &&  ((( &( "nc" ) )) # UInt64  |-> CUT_NC)
  **  ((( &( "mr" ) )) # UInt64  |-> MR0)
  **  ((( &( "kc" ) )) # UInt64  |-> KC0)
  **  ((( &( "a_stride" ) )) # UInt64  |-> SA0)
  **  ((( &( "cm_stride" ) )) # UInt64  |-> SC0)
  **  ((( &( "a" ) )) # Ptr  |-> BA0)
  **  ((( &( "c" ) )) # Ptr  |-> BC0)
  **  ((( &( "params" ) )) # Ptr  |-> BP0)
  **  ((( &( "min_v" ) )) # Float  |-> lo)
  **  ((( &( "max_v" ) )) # Float  |-> hi)
  **  (input_rows MR0 BA0 SA0 (KC0 ÷ 4 ) A )
  **  (packed_heap BW0 N0 (KC0 ÷ 4 ) W M )
  **  ((&((BP0)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((BP0)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (out_state MR0 BC0 SC0 N0 (KC0 ÷ 4 ) A W lo hi (uniform ((N0 - CUT_NC ))) )
  **  (UIntArray.full &(( &( "vacc00" ) )->ₛ "s") 32 V0_0 )
  **  (UIntArray.full &(( &( "vacc01" ) )->ₛ "s") 32 V0_1 )
  **  (UIntArray.full &(( &( "vacc10" ) )->ₛ "s") 32 V1_0 )
  **  (UIntArray.full &(( &( "vacc11" ) )->ₛ "s") 32 V1_1 )
  **  (UIntArray.full &(( &( "vacc20" ) )->ₛ "s") 32 V2_0 )
  **  (UIntArray.full &(( &( "vacc21" ) )->ₛ "s") 32 V2_1 )
  **  (UIntArray.full &(( &( "vacc30" ) )->ₛ "s") 32 V3_0 )
  **  (UIntArray.full &(( &( "vacc31" ) )->ₛ "s") 32 V3_1 )
.

Definition gemm_unroll_probe_return_wit_1 := 
forall (CUT_NC: Z) (CB3: Z) (AB3: Z) (CB2: Z) (AB2: Z) (CB1: Z) (AB1: Z) (CB0: Z) (AB0: Z) (BP0: Z) (BC0: Z) (BW0: Z) (BA0: Z) (SC0: Z) (SA0: Z) (KC0: Z) (N0: Z) (MR0: Z) (hi: fp32) (lo: fp32) (vf4: (Z -> Z)) (vf2: (Z -> Z)) (M: (@list Z)) (W: (@list fp32)) (A: (@list (@list fp32))) (V0_0: (@list Z)) (V0_1: (@list Z)) (V1_0: (@list Z)) (V1_1: (@list Z)) (V2_0: (@list Z)) (V2_1: (@list Z)) (V3_0: (@list Z)) (V3_1: (@list Z)) (k: Z) (cn_stride: Z) (kc_elements: Z) (tile_stride: Z) (a0: Z) (a1: Z) (a2: Z) (a3: Z) (vl: Z) (c0: Z) (c1: Z) (c2: Z) (c3: Z) (ak0: Z) (ak1: Z) (ak2: Z) (ak3: Z) (w: Z) (w0: Z) (w1: Z) (PreH1 : (k >= 16)) (PreH2 : (1 <= MR0)) (PreH3 : (MR0 <= 4)) (PreH4 : (0 < N0)) (PreH5 : (4 <= KC0)) (PreH6 : ((KC0 % ( 4 ) ) = 0)) (PreH7 : (cn_stride = 32)) (PreH8 : (SA0 >= KC0)) (PreH9 : ((SA0 % ( 4 ) ) = 0)) (PreH10 : (SC0 >= (4 * N0 ))) (PreH11 : ((SC0 % ( 4 ) ) = 0)) (PreH12 : (0 < BA0)) (PreH13 : (0 < BW0)) (PreH14 : (0 < BC0)) (PreH15 : (0 < BP0)) (PreH16 : (problem_nan_free MR0 N0 (KC0 ÷ 4 ) A W lo hi )) (PreH17 : (probe_geometry MR0 N0 KC0 SA0 SC0 BA0 BW0 BC0 BP0 )) (PreH18 : (AB0 = (BA0 + ((row_alias (MR0) (0)) * SA0 ) ))) (PreH19 : (CB0 = (BC0 + ((row_alias (MR0) (0)) * SC0 ) ))) (PreH20 : (0 <= (row_alias (MR0) (0)))) (PreH21 : ((row_alias (MR0) (0)) < MR0)) (PreH22 : (AB1 = (BA0 + ((row_alias (MR0) (1)) * SA0 ) ))) (PreH23 : (CB1 = (BC0 + ((row_alias (MR0) (1)) * SC0 ) ))) (PreH24 : (0 <= (row_alias (MR0) (1)))) (PreH25 : ((row_alias (MR0) (1)) < MR0)) (PreH26 : (AB2 = (BA0 + ((row_alias (MR0) (2)) * SA0 ) ))) (PreH27 : (CB2 = (BC0 + ((row_alias (MR0) (2)) * SC0 ) ))) (PreH28 : (0 <= (row_alias (MR0) (2)))) (PreH29 : ((row_alias (MR0) (2)) < MR0)) (PreH30 : (AB3 = (BA0 + ((row_alias (MR0) (3)) * SA0 ) ))) (PreH31 : (CB3 = (BC0 + ((row_alias (MR0) (3)) * SC0 ) ))) (PreH32 : (0 <= (row_alias (MR0) (3)))) (PreH33 : ((row_alias (MR0) (3)) < MR0)) (PreH34 : (packed_wf N0 (KC0 ÷ 4 ) W M )) (PreH35 : (vsl_ok 32 vf2 )) (PreH36 : (vsl_ok 64 vf4 )) (PreH37 : (cn_aligned N0 32 )) (PreH38 : (rows_disjoint MR0 N0 SC0 32 )) (PreH39 : (MR0 = 4)) (PreH40 : (kc_elements = (KC0 ÷ 4 ))) (PreH41 : (tile_stride = (8 + (8 * (KC0 ÷ 4 ) ) ))) (PreH42 : (a0 = (BA0 + (0 * SA0 ) ))) (PreH43 : (a1 = (BA0 + (1 * SA0 ) ))) (PreH44 : (a2 = (BA0 + (2 * SA0 ) ))) (PreH45 : (a3 = (BA0 + (3 * SA0 ) ))) (PreH46 : (0 < CUT_NC)) (PreH47 : (CUT_NC <= N0)) (PreH48 : (0 <= k)) (PreH49 : (k <= KC0)) (PreH50 : ((k % ( 4 ) ) = 0)) (PreH51 : (vl = 8)) (PreH52 : (16 <= CUT_NC)) (PreH53 : (((N0 - CUT_NC ) % ( 16 ) ) = 0)) (PreH54 : (c0 = ((BC0 + (0 * SC0 ) ) + (4 * (N0 - CUT_NC ) ) ))) (PreH55 : (c1 = ((BC0 + (1 * SC0 ) ) + (4 * (N0 - CUT_NC ) ) ))) (PreH56 : (c2 = ((BC0 + (2 * SC0 ) ) + (4 * (N0 - CUT_NC ) ) ))) (PreH57 : (c3 = ((BC0 + (3 * SC0 ) ) + (4 * (N0 - CUT_NC ) ) ))) (PreH58 : (ak0 = (((BA0 + (0 * SA0 ) ) + KC0 ) - k ))) (PreH59 : (ak1 = (((BA0 + (1 * SA0 ) ) + KC0 ) - k ))) (PreH60 : (ak2 = (((BA0 + (2 * SA0 ) ) + KC0 ) - k ))) (PreH61 : (ak3 = (((BA0 + (3 * SA0 ) ) + KC0 ) - k ))) (PreH62 : (w = (BW0 + ((32 * ((KC0 ÷ 4 ) + 1 ) ) * ((N0 - CUT_NC ) ÷ 8 ) ) ))) (PreH63 : (w0 = (BW0 + (32 * ((((((N0 - CUT_NC ) ÷ 8 ) + 0 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) ) ))) (PreH64 : (w1 = (BW0 + (32 * ((((((N0 - CUT_NC ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) ) ))) (PreH65 : (rvv_acc_vec vl N0 (KC0 ÷ 4 ) ((KC0 - k ) ÷ 4 ) ((N0 - CUT_NC ) + 0 ) (Znth (0) (A) ((@nil fp32))) W V0_0 )) (PreH66 : (rvv_acc_vec vl N0 (KC0 ÷ 4 ) ((KC0 - k ) ÷ 4 ) ((N0 - CUT_NC ) + 8 ) (Znth (0) (A) ((@nil fp32))) W V0_1 )) (PreH67 : (rvv_acc_vec vl N0 (KC0 ÷ 4 ) ((KC0 - k ) ÷ 4 ) ((N0 - CUT_NC ) + 0 ) (Znth (1) (A) ((@nil fp32))) W V1_0 )) (PreH68 : (rvv_acc_vec vl N0 (KC0 ÷ 4 ) ((KC0 - k ) ÷ 4 ) ((N0 - CUT_NC ) + 8 ) (Znth (1) (A) ((@nil fp32))) W V1_1 )) (PreH69 : (rvv_acc_vec vl N0 (KC0 ÷ 4 ) ((KC0 - k ) ÷ 4 ) ((N0 - CUT_NC ) + 0 ) (Znth (2) (A) ((@nil fp32))) W V2_0 )) (PreH70 : (rvv_acc_vec vl N0 (KC0 ÷ 4 ) ((KC0 - k ) ÷ 4 ) ((N0 - CUT_NC ) + 8 ) (Znth (2) (A) ((@nil fp32))) W V2_1 )) (PreH71 : (rvv_acc_vec vl N0 (KC0 ÷ 4 ) ((KC0 - k ) ÷ 4 ) ((N0 - CUT_NC ) + 0 ) (Znth (3) (A) ((@nil fp32))) W V3_0 )) (PreH72 : (rvv_acc_vec vl N0 (KC0 ÷ 4 ) ((KC0 - k ) ÷ 4 ) ((N0 - CUT_NC ) + 8 ) (Znth (3) (A) ((@nil fp32))) W V3_1 )) ,
  (input_rows MR0 BA0 SA0 (KC0 ÷ 4 ) A )
  **  (packed_heap BW0 N0 (KC0 ÷ 4 ) W M )
  **  ((&((BP0)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((BP0)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (out_state MR0 BC0 SC0 N0 (KC0 ÷ 4 ) A W lo hi (uniform ((N0 - CUT_NC ))) )
|--
  (input_rows MR0 BA0 SA0 (KC0 ÷ 4 ) A )
  **  (packed_heap BW0 N0 (KC0 ÷ 4 ) W M )
  **  ((&((BP0)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((BP0)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  (out_state MR0 BC0 SC0 N0 (KC0 ÷ 4 ) A W lo hi (uniform ((N0 - CUT_NC ))) )
.

Module Type VC_Correct.

Include exact_array_Strategy_Correct.
Include neon_array_Strategy_Correct.

Axiom proof_of_gemm_unroll_probe_entail_wit_1 : gemm_unroll_probe_entail_wit_1.
Axiom proof_of_gemm_unroll_probe_return_wit_1 : gemm_unroll_probe_return_wit_1.

End VC_Correct.
