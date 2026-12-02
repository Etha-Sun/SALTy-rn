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
Require Import RmaxF32.LaneBase.
Require Import RmaxF32.Core.
Require Import X86Lanes.AvxLists.
Require Import RmaxAvx.Lanes.
Require Import RmaxAvx.Model.
Local Open Scope sac.
From RmaxAvx Require Import rmax_array_strategy_goal.
From RmaxAvx Require Import rmax_array_strategy_proof.

(*----- Function xnn_max_f32 -----*)

Definition xnn_max_f32_return_wit_1 := 
forall (qcpp_b_pre: Z) (qcpp_a_pre: Z) (qcp_r_pre: Z) (Y: (@list Z)) (X: (@list Z)) ,
  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 X )
  **  (UIntArray.full &((qcpp_b_pre)  # "__m256" ->ₛ "s") 8 Y )
  **  (UIntArray.full &((qcp_r_pre)  # "__m256" ->ₛ "s") 8 (avx_max256_list (X) (Y)) )
|--
  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 X )
  **  (UIntArray.full &((qcpp_b_pre)  # "__m256" ->ₛ "s") 8 Y )
  **  (UIntArray.full &((qcp_r_pre)  # "__m256" ->ₛ "s") 8 (avx_max256_list (X) (Y)) )
.

Definition xnn_max_f32_partial_solve_wit_1 := 
forall (qcpp_b_pre: Z) (qcpp_a_pre: Z) (qcp_r_pre: Z) (Y: (@list Z)) (X: (@list Z)) ,
  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 X )
  **  (UIntArray.full &((qcpp_b_pre)  # "__m256" ->ₛ "s") 8 Y )
  **  (UIntArray.undef_full &((qcp_r_pre)  # "__m256" ->ₛ "s") 8 )
|--
  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 X )
  **  (UIntArray.full &((qcpp_b_pre)  # "__m256" ->ₛ "s") 8 Y )
  **  (UIntArray.undef_full &((qcp_r_pre)  # "__m256" ->ₛ "s") 8 )
.

(*----- Function xnn_reduce_max_f32 -----*)

Definition xnn_reduce_max_f32_safety_wit_1 := 
forall (qcpp_a_pre: Z) (V: (@list Z)) (PreH1 : ((Zlength (V)) = 8)) ,
  (UndefStructPred__m128 ( &( "qcpv_h2" ) ) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
  **  ((( &( "qcpp_a" ) )) # Ptr  |-> qcpp_a_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition xnn_reduce_max_f32_return_wit_1 := 
(
forall (qcpp_a_pre: Z) (V: (@list Z)) (retval: fp32) (PreH1 : ((bits32 (retval)) = (avx_cvtss_bits ((avx_max_ss_list ((avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))))))) ((avx_movehdup_list ((avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))))))))))))) (PreH2 : ((Zlength (V)) = 8)) ,
  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ ((bits32 (retval)) = (avx_reduce_list (V))) ”
  &&  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
) \/
(
forall (V: (@list Z)) (retval: fp32) (PreH1 : ((bits32 (retval)) = (avx_cvtss_bits ((avx_max_ss_list ((avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))))))) ((avx_movehdup_list ((avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))))))))))))) (PreH2 : ((Zlength (V)) = 8)) ,
  TT && emp 
|--
  “ ((bits32 (retval)) = (avx_reduce_list (V))) ”
  &&  emp
).

Definition xnn_reduce_max_f32_return_wit_1_split_goal_1 := 
forall (V: (@list Z)) (retval: fp32) (PreH1 : ((bits32 (retval)) = (avx_cvtss_bits ((avx_max_ss_list ((avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))))))) ((avx_movehdup_list ((avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))))))))))))) (PreH2 : ((Zlength (V)) = 8)) ,
  ((bits32 (retval)) = (avx_reduce_list (V)))
.

Definition xnn_reduce_max_f32_partial_solve_wit_1 := 
forall (qcpp_a_pre: Z) (V: (@list Z)) (PreH1 : ((Zlength (V)) = 8)) ,
  (UndefStructPred__m128 ( &( "qcpv_h1" ) ) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ ((Zlength (V)) = 8) ”
  &&  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
  **  (UIntArray.undef_full &(( &( "qcpv_h1" ) )->ₛ "s") 4 )
.

Definition xnn_reduce_max_f32_partial_solve_wit_2_pure := 
forall (qcpp_a_pre: Z) (V: (@list Z)) (PreH1 : ((Zlength (V)) = 8)) ,
  (UndefStructPred__m128 ( &( "qcpv_h2" ) ) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
  **  ((( &( "qcpp_a" ) )) # Ptr  |-> qcpp_a_pre)
|--
  “ (1 = 1) ”
.

Definition xnn_reduce_max_f32_partial_solve_wit_2_aux := 
forall (qcpp_a_pre: Z) (V: (@list Z)) (PreH1 : ((Zlength (V)) = 8)) ,
  (UndefStructPred__m128 ( &( "qcpv_h2" ) ) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
|--
  “ (1 = 1) ” 
  &&  “ ((Zlength (V)) = 8) ”
  &&  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
  **  (UIntArray.undef_full &(( &( "qcpv_h2" ) )->ₛ "s") 4 )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
.

Definition xnn_reduce_max_f32_partial_solve_wit_2 := xnn_reduce_max_f32_partial_solve_wit_2_pure -> xnn_reduce_max_f32_partial_solve_wit_2_aux.

Definition xnn_reduce_max_f32_partial_solve_wit_3 := 
forall (qcpp_a_pre: Z) (V: (@list Z)) (PreH1 : ((Zlength (V)) = 8)) ,
  (UndefStructPred__m128 ( &( "a128" ) ) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
  **  (UIntArray.full &(( &( "qcpv_h2" ) )->ₛ "s") 4 (avx_extractf128_hi_list (V)) )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
|--
  “ ((Zlength (V)) = 8) ”
  &&  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
  **  (UIntArray.full &(( &( "qcpv_h2" ) )->ₛ "s") 4 (avx_extractf128_hi_list (V)) )
  **  (UIntArray.undef_full &(( &( "a128" ) )->ₛ "s") 4 )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
.

Definition xnn_reduce_max_f32_partial_solve_wit_4 := 
forall (qcpp_a_pre: Z) (V: (@list Z)) (PreH1 : ((Zlength (V)) = 8)) ,
  (UndefStructPred__m128 ( &( "qcpv_dup1" ) ) )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
  **  (UIntArray.full &(( &( "qcpv_h2" ) )->ₛ "s") 4 (avx_extractf128_hi_list (V)) )
  **  (UIntArray.full &(( &( "a128" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ ((Zlength (V)) = 8) ”
  &&  (UIntArray.undef_full &(( &( "qcpv_dup1" ) )->ₛ "s") 4 )
  **  (UIntArray.full &(( &( "a128" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
  **  (UIntArray.full &(( &( "qcpv_h2" ) )->ₛ "s") 4 (avx_extractf128_hi_list (V)) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
.

Definition xnn_reduce_max_f32_partial_solve_wit_5 := 
forall (qcpp_a_pre: Z) (V: (@list Z)) (PreH1 : ((Zlength (V)) = 8)) ,
  (UndefStructPred__m128 ( &( "qcpv_h3" ) ) )
  **  (UIntArray.full &(( &( "a128" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.full &(( &( "qcpv_dup1" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
  **  (UIntArray.full &(( &( "qcpv_h2" ) )->ₛ "s") 4 (avx_extractf128_hi_list (V)) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ ((Zlength (V)) = 8) ”
  &&  (UIntArray.full &(( &( "a128" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.full &(( &( "qcpv_dup1" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.undef_full &(( &( "qcpv_h3" ) )->ₛ "s") 4 )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
  **  (UIntArray.full &(( &( "qcpv_h2" ) )->ₛ "s") 4 (avx_extractf128_hi_list (V)) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
.

Definition xnn_reduce_max_f32_partial_solve_wit_6 := 
forall (qcpp_a_pre: Z) (V: (@list Z)) (PreH1 : ((Zlength (V)) = 8)) ,
  (UndefStructPred__m128 ( &( "qcpv_t1" ) ) )
  **  (UIntArray.full &(( &( "a128" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.full &(( &( "qcpv_dup1" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.full &(( &( "qcpv_h3" ) )->ₛ "s") 4 (avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))) )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
  **  (UIntArray.full &(( &( "qcpv_h2" ) )->ₛ "s") 4 (avx_extractf128_hi_list (V)) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ ((Zlength (V)) = 8) ”
  &&  (UIntArray.full &(( &( "a128" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.full &(( &( "qcpv_h3" ) )->ₛ "s") 4 (avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))) )
  **  (UIntArray.undef_full &(( &( "qcpv_t1" ) )->ₛ "s") 4 )
  **  (UIntArray.full &(( &( "qcpv_dup1" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
  **  (UIntArray.full &(( &( "qcpv_h2" ) )->ₛ "s") 4 (avx_extractf128_hi_list (V)) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
.

Definition xnn_reduce_max_f32_partial_solve_wit_7 := 
forall (qcpp_a_pre: Z) (V: (@list Z)) (PreH1 : ((Zlength (V)) = 8)) ,
  (UIntArray.full &(( &( "a128" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.full &(( &( "qcpv_h3" ) )->ₛ "s") 4 (avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))) )
  **  (UIntArray.full &(( &( "qcpv_t1" ) )->ₛ "s") 4 (avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))))) )
  **  (UIntArray.full &(( &( "qcpv_dup1" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
  **  (UIntArray.full &(( &( "qcpv_h2" ) )->ₛ "s") 4 (avx_extractf128_hi_list (V)) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ ((Zlength (V)) = 8) ”
  &&  (UIntArray.undef_full &(( &( "a128" ) )->ₛ "s") 4 )
  **  (UIntArray.full &(( &( "qcpv_t1" ) )->ₛ "s") 4 (avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))))) )
  **  (UIntArray.full &(( &( "qcpv_h3" ) )->ₛ "s") 4 (avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))) )
  **  (UIntArray.full &(( &( "qcpv_dup1" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
  **  (UIntArray.full &(( &( "qcpv_h2" ) )->ₛ "s") 4 (avx_extractf128_hi_list (V)) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
.

Definition xnn_reduce_max_f32_partial_solve_wit_8 := 
forall (qcpp_a_pre: Z) (V: (@list Z)) (PreH1 : ((Zlength (V)) = 8)) ,
  (UndefStructPred__m128 ( &( "qcpv_h4" ) ) )
  **  (UIntArray.full &(( &( "a128" ) )->ₛ "s") 4 (avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))))) )
  **  (UIntArray.full &(( &( "qcpv_h3" ) )->ₛ "s") 4 (avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))) )
  **  (UIntArray.full &(( &( "qcpv_dup1" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
  **  (UIntArray.full &(( &( "qcpv_h2" ) )->ₛ "s") 4 (avx_extractf128_hi_list (V)) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ ((Zlength (V)) = 8) ”
  &&  (UIntArray.full &(( &( "a128" ) )->ₛ "s") 4 (avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))))) )
  **  (UIntArray.undef_full &(( &( "qcpv_h4" ) )->ₛ "s") 4 )
  **  (UIntArray.full &(( &( "qcpv_h3" ) )->ₛ "s") 4 (avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))) )
  **  (UIntArray.full &(( &( "qcpv_dup1" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
  **  (UIntArray.full &(( &( "qcpv_h2" ) )->ₛ "s") 4 (avx_extractf128_hi_list (V)) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
.

Definition xnn_reduce_max_f32_partial_solve_wit_9 := 
forall (qcpp_a_pre: Z) (V: (@list Z)) (PreH1 : ((Zlength (V)) = 8)) ,
  (UndefStructPred__m128 ( &( "qcpv_t2" ) ) )
  **  (UIntArray.full &(( &( "a128" ) )->ₛ "s") 4 (avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))))) )
  **  (UIntArray.full &(( &( "qcpv_h4" ) )->ₛ "s") 4 (avx_movehdup_list ((avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))))))) )
  **  (UIntArray.full &(( &( "qcpv_h3" ) )->ₛ "s") 4 (avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))) )
  **  (UIntArray.full &(( &( "qcpv_dup1" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
  **  (UIntArray.full &(( &( "qcpv_h2" ) )->ₛ "s") 4 (avx_extractf128_hi_list (V)) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ ((Zlength (V)) = 8) ”
  &&  (UIntArray.full &(( &( "a128" ) )->ₛ "s") 4 (avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))))) )
  **  (UIntArray.full &(( &( "qcpv_h4" ) )->ₛ "s") 4 (avx_movehdup_list ((avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))))))) )
  **  (UIntArray.undef_full &(( &( "qcpv_t2" ) )->ₛ "s") 4 )
  **  (UIntArray.full &(( &( "qcpv_h3" ) )->ₛ "s") 4 (avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))) )
  **  (UIntArray.full &(( &( "qcpv_dup1" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
  **  (UIntArray.full &(( &( "qcpv_h2" ) )->ₛ "s") 4 (avx_extractf128_hi_list (V)) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
.

Definition xnn_reduce_max_f32_partial_solve_wit_10 := 
forall (qcpp_a_pre: Z) (V: (@list Z)) (PreH1 : ((Zlength (V)) = 8)) ,
  (UIntArray.full &(( &( "a128" ) )->ₛ "s") 4 (avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))))) )
  **  (UIntArray.full &(( &( "qcpv_h4" ) )->ₛ "s") 4 (avx_movehdup_list ((avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))))))) )
  **  (UIntArray.full &(( &( "qcpv_t2" ) )->ₛ "s") 4 (avx_max_ss_list ((avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))))))) ((avx_movehdup_list ((avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))))))))) )
  **  (UIntArray.full &(( &( "qcpv_h3" ) )->ₛ "s") 4 (avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))) )
  **  (UIntArray.full &(( &( "qcpv_dup1" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
  **  (UIntArray.full &(( &( "qcpv_h2" ) )->ₛ "s") 4 (avx_extractf128_hi_list (V)) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ ((Zlength (V)) = 8) ”
  &&  (UIntArray.undef_full &(( &( "a128" ) )->ₛ "s") 4 )
  **  (UIntArray.full &(( &( "qcpv_t2" ) )->ₛ "s") 4 (avx_max_ss_list ((avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))))))) ((avx_movehdup_list ((avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))))))))) )
  **  (UIntArray.full &(( &( "qcpv_h4" ) )->ₛ "s") 4 (avx_movehdup_list ((avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))))))) )
  **  (UIntArray.full &(( &( "qcpv_h3" ) )->ₛ "s") 4 (avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))) )
  **  (UIntArray.full &(( &( "qcpv_dup1" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
  **  (UIntArray.full &(( &( "qcpv_h2" ) )->ₛ "s") 4 (avx_extractf128_hi_list (V)) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
.

Definition xnn_reduce_max_f32_partial_solve_wit_11 := 
forall (qcpp_a_pre: Z) (V: (@list Z)) (PreH1 : ((Zlength (V)) = 8)) ,
  (UIntArray.full &(( &( "a128" ) )->ₛ "s") 4 (avx_max_ss_list ((avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))))))) ((avx_movehdup_list ((avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))))))))) )
  **  (UIntArray.full &(( &( "qcpv_h4" ) )->ₛ "s") 4 (avx_movehdup_list ((avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))))))) )
  **  (UIntArray.full &(( &( "qcpv_h3" ) )->ₛ "s") 4 (avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))) )
  **  (UIntArray.full &(( &( "qcpv_dup1" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
  **  (UIntArray.full &(( &( "qcpv_h2" ) )->ₛ "s") 4 (avx_extractf128_hi_list (V)) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ ((Zlength (V)) = 8) ”
  &&  (UIntArray.full &(( &( "a128" ) )->ₛ "s") 4 (avx_max_ss_list ((avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))))))) ((avx_movehdup_list ((avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))))))))) )
  **  (UIntArray.full &(( &( "qcpv_h4" ) )->ₛ "s") 4 (avx_movehdup_list ((avx_max128_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))))))) )
  **  (UIntArray.full &(( &( "qcpv_h3" ) )->ₛ "s") 4 (avx_movehl_list ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V))))) ((avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))))) )
  **  (UIntArray.full &(( &( "qcpv_dup1" ) )->ₛ "s") 4 (avx_max128_list ((avx_cast256_128_list (V))) ((avx_extractf128_hi_list (V)))) )
  **  (UIntArray.full &(( &( "qcpv_h1" ) )->ₛ "s") 4 (avx_cast256_128_list (V)) )
  **  (UIntArray.full &(( &( "qcpv_h2" ) )->ₛ "s") 4 (avx_extractf128_hi_list (V)) )
  **  (UIntArray.full &((qcpp_a_pre)  # "__m256" ->ₛ "s") 8 V )
.

(*----- Function xnn_loadu_f32 -----*)

Definition xnn_loadu_f32_return_wit_1 := 
forall (ptr_pre: Z) (qcp_r_pre: Z) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (PreH1 : (0 <= idx)) (PreH2 : ((idx + 8 ) <= n)) (PreH3 : (ptr_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (FloatArray.full base n L )
  **  (UIntArray.full &((qcp_r_pre)  # "__m256" ->ₛ "s") 8 (avx_loadu_ps_list (L) (idx)) )
|--
  (FloatArray.full base n L )
  **  (UIntArray.full &((qcp_r_pre)  # "__m256" ->ₛ "s") 8 (avx_loadu_ps_list (L) (idx)) )
.

Definition xnn_loadu_f32_partial_solve_wit_1_pure := 
forall (ptr_pre: Z) (qcp_r_pre: Z) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (PreH1 : (0 <= idx)) (PreH2 : ((idx + 8 ) <= n)) (PreH3 : (ptr_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  ((( &( "qcp_r" ) )) # Ptr  |-> qcp_r_pre)
  **  ((( &( "ptr" ) )) # Ptr  |-> ptr_pre)
  **  (FloatArray.full base n L )
  **  (UIntArray.undef_full &((qcp_r_pre)  # "__m256" ->ₛ "s") 8 )
|--
  “ (0 <= idx) ” 
  &&  “ ((idx + 8 ) <= n) ” 
  &&  “ (ptr_pre = (base + (idx * sizeof(FLOAT) ) )) ”
.

Definition xnn_loadu_f32_partial_solve_wit_1_aux := 
forall (ptr_pre: Z) (qcp_r_pre: Z) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (PreH1 : (0 <= idx)) (PreH2 : ((idx + 8 ) <= n)) (PreH3 : (ptr_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (FloatArray.full base n L )
  **  (UIntArray.undef_full &((qcp_r_pre)  # "__m256" ->ₛ "s") 8 )
|--
  “ (0 <= idx) ” 
  &&  “ ((idx + 8 ) <= n) ” 
  &&  “ (ptr_pre = (base + (idx * sizeof(FLOAT) ) )) ” 
  &&  “ (0 <= idx) ” 
  &&  “ ((idx + 8 ) <= n) ” 
  &&  “ (ptr_pre = (base + (idx * sizeof(FLOAT) ) )) ”
  &&  (FloatArray.full base n L )
  **  (UIntArray.undef_full &((qcp_r_pre)  # "__m256" ->ₛ "s") 8 )
.

Definition xnn_loadu_f32_partial_solve_wit_1 := xnn_loadu_f32_partial_solve_wit_1_pure -> xnn_loadu_f32_partial_solve_wit_1_aux.

(*----- Function xnn_set1_f32 -----*)

Definition xnn_set1_f32_return_wit_1 := 
forall (v_pre: fp32) (qcp_r_pre: Z) ,
  (UIntArray.full &((qcp_r_pre)  # "__m256" ->ₛ "s") 8 (avx_set1_list (v_pre)) )
|--
  (UIntArray.full &((qcp_r_pre)  # "__m256" ->ₛ "s") 8 (avx_set1_list (v_pre)) )
.

Definition xnn_set1_f32_partial_solve_wit_1 := 
forall (qcp_r_pre: Z) ,
  (UIntArray.undef_full &((qcp_r_pre)  # "__m256" ->ₛ "s") 8 )
|--
  (UIntArray.undef_full &((qcp_r_pre)  # "__m256" ->ₛ "s") 8 )
.

(*----- Function load_tail_reduce_minmax_f32 -----*)

Definition load_tail_reduce_minmax_f32_safety_wit_1 := 
forall (num_elements_pre: Z) (input_pre: Z) (qcpp_vmax_pre: Z) (max_pre: Z) (M0: fp32) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (PreH1 : (0 <= n)) (PreH2 : ((Zlength (L)) = n)) (PreH3 : ((Zlength (V)) = 8)) (PreH4 : (0 <= num_elements_pre)) (PreH5 : (num_elements_pre < 8)) (PreH6 : (0 <= idx)) (PreH7 : ((idx + num_elements_pre ) <= n)) (PreH8 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 V )
  **  ((( &( "max" ) )) # Ptr  |-> max_pre)
  **  ((( &( "qcpp_vmax" ) )) # Ptr  |-> qcpp_vmax_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "num_elements" ) )) # UInt64  |-> num_elements_pre)
  **  (FloatArray.full base n L )
  **  ((max_pre) # Float  |-> M0)
|--
  “ (8 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 8) ”
.

Definition load_tail_reduce_minmax_f32_safety_wit_2 := 
forall (num_elements_pre: Z) (input_pre: Z) (qcpp_vmax_pre: Z) (max_pre: Z) (M0: fp32) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (PreH1 : (num_elements_pre >= 8)) (PreH2 : (0 <= n)) (PreH3 : ((Zlength (L)) = n)) (PreH4 : ((Zlength (V)) = 8)) (PreH5 : (0 <= num_elements_pre)) (PreH6 : (num_elements_pre < 8)) (PreH7 : (0 <= idx)) (PreH8 : ((idx + num_elements_pre ) <= n)) (PreH9 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 V )
  **  ((( &( "max" ) )) # Ptr  |-> max_pre)
  **  ((( &( "qcpp_vmax" ) )) # Ptr  |-> qcpp_vmax_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "num_elements" ) )) # UInt64  |-> num_elements_pre)
  **  (FloatArray.full base n L )
  **  ((max_pre) # Float  |-> M0)
|--
  “ False ”
.

Definition load_tail_reduce_minmax_f32_safety_wit_3 := 
forall (num_elements_pre: Z) (input_pre: Z) (qcpp_vmax_pre: Z) (max_pre: Z) (M0: fp32) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk: Z) (num_elements: Z) (PreH1 : (0 <= num_elements)) (PreH2 : (0 <= kk)) (PreH3 : (kk = (num_elements_pre - num_elements ))) (PreH4 : (num_elements_pre < 8)) (PreH5 : ((Zlength (V)) = 8)) (PreH6 : ((Zlength (L)) = n)) (PreH7 : (0 <= idx)) (PreH8 : ((idx + num_elements_pre ) <= n)) (PreH9 : (input = (base + ((idx + kk ) * sizeof(FLOAT) ) ))) (PreH10 : (num_elements_pre < 8)) (PreH11 : (0 <= n)) (PreH12 : ((Zlength (L)) = n)) (PreH13 : ((Zlength (V)) = 8)) (PreH14 : (0 <= num_elements_pre)) (PreH15 : (num_elements_pre < 8)) (PreH16 : (0 <= idx)) (PreH17 : ((idx + num_elements_pre ) <= n)) (PreH18 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  ((( &( "num_elements" ) )) # UInt64  |-> num_elements)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "max" ) )) # Ptr  |-> max_pre)
  **  ((( &( "qcpp_vmax" ) )) # Ptr  |-> qcpp_vmax_pre)
  **  (FloatArray.full base (idx + kk ) (sublist (0) ((idx + kk )) (L)) )
  **  (FloatArray.full input ((n - idx ) - kk ) (sublist ((idx + kk )) (n) (L)) )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 (avx_tail_vec (V) (L) (idx) (kk)) )
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition load_tail_reduce_minmax_f32_safety_wit_4 := 
forall (num_elements_pre: Z) (input_pre: Z) (qcpp_vmax_pre: Z) (max_pre: Z) (M0: fp32) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk: Z) (num_elements: Z) (PreH1 : (num_elements <> 0)) (PreH2 : (0 <= num_elements)) (PreH3 : (0 <= kk)) (PreH4 : (kk = (num_elements_pre - num_elements ))) (PreH5 : (num_elements_pre < 8)) (PreH6 : ((Zlength (V)) = 8)) (PreH7 : ((Zlength (L)) = n)) (PreH8 : (0 <= idx)) (PreH9 : ((idx + num_elements_pre ) <= n)) (PreH10 : (input = (base + ((idx + kk ) * sizeof(FLOAT) ) ))) (PreH11 : (num_elements_pre < 8)) (PreH12 : (0 <= n)) (PreH13 : ((Zlength (L)) = n)) (PreH14 : ((Zlength (V)) = 8)) (PreH15 : (0 <= num_elements_pre)) (PreH16 : (num_elements_pre < 8)) (PreH17 : (0 <= idx)) (PreH18 : ((idx + num_elements_pre ) <= n)) (PreH19 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (UndefStructPred__m256 ( &( "vt" ) ) )
  **  ((( &( "num_elements" ) )) # UInt64  |-> num_elements)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "max" ) )) # Ptr  |-> max_pre)
  **  ((( &( "qcpp_vmax" ) )) # Ptr  |-> qcpp_vmax_pre)
  **  (FloatArray.full base (idx + kk ) (sublist (0) ((idx + kk )) (L)) )
  **  (FloatArray.full input ((n - idx ) - kk ) (sublist ((idx + kk )) (n) (L)) )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 (avx_tail_vec (V) (L) (idx) (kk)) )
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition load_tail_reduce_minmax_f32_safety_wit_5 := 
forall (num_elements_pre: Z) (input_pre: Z) (qcpp_vmax_pre: Z) (max_pre: Z) (M0: fp32) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk: Z) (num_elements: Z)  __default_fp32 (PreH1 : (0 <= ((n - idx ) - kk ))) (PreH2 : (0 <= (idx + kk ))) (PreH3 : (num_elements <> 0)) (PreH4 : (0 <= num_elements)) (PreH5 : (0 <= kk)) (PreH6 : (kk = (num_elements_pre - num_elements ))) (PreH7 : (num_elements_pre < 8)) (PreH8 : ((Zlength (V)) = 8)) (PreH9 : ((Zlength (L)) = n)) (PreH10 : (0 <= idx)) (PreH11 : ((idx + num_elements_pre ) <= n)) (PreH12 : (input = (base + ((idx + kk ) * sizeof(FLOAT) ) ))) (PreH13 : (num_elements_pre < 8)) (PreH14 : (0 <= n)) (PreH15 : ((Zlength (L)) = n)) (PreH16 : ((Zlength (V)) = 8)) (PreH17 : (0 <= num_elements_pre)) (PreH18 : (num_elements_pre < 8)) (PreH19 : (0 <= idx)) (PreH20 : ((idx + num_elements_pre ) <= n)) (PreH21 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (UIntArray.full &(( &( "vt" ) )->ₛ "s") 8 (avx_set1_list ((Znth 0 (sublist ((idx + kk )) (n) (L)) __default_fp32))) )
  **  (FloatArray.full input ((n - idx ) - kk ) (sublist ((idx + kk )) (n) (L)) )
  **  ((( &( "num_elements" ) )) # UInt64  |-> num_elements)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "max" ) )) # Ptr  |-> max_pre)
  **  ((( &( "qcpp_vmax" ) )) # Ptr  |-> qcpp_vmax_pre)
  **  (FloatArray.full base (idx + kk ) (sublist (0) ((idx + kk )) (L)) )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 (avx_tail_vec (V) (L) (idx) (kk)) )
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition load_tail_reduce_minmax_f32_entail_wit_1 := 
(
forall (num_elements_pre: Z) (input_pre: Z) (qcpp_vmax_pre: Z) (max_pre: Z) (M0: fp32) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (PreH1 : (num_elements_pre < 8)) (PreH2 : (0 <= n)) (PreH3 : ((Zlength (L)) = n)) (PreH4 : ((Zlength (V)) = 8)) (PreH5 : (0 <= num_elements_pre)) (PreH6 : (num_elements_pre < 8)) (PreH7 : (0 <= idx)) (PreH8 : ((idx + num_elements_pre ) <= n)) (PreH9 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 V )
  **  (FloatArray.full base n L )
  **  ((max_pre) # Float  |-> M0)
|--
  EX (kk: Z) ,
  “ (0 <= num_elements_pre) ” 
  &&  “ (0 <= kk) ” 
  &&  “ (kk = (num_elements_pre - num_elements_pre )) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ ((Zlength (V)) = 8) ” 
  &&  “ ((Zlength (L)) = n) ” 
  &&  “ (0 <= idx) ” 
  &&  “ ((idx + num_elements_pre ) <= n) ” 
  &&  “ (input_pre = (base + ((idx + kk ) * sizeof(FLOAT) ) )) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((Zlength (L)) = n) ” 
  &&  “ ((Zlength (V)) = 8) ” 
  &&  “ (0 <= num_elements_pre) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ (0 <= idx) ” 
  &&  “ ((idx + num_elements_pre ) <= n) ” 
  &&  “ (input_pre = (base + (idx * sizeof(FLOAT) ) )) ”
  &&  (FloatArray.full base (idx + kk ) (sublist (0) ((idx + kk )) (L)) )
  **  (FloatArray.full input_pre ((n - idx ) - kk ) (sublist ((idx + kk )) (n) (L)) )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 (avx_tail_vec (V) (L) (idx) (kk)) )
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
) \/
(
forall (num_elements_pre: Z) (input_pre: Z) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (PreH1 : (0 <= (n - (idx + (num_elements_pre - num_elements_pre ) ) ))) (PreH2 : (num_elements_pre < 8)) (PreH3 : (0 <= n)) (PreH4 : ((Zlength (L)) = n)) (PreH5 : ((Zlength (V)) = 8)) (PreH6 : (0 <= num_elements_pre)) (PreH7 : (num_elements_pre < 8)) (PreH8 : (0 <= idx)) (PreH9 : ((idx + num_elements_pre ) <= n)) (PreH10 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (FloatArray.full (base + ((idx + (num_elements_pre - num_elements_pre ) ) * sizeof(FLOAT))) (n - (idx + (num_elements_pre - num_elements_pre ) ) ) (sublist ((idx + (num_elements_pre - num_elements_pre ) )) (n) (L)) )
|--
  “ (input_pre = (base + ((idx + (num_elements_pre - num_elements_pre ) ) * sizeof(FLOAT) ) )) ” 
  &&  “ (V = (avx_tail_vec (V) (L) (idx) ((num_elements_pre - num_elements_pre )))) ”
  &&  (FloatArray.full input_pre ((n - idx ) - (num_elements_pre - num_elements_pre ) ) (sublist ((idx + (num_elements_pre - num_elements_pre ) )) (n) (L)) )
).

Definition load_tail_reduce_minmax_f32_entail_wit_1_split_goal_1 := 
forall (num_elements_pre: Z) (input_pre: Z) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (PreH1 : (0 <= (n - (idx + (num_elements_pre - num_elements_pre ) ) ))) (PreH2 : (num_elements_pre < 8)) (PreH3 : (0 <= n)) (PreH4 : ((Zlength (L)) = n)) (PreH5 : ((Zlength (V)) = 8)) (PreH6 : (0 <= num_elements_pre)) (PreH7 : (num_elements_pre < 8)) (PreH8 : (0 <= idx)) (PreH9 : ((idx + num_elements_pre ) <= n)) (PreH10 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (FloatArray.full (base + ((idx + (num_elements_pre - num_elements_pre ) ) * sizeof(FLOAT))) (n - (idx + (num_elements_pre - num_elements_pre ) ) ) (sublist ((idx + (num_elements_pre - num_elements_pre ) )) (n) (L)) )
|--
  “ (input_pre = (base + ((idx + (num_elements_pre - num_elements_pre ) ) * sizeof(FLOAT) ) )) ”
.

Definition load_tail_reduce_minmax_f32_entail_wit_1_split_goal_2 := 
forall (num_elements_pre: Z) (input_pre: Z) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (PreH1 : (0 <= (n - (idx + (num_elements_pre - num_elements_pre ) ) ))) (PreH2 : (num_elements_pre < 8)) (PreH3 : (0 <= n)) (PreH4 : ((Zlength (L)) = n)) (PreH5 : ((Zlength (V)) = 8)) (PreH6 : (0 <= num_elements_pre)) (PreH7 : (num_elements_pre < 8)) (PreH8 : (0 <= idx)) (PreH9 : ((idx + num_elements_pre ) <= n)) (PreH10 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (FloatArray.full (base + ((idx + (num_elements_pre - num_elements_pre ) ) * sizeof(FLOAT))) (n - (idx + (num_elements_pre - num_elements_pre ) ) ) (sublist ((idx + (num_elements_pre - num_elements_pre ) )) (n) (L)) )
|--
  “ (V = (avx_tail_vec (V) (L) (idx) ((num_elements_pre - num_elements_pre )))) ”
.

Definition load_tail_reduce_minmax_f32_entail_wit_1_split_goal_spatial := 
forall (num_elements_pre: Z) (input_pre: Z) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (PreH1 : (0 <= (n - (idx + (num_elements_pre - num_elements_pre ) ) ))) (PreH2 : (num_elements_pre < 8)) (PreH3 : (0 <= n)) (PreH4 : ((Zlength (L)) = n)) (PreH5 : ((Zlength (V)) = 8)) (PreH6 : (0 <= num_elements_pre)) (PreH7 : (num_elements_pre < 8)) (PreH8 : (0 <= idx)) (PreH9 : ((idx + num_elements_pre ) <= n)) (PreH10 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (FloatArray.full (base + ((idx + (num_elements_pre - num_elements_pre ) ) * sizeof(FLOAT))) (n - (idx + (num_elements_pre - num_elements_pre ) ) ) (sublist ((idx + (num_elements_pre - num_elements_pre ) )) (n) (L)) )
|--
  (FloatArray.full input_pre ((n - idx ) - (num_elements_pre - num_elements_pre ) ) (sublist ((idx + (num_elements_pre - num_elements_pre ) )) (n) (L)) )
.

Definition load_tail_reduce_minmax_f32_entail_wit_2 := 
(
forall (num_elements_pre: Z) (input_pre: Z) (qcpp_vmax_pre: Z) (max_pre: Z) (M0: fp32) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk_2: Z) (num_elements: Z)  __default_fp32 (PreH1 : (0 <= ((n - idx ) - kk_2 ))) (PreH2 : (0 <= (idx + kk_2 ))) (PreH3 : (num_elements <> 0)) (PreH4 : (0 <= num_elements)) (PreH5 : (0 <= kk_2)) (PreH6 : (kk_2 = (num_elements_pre - num_elements ))) (PreH7 : (num_elements_pre < 8)) (PreH8 : ((Zlength (V)) = 8)) (PreH9 : ((Zlength (L)) = n)) (PreH10 : (0 <= idx)) (PreH11 : ((idx + num_elements_pre ) <= n)) (PreH12 : (input = (base + ((idx + kk_2 ) * sizeof(FLOAT) ) ))) (PreH13 : (num_elements_pre < 8)) (PreH14 : (0 <= n)) (PreH15 : ((Zlength (L)) = n)) (PreH16 : ((Zlength (V)) = 8)) (PreH17 : (0 <= num_elements_pre)) (PreH18 : (num_elements_pre < 8)) (PreH19 : (0 <= idx)) (PreH20 : ((idx + num_elements_pre ) <= n)) (PreH21 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 (avx_max256_list ((avx_tail_vec (V) (L) (idx) (kk_2))) ((avx_set1_list ((Znth 0 (sublist ((idx + kk_2 )) (n) (L)) __default_fp32))))) )
  **  (FloatArray.full input ((n - idx ) - kk_2 ) (sublist ((idx + kk_2 )) (n) (L)) )
  **  (FloatArray.full base (idx + kk_2 ) (sublist (0) ((idx + kk_2 )) (L)) )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  EX (kk: Z) ,
  “ (0 <= (num_elements - 1 )) ” 
  &&  “ (0 <= kk) ” 
  &&  “ (kk = (num_elements_pre - (num_elements - 1 ) )) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ ((Zlength (V)) = 8) ” 
  &&  “ ((Zlength (L)) = n) ” 
  &&  “ (0 <= idx) ” 
  &&  “ ((idx + num_elements_pre ) <= n) ” 
  &&  “ ((input + (1 * sizeof(FLOAT))) = (base + ((idx + kk ) * sizeof(FLOAT) ) )) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((Zlength (L)) = n) ” 
  &&  “ ((Zlength (V)) = 8) ” 
  &&  “ (0 <= num_elements_pre) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ (0 <= idx) ” 
  &&  “ ((idx + num_elements_pre ) <= n) ” 
  &&  “ (input_pre = (base + (idx * sizeof(FLOAT) ) )) ”
  &&  (FloatArray.full base (idx + kk ) (sublist (0) ((idx + kk )) (L)) )
  **  (FloatArray.full (input + (1 * sizeof(FLOAT))) ((n - idx ) - kk ) (sublist ((idx + kk )) (n) (L)) )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 (avx_tail_vec (V) (L) (idx) (kk)) )
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
) \/
(
forall (num_elements_pre: Z) (input_pre: Z) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk_2: Z) (num_elements: Z)  __default_fp32 (PreH1 : (0 <= ((n - idx ) - kk_2 ))) (PreH2 : (0 <= (idx + kk_2 ))) (PreH3 : (num_elements <> 0)) (PreH4 : (0 <= num_elements)) (PreH5 : (0 <= kk_2)) (PreH6 : (kk_2 = (num_elements_pre - num_elements ))) (PreH7 : (num_elements_pre < 8)) (PreH8 : ((Zlength (V)) = 8)) (PreH9 : ((Zlength (L)) = n)) (PreH10 : (0 <= idx)) (PreH11 : ((idx + num_elements_pre ) <= n)) (PreH12 : (input = (base + ((idx + kk_2 ) * sizeof(FLOAT) ) ))) (PreH13 : (num_elements_pre < 8)) (PreH14 : (0 <= n)) (PreH15 : ((Zlength (L)) = n)) (PreH16 : ((Zlength (V)) = 8)) (PreH17 : (0 <= num_elements_pre)) (PreH18 : (num_elements_pre < 8)) (PreH19 : (0 <= idx)) (PreH20 : ((idx + num_elements_pre ) <= n)) (PreH21 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (FloatArray.full input ((n - idx ) - kk_2 ) (sublist ((idx + kk_2 )) (n) (L)) )
  **  (FloatArray.full base (idx + kk_2 ) (sublist (0) ((idx + kk_2 )) (L)) )
|--
  “ ((avx_max256_list ((avx_tail_vec (V) (L) (idx) ((num_elements_pre - num_elements )))) ((avx_set1_list ((Znth 0 (sublist ((idx + (num_elements_pre - num_elements ) )) (n) (L)) __default_fp32))))) = (avx_tail_vec (V) (L) (idx) ((num_elements_pre - (num_elements - 1 ) )))) ”
  &&  (FloatArray.full base (idx + (num_elements_pre - (num_elements - 1 ) ) ) (sublist (0) ((idx + (num_elements_pre - (num_elements - 1 ) ) )) (L)) )
  **  (FloatArray.full (input + (1 * sizeof(FLOAT))) ((n - idx ) - (num_elements_pre - (num_elements - 1 ) ) ) (sublist ((idx + (num_elements_pre - (num_elements - 1 ) ) )) (n) (L)) )
).

Definition load_tail_reduce_minmax_f32_entail_wit_2_split_goal_1 := 
forall (num_elements_pre: Z) (input_pre: Z) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk_2: Z) (num_elements: Z)  __default_fp32 (PreH1 : (0 <= ((n - idx ) - kk_2 ))) (PreH2 : (0 <= (idx + kk_2 ))) (PreH3 : (num_elements <> 0)) (PreH4 : (0 <= num_elements)) (PreH5 : (0 <= kk_2)) (PreH6 : (kk_2 = (num_elements_pre - num_elements ))) (PreH7 : (num_elements_pre < 8)) (PreH8 : ((Zlength (V)) = 8)) (PreH9 : ((Zlength (L)) = n)) (PreH10 : (0 <= idx)) (PreH11 : ((idx + num_elements_pre ) <= n)) (PreH12 : (input = (base + ((idx + kk_2 ) * sizeof(FLOAT) ) ))) (PreH13 : (num_elements_pre < 8)) (PreH14 : (0 <= n)) (PreH15 : ((Zlength (L)) = n)) (PreH16 : ((Zlength (V)) = 8)) (PreH17 : (0 <= num_elements_pre)) (PreH18 : (num_elements_pre < 8)) (PreH19 : (0 <= idx)) (PreH20 : ((idx + num_elements_pre ) <= n)) (PreH21 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (FloatArray.full input ((n - idx ) - kk_2 ) (sublist ((idx + kk_2 )) (n) (L)) )
  **  (FloatArray.full base (idx + kk_2 ) (sublist (0) ((idx + kk_2 )) (L)) )
|--
  “ ((avx_max256_list ((avx_tail_vec (V) (L) (idx) ((num_elements_pre - num_elements )))) ((avx_set1_list ((Znth 0 (sublist ((idx + (num_elements_pre - num_elements ) )) (n) (L)) __default_fp32))))) = (avx_tail_vec (V) (L) (idx) ((num_elements_pre - (num_elements - 1 ) )))) ”
.

Definition load_tail_reduce_minmax_f32_entail_wit_2_split_goal_spatial := 
forall (num_elements_pre: Z) (input_pre: Z) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk_2: Z) (num_elements: Z) (PreH1 : (0 <= ((n - idx ) - kk_2 ))) (PreH2 : (0 <= (idx + kk_2 ))) (PreH3 : (num_elements <> 0)) (PreH4 : (0 <= num_elements)) (PreH5 : (0 <= kk_2)) (PreH6 : (kk_2 = (num_elements_pre - num_elements ))) (PreH7 : (num_elements_pre < 8)) (PreH8 : ((Zlength (V)) = 8)) (PreH9 : ((Zlength (L)) = n)) (PreH10 : (0 <= idx)) (PreH11 : ((idx + num_elements_pre ) <= n)) (PreH12 : (input = (base + ((idx + kk_2 ) * sizeof(FLOAT) ) ))) (PreH13 : (num_elements_pre < 8)) (PreH14 : (0 <= n)) (PreH15 : ((Zlength (L)) = n)) (PreH16 : ((Zlength (V)) = 8)) (PreH17 : (0 <= num_elements_pre)) (PreH18 : (num_elements_pre < 8)) (PreH19 : (0 <= idx)) (PreH20 : ((idx + num_elements_pre ) <= n)) (PreH21 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (FloatArray.full input ((n - idx ) - kk_2 ) (sublist ((idx + kk_2 )) (n) (L)) )
  **  (FloatArray.full base (idx + kk_2 ) (sublist (0) ((idx + kk_2 )) (L)) )
|--
  (FloatArray.full base (idx + (num_elements_pre - (num_elements - 1 ) ) ) (sublist (0) ((idx + (num_elements_pre - (num_elements - 1 ) ) )) (L)) )
  **  (FloatArray.full (input + (1 * sizeof(FLOAT))) ((n - idx ) - (num_elements_pre - (num_elements - 1 ) ) ) (sublist ((idx + (num_elements_pre - (num_elements - 1 ) ) )) (n) (L)) )
.

Definition load_tail_reduce_minmax_f32_return_wit_1 := 
(
forall (num_elements_pre: Z) (input_pre: Z) (qcpp_vmax_pre: Z) (max_pre: Z) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk: Z) (num_elements: Z) (retval: fp32) (PreH1 : ((bits32 (retval)) = (avx_reduce_list ((avx_tail_vec (V) (L) (idx) (kk)))))) (PreH2 : (0 <= ((n - idx ) - kk ))) (PreH3 : (0 <= (idx + kk ))) (PreH4 : (num_elements = 0)) (PreH5 : (0 <= num_elements)) (PreH6 : (0 <= kk)) (PreH7 : (kk = (num_elements_pre - num_elements ))) (PreH8 : (num_elements_pre < 8)) (PreH9 : ((Zlength (V)) = 8)) (PreH10 : ((Zlength (L)) = n)) (PreH11 : (0 <= idx)) (PreH12 : ((idx + num_elements_pre ) <= n)) (PreH13 : (input = (base + ((idx + kk ) * sizeof(FLOAT) ) ))) (PreH14 : (num_elements_pre < 8)) (PreH15 : (0 <= n)) (PreH16 : ((Zlength (L)) = n)) (PreH17 : ((Zlength (V)) = 8)) (PreH18 : (0 <= num_elements_pre)) (PreH19 : (num_elements_pre < 8)) (PreH20 : (0 <= idx)) (PreH21 : ((idx + num_elements_pre ) <= n)) (PreH22 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (FloatArray.full base (idx + kk ) (sublist (0) ((idx + kk )) (L)) )
  **  (FloatArray.full input ((n - idx ) - kk ) (sublist ((idx + kk )) (n) (L)) )
  **  ((max_pre) # Float  |-> retval)
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  (FloatArray.full base n L )
  **  ((max_pre) # Float  |-> (of32 ((avx_tail_red (V) (L) (idx) (num_elements_pre)))))
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
) \/
(
forall (num_elements_pre: Z) (input_pre: Z) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk: Z) (num_elements: Z) (retval: fp32) (PreH1 : ((bits32 (retval)) = (avx_reduce_list ((avx_tail_vec (V) (L) (idx) (kk)))))) (PreH2 : (0 <= ((n - idx ) - kk ))) (PreH3 : (0 <= (idx + kk ))) (PreH4 : (num_elements = 0)) (PreH5 : (0 <= num_elements)) (PreH6 : (0 <= kk)) (PreH7 : (kk = (num_elements_pre - num_elements ))) (PreH8 : (num_elements_pre < 8)) (PreH9 : ((Zlength (V)) = 8)) (PreH10 : ((Zlength (L)) = n)) (PreH11 : (0 <= idx)) (PreH12 : ((idx + num_elements_pre ) <= n)) (PreH13 : (input = (base + ((idx + kk ) * sizeof(FLOAT) ) ))) (PreH14 : (num_elements_pre < 8)) (PreH15 : (0 <= n)) (PreH16 : ((Zlength (L)) = n)) (PreH17 : ((Zlength (V)) = 8)) (PreH18 : (0 <= num_elements_pre)) (PreH19 : (num_elements_pre < 8)) (PreH20 : (0 <= idx)) (PreH21 : ((idx + num_elements_pre ) <= n)) (PreH22 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  TT && emp 
|--
  “ (fp32_eq retval (of32 ((avx_tail_red (V) (L) (idx) (num_elements_pre))))) ” 
  &&  “ (fp32_eq retval (of32 ((avx_tail_red (V) (L) (idx) (num_elements_pre))))) ” 
  &&  “ ((app ((sublist (0) ((idx + (num_elements_pre - num_elements ) )) (L))) ((sublist ((idx + (num_elements_pre - num_elements ) )) (n) (L)))) = L) ”
  &&  emp
).

Definition load_tail_reduce_minmax_f32_return_wit_1_split_goal_1 := 
forall (num_elements_pre: Z) (input_pre: Z) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk: Z) (num_elements: Z) (retval: fp32) (PreH1 : ((bits32 (retval)) = (avx_reduce_list ((avx_tail_vec (V) (L) (idx) (kk)))))) (PreH2 : (0 <= ((n - idx ) - kk ))) (PreH3 : (0 <= (idx + kk ))) (PreH4 : (num_elements = 0)) (PreH5 : (0 <= num_elements)) (PreH6 : (0 <= kk)) (PreH7 : (kk = (num_elements_pre - num_elements ))) (PreH8 : (num_elements_pre < 8)) (PreH9 : ((Zlength (V)) = 8)) (PreH10 : ((Zlength (L)) = n)) (PreH11 : (0 <= idx)) (PreH12 : ((idx + num_elements_pre ) <= n)) (PreH13 : (input = (base + ((idx + kk ) * sizeof(FLOAT) ) ))) (PreH14 : (num_elements_pre < 8)) (PreH15 : (0 <= n)) (PreH16 : ((Zlength (L)) = n)) (PreH17 : ((Zlength (V)) = 8)) (PreH18 : (0 <= num_elements_pre)) (PreH19 : (num_elements_pre < 8)) (PreH20 : (0 <= idx)) (PreH21 : ((idx + num_elements_pre ) <= n)) (PreH22 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (fp32_eq retval (of32 ((avx_tail_red (V) (L) (idx) (num_elements_pre)))))
.

Definition load_tail_reduce_minmax_f32_return_wit_1_split_goal_2 := 
forall (num_elements_pre: Z) (input_pre: Z) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk: Z) (num_elements: Z) (retval: fp32) (PreH1 : ((bits32 (retval)) = (avx_reduce_list ((avx_tail_vec (V) (L) (idx) (kk)))))) (PreH2 : (0 <= ((n - idx ) - kk ))) (PreH3 : (0 <= (idx + kk ))) (PreH4 : (num_elements = 0)) (PreH5 : (0 <= num_elements)) (PreH6 : (0 <= kk)) (PreH7 : (kk = (num_elements_pre - num_elements ))) (PreH8 : (num_elements_pre < 8)) (PreH9 : ((Zlength (V)) = 8)) (PreH10 : ((Zlength (L)) = n)) (PreH11 : (0 <= idx)) (PreH12 : ((idx + num_elements_pre ) <= n)) (PreH13 : (input = (base + ((idx + kk ) * sizeof(FLOAT) ) ))) (PreH14 : (num_elements_pre < 8)) (PreH15 : (0 <= n)) (PreH16 : ((Zlength (L)) = n)) (PreH17 : ((Zlength (V)) = 8)) (PreH18 : (0 <= num_elements_pre)) (PreH19 : (num_elements_pre < 8)) (PreH20 : (0 <= idx)) (PreH21 : ((idx + num_elements_pre ) <= n)) (PreH22 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (fp32_eq retval (of32 ((avx_tail_red (V) (L) (idx) (num_elements_pre)))))
.

Definition load_tail_reduce_minmax_f32_return_wit_1_split_goal_3 := 
forall (num_elements_pre: Z) (input_pre: Z) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk: Z) (num_elements: Z) (retval: fp32) (PreH1 : ((bits32 (retval)) = (avx_reduce_list ((avx_tail_vec (V) (L) (idx) (kk)))))) (PreH2 : (0 <= ((n - idx ) - kk ))) (PreH3 : (0 <= (idx + kk ))) (PreH4 : (num_elements = 0)) (PreH5 : (0 <= num_elements)) (PreH6 : (0 <= kk)) (PreH7 : (kk = (num_elements_pre - num_elements ))) (PreH8 : (num_elements_pre < 8)) (PreH9 : ((Zlength (V)) = 8)) (PreH10 : ((Zlength (L)) = n)) (PreH11 : (0 <= idx)) (PreH12 : ((idx + num_elements_pre ) <= n)) (PreH13 : (input = (base + ((idx + kk ) * sizeof(FLOAT) ) ))) (PreH14 : (num_elements_pre < 8)) (PreH15 : (0 <= n)) (PreH16 : ((Zlength (L)) = n)) (PreH17 : ((Zlength (V)) = 8)) (PreH18 : (0 <= num_elements_pre)) (PreH19 : (num_elements_pre < 8)) (PreH20 : (0 <= idx)) (PreH21 : ((idx + num_elements_pre ) <= n)) (PreH22 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  ((app ((sublist (0) ((idx + (num_elements_pre - num_elements ) )) (L))) ((sublist ((idx + (num_elements_pre - num_elements ) )) (n) (L)))) = L)
.

Definition load_tail_reduce_minmax_f32_partial_solve_wit_1 := 
forall (num_elements_pre: Z) (input_pre: Z) (qcpp_vmax_pre: Z) (max_pre: Z) (M0: fp32) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (PreH1 : ((Zlength (L)) = n)) (PreH2 : ((Zlength (V)) = 8)) (PreH3 : (0 <= num_elements_pre)) (PreH4 : (num_elements_pre < 8)) (PreH5 : (0 <= idx)) (PreH6 : ((idx + num_elements_pre ) <= n)) (PreH7 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (UndefStructPred__m256 ( &( "vmax" ) ) )
  **  (FloatArray.full base n L )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ (0 <= n) ” 
  &&  “ ((Zlength (L)) = n) ” 
  &&  “ ((Zlength (V)) = 8) ” 
  &&  “ (0 <= num_elements_pre) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ (0 <= idx) ” 
  &&  “ ((idx + num_elements_pre ) <= n) ” 
  &&  “ (input_pre = (base + (idx * sizeof(FLOAT) ) )) ”
  &&  (UIntArray.undef_full &(( &( "vmax" ) )->ₛ "s") 8 )
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
  **  (FloatArray.full base n L )
  **  ((max_pre) # Float  |-> M0)
.

Definition load_tail_reduce_minmax_f32_partial_solve_wit_2_pure := 
forall (num_elements_pre: Z) (input_pre: Z) (qcpp_vmax_pre: Z) (max_pre: Z) (M0: fp32) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (PreH1 : (num_elements_pre < 8)) (PreH2 : (0 <= n)) (PreH3 : ((Zlength (L)) = n)) (PreH4 : ((Zlength (V)) = 8)) (PreH5 : (0 <= num_elements_pre)) (PreH6 : (num_elements_pre < 8)) (PreH7 : (0 <= idx)) (PreH8 : ((idx + num_elements_pre ) <= n)) (PreH9 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 V )
  **  ((( &( "max" ) )) # Ptr  |-> max_pre)
  **  ((( &( "qcpp_vmax" ) )) # Ptr  |-> qcpp_vmax_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "num_elements" ) )) # UInt64  |-> num_elements_pre)
  **  (FloatArray.full base n L )
  **  ((max_pre) # Float  |-> M0)
|--
  “ (1 <> 0) ”
.

Definition load_tail_reduce_minmax_f32_partial_solve_wit_2_aux := 
forall (num_elements_pre: Z) (input_pre: Z) (qcpp_vmax_pre: Z) (max_pre: Z) (M0: fp32) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (PreH1 : (num_elements_pre < 8)) (PreH2 : (0 <= n)) (PreH3 : ((Zlength (L)) = n)) (PreH4 : ((Zlength (V)) = 8)) (PreH5 : (0 <= num_elements_pre)) (PreH6 : (num_elements_pre < 8)) (PreH7 : (0 <= idx)) (PreH8 : ((idx + num_elements_pre ) <= n)) (PreH9 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 V )
  **  (FloatArray.full base n L )
  **  ((max_pre) # Float  |-> M0)
|--
  “ (1 <> 0) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((Zlength (L)) = n) ” 
  &&  “ ((Zlength (V)) = 8) ” 
  &&  “ (0 <= num_elements_pre) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ (0 <= idx) ” 
  &&  “ ((idx + num_elements_pre ) <= n) ” 
  &&  “ (input_pre = (base + (idx * sizeof(FLOAT) ) )) ”
  &&  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 V )
  **  (FloatArray.full base n L )
  **  ((max_pre) # Float  |-> M0)
.

Definition load_tail_reduce_minmax_f32_partial_solve_wit_2 := load_tail_reduce_minmax_f32_partial_solve_wit_2_pure -> load_tail_reduce_minmax_f32_partial_solve_wit_2_aux.

Definition load_tail_reduce_minmax_f32_partial_solve_wit_3 := 
forall (num_elements_pre: Z) (input_pre: Z) (qcpp_vmax_pre: Z) (max_pre: Z) (M0: fp32) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk: Z) (num_elements: Z)  __default_fp32 (PreH1 : (num_elements <> 0)) (PreH2 : (0 <= num_elements)) (PreH3 : (0 <= kk)) (PreH4 : (kk = (num_elements_pre - num_elements ))) (PreH5 : (num_elements_pre < 8)) (PreH6 : ((Zlength (V)) = 8)) (PreH7 : ((Zlength (L)) = n)) (PreH8 : (0 <= idx)) (PreH9 : ((idx + num_elements_pre ) <= n)) (PreH10 : (input = (base + ((idx + kk ) * sizeof(FLOAT) ) ))) (PreH11 : (num_elements_pre < 8)) (PreH12 : (0 <= n)) (PreH13 : ((Zlength (L)) = n)) (PreH14 : ((Zlength (V)) = 8)) (PreH15 : (0 <= num_elements_pre)) (PreH16 : (num_elements_pre < 8)) (PreH17 : (0 <= idx)) (PreH18 : ((idx + num_elements_pre ) <= n)) (PreH19 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (UndefStructPred__m256 ( &( "vt" ) ) )
  **  (FloatArray.full base (idx + kk ) (sublist (0) ((idx + kk )) (L)) )
  **  (FloatArray.full input ((n - idx ) - kk ) (sublist ((idx + kk )) (n) (L)) )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 (avx_tail_vec (V) (L) (idx) (kk)) )
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ (0 <= ((n - idx ) - kk )) ” 
  &&  “ (0 <= (idx + kk )) ” 
  &&  “ (num_elements <> 0) ” 
  &&  “ (0 <= num_elements) ” 
  &&  “ (0 <= kk) ” 
  &&  “ (kk = (num_elements_pre - num_elements )) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ ((Zlength (V)) = 8) ” 
  &&  “ ((Zlength (L)) = n) ” 
  &&  “ (0 <= idx) ” 
  &&  “ ((idx + num_elements_pre ) <= n) ” 
  &&  “ (input = (base + ((idx + kk ) * sizeof(FLOAT) ) )) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((Zlength (L)) = n) ” 
  &&  “ ((Zlength (V)) = 8) ” 
  &&  “ (0 <= num_elements_pre) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ (0 <= idx) ” 
  &&  “ ((idx + num_elements_pre ) <= n) ” 
  &&  “ (input_pre = (base + (idx * sizeof(FLOAT) ) )) ”
  &&  (((input + (0 * sizeof(FLOAT)))) # Float  |-> (Znth 0 (sublist ((idx + kk )) (n) (L)) __default_fp32))
  **  (FloatArray.missing_i input 0 0 ((n - idx ) - kk ) (sublist ((idx + kk )) (n) (L)) )
  **  (UndefStructPred__m256 ( &( "vt" ) ) )
  **  (FloatArray.full base (idx + kk ) (sublist (0) ((idx + kk )) (L)) )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 (avx_tail_vec (V) (L) (idx) (kk)) )
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
.

Definition load_tail_reduce_minmax_f32_partial_solve_wit_4 := 
forall (num_elements_pre: Z) (input_pre: Z) (qcpp_vmax_pre: Z) (max_pre: Z) (M0: fp32) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk: Z) (num_elements: Z) (PreH1 : (0 <= ((n - idx ) - kk ))) (PreH2 : (0 <= (idx + kk ))) (PreH3 : (num_elements <> 0)) (PreH4 : (0 <= num_elements)) (PreH5 : (0 <= kk)) (PreH6 : (kk = (num_elements_pre - num_elements ))) (PreH7 : (num_elements_pre < 8)) (PreH8 : ((Zlength (V)) = 8)) (PreH9 : ((Zlength (L)) = n)) (PreH10 : (0 <= idx)) (PreH11 : ((idx + num_elements_pre ) <= n)) (PreH12 : (input = (base + ((idx + kk ) * sizeof(FLOAT) ) ))) (PreH13 : (num_elements_pre < 8)) (PreH14 : (0 <= n)) (PreH15 : ((Zlength (L)) = n)) (PreH16 : ((Zlength (V)) = 8)) (PreH17 : (0 <= num_elements_pre)) (PreH18 : (num_elements_pre < 8)) (PreH19 : (0 <= idx)) (PreH20 : ((idx + num_elements_pre ) <= n)) (PreH21 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (FloatArray.full input ((n - idx ) - kk ) (sublist ((idx + kk )) (n) (L)) )
  **  (UndefStructPred__m256 ( &( "vt" ) ) )
  **  (FloatArray.full base (idx + kk ) (sublist (0) ((idx + kk )) (L)) )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 (avx_tail_vec (V) (L) (idx) (kk)) )
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ (0 <= ((n - idx ) - kk )) ” 
  &&  “ (0 <= (idx + kk )) ” 
  &&  “ (num_elements <> 0) ” 
  &&  “ (0 <= num_elements) ” 
  &&  “ (0 <= kk) ” 
  &&  “ (kk = (num_elements_pre - num_elements )) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ ((Zlength (V)) = 8) ” 
  &&  “ ((Zlength (L)) = n) ” 
  &&  “ (0 <= idx) ” 
  &&  “ ((idx + num_elements_pre ) <= n) ” 
  &&  “ (input = (base + ((idx + kk ) * sizeof(FLOAT) ) )) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((Zlength (L)) = n) ” 
  &&  “ ((Zlength (V)) = 8) ” 
  &&  “ (0 <= num_elements_pre) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ (0 <= idx) ” 
  &&  “ ((idx + num_elements_pre ) <= n) ” 
  &&  “ (input_pre = (base + (idx * sizeof(FLOAT) ) )) ”
  &&  (UIntArray.undef_full &(( &( "vt" ) )->ₛ "s") 8 )
  **  (FloatArray.full input ((n - idx ) - kk ) (sublist ((idx + kk )) (n) (L)) )
  **  (FloatArray.full base (idx + kk ) (sublist (0) ((idx + kk )) (L)) )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 (avx_tail_vec (V) (L) (idx) (kk)) )
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
.

Definition load_tail_reduce_minmax_f32_partial_solve_wit_5 := 
forall (num_elements_pre: Z) (input_pre: Z) (qcpp_vmax_pre: Z) (max_pre: Z) (M0: fp32) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk: Z) (num_elements: Z)  __default_fp32 (PreH1 : (0 <= ((n - idx ) - kk ))) (PreH2 : (0 <= (idx + kk ))) (PreH3 : (num_elements <> 0)) (PreH4 : (0 <= num_elements)) (PreH5 : (0 <= kk)) (PreH6 : (kk = (num_elements_pre - num_elements ))) (PreH7 : (num_elements_pre < 8)) (PreH8 : ((Zlength (V)) = 8)) (PreH9 : ((Zlength (L)) = n)) (PreH10 : (0 <= idx)) (PreH11 : ((idx + num_elements_pre ) <= n)) (PreH12 : (input = (base + ((idx + kk ) * sizeof(FLOAT) ) ))) (PreH13 : (num_elements_pre < 8)) (PreH14 : (0 <= n)) (PreH15 : ((Zlength (L)) = n)) (PreH16 : ((Zlength (V)) = 8)) (PreH17 : (0 <= num_elements_pre)) (PreH18 : (num_elements_pre < 8)) (PreH19 : (0 <= idx)) (PreH20 : ((idx + num_elements_pre ) <= n)) (PreH21 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (UndefStructPred__m256 ( &( "qcpv_t3" ) ) )
  **  (UIntArray.full &(( &( "vt" ) )->ₛ "s") 8 (avx_set1_list ((Znth 0 (sublist ((idx + kk )) (n) (L)) __default_fp32))) )
  **  (FloatArray.full input ((n - idx ) - kk ) (sublist ((idx + kk )) (n) (L)) )
  **  (FloatArray.full base (idx + kk ) (sublist (0) ((idx + kk )) (L)) )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 (avx_tail_vec (V) (L) (idx) (kk)) )
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ (0 <= ((n - idx ) - kk )) ” 
  &&  “ (0 <= (idx + kk )) ” 
  &&  “ (num_elements <> 0) ” 
  &&  “ (0 <= num_elements) ” 
  &&  “ (0 <= kk) ” 
  &&  “ (kk = (num_elements_pre - num_elements )) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ ((Zlength (V)) = 8) ” 
  &&  “ ((Zlength (L)) = n) ” 
  &&  “ (0 <= idx) ” 
  &&  “ ((idx + num_elements_pre ) <= n) ” 
  &&  “ (input = (base + ((idx + kk ) * sizeof(FLOAT) ) )) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((Zlength (L)) = n) ” 
  &&  “ ((Zlength (V)) = 8) ” 
  &&  “ (0 <= num_elements_pre) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ (0 <= idx) ” 
  &&  “ ((idx + num_elements_pre ) <= n) ” 
  &&  “ (input_pre = (base + (idx * sizeof(FLOAT) ) )) ”
  &&  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 (avx_tail_vec (V) (L) (idx) (kk)) )
  **  (UIntArray.full &(( &( "vt" ) )->ₛ "s") 8 (avx_set1_list ((Znth 0 (sublist ((idx + kk )) (n) (L)) __default_fp32))) )
  **  (UIntArray.undef_full &(( &( "qcpv_t3" ) )->ₛ "s") 8 )
  **  (FloatArray.full input ((n - idx ) - kk ) (sublist ((idx + kk )) (n) (L)) )
  **  (FloatArray.full base (idx + kk ) (sublist (0) ((idx + kk )) (L)) )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
.

Definition load_tail_reduce_minmax_f32_partial_solve_wit_6 := 
forall (num_elements_pre: Z) (input_pre: Z) (qcpp_vmax_pre: Z) (max_pre: Z) (M0: fp32) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk: Z) (num_elements: Z)  __default_fp32 (PreH1 : (0 <= ((n - idx ) - kk ))) (PreH2 : (0 <= (idx + kk ))) (PreH3 : (num_elements <> 0)) (PreH4 : (0 <= num_elements)) (PreH5 : (0 <= kk)) (PreH6 : (kk = (num_elements_pre - num_elements ))) (PreH7 : (num_elements_pre < 8)) (PreH8 : ((Zlength (V)) = 8)) (PreH9 : ((Zlength (L)) = n)) (PreH10 : (0 <= idx)) (PreH11 : ((idx + num_elements_pre ) <= n)) (PreH12 : (input = (base + ((idx + kk ) * sizeof(FLOAT) ) ))) (PreH13 : (num_elements_pre < 8)) (PreH14 : (0 <= n)) (PreH15 : ((Zlength (L)) = n)) (PreH16 : ((Zlength (V)) = 8)) (PreH17 : (0 <= num_elements_pre)) (PreH18 : (num_elements_pre < 8)) (PreH19 : (0 <= idx)) (PreH20 : ((idx + num_elements_pre ) <= n)) (PreH21 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 (avx_tail_vec (V) (L) (idx) (kk)) )
  **  (UIntArray.full &(( &( "vt" ) )->ₛ "s") 8 (avx_set1_list ((Znth 0 (sublist ((idx + kk )) (n) (L)) __default_fp32))) )
  **  (UIntArray.full &(( &( "qcpv_t3" ) )->ₛ "s") 8 (avx_max256_list ((avx_tail_vec (V) (L) (idx) (kk))) ((avx_set1_list ((Znth 0 (sublist ((idx + kk )) (n) (L)) __default_fp32))))) )
  **  (FloatArray.full input ((n - idx ) - kk ) (sublist ((idx + kk )) (n) (L)) )
  **  (FloatArray.full base (idx + kk ) (sublist (0) ((idx + kk )) (L)) )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ (0 <= ((n - idx ) - kk )) ” 
  &&  “ (0 <= (idx + kk )) ” 
  &&  “ (num_elements <> 0) ” 
  &&  “ (0 <= num_elements) ” 
  &&  “ (0 <= kk) ” 
  &&  “ (kk = (num_elements_pre - num_elements )) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ ((Zlength (V)) = 8) ” 
  &&  “ ((Zlength (L)) = n) ” 
  &&  “ (0 <= idx) ” 
  &&  “ ((idx + num_elements_pre ) <= n) ” 
  &&  “ (input = (base + ((idx + kk ) * sizeof(FLOAT) ) )) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((Zlength (L)) = n) ” 
  &&  “ ((Zlength (V)) = 8) ” 
  &&  “ (0 <= num_elements_pre) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ (0 <= idx) ” 
  &&  “ ((idx + num_elements_pre ) <= n) ” 
  &&  “ (input_pre = (base + (idx * sizeof(FLOAT) ) )) ”
  &&  (UIntArray.undef_full &(( &( "vmax" ) )->ₛ "s") 8 )
  **  (UIntArray.full &(( &( "qcpv_t3" ) )->ₛ "s") 8 (avx_max256_list ((avx_tail_vec (V) (L) (idx) (kk))) ((avx_set1_list ((Znth 0 (sublist ((idx + kk )) (n) (L)) __default_fp32))))) )
  **  (UIntArray.full &(( &( "vt" ) )->ₛ "s") 8 (avx_set1_list ((Znth 0 (sublist ((idx + kk )) (n) (L)) __default_fp32))) )
  **  (FloatArray.full input ((n - idx ) - kk ) (sublist ((idx + kk )) (n) (L)) )
  **  (FloatArray.full base (idx + kk ) (sublist (0) ((idx + kk )) (L)) )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
.

Definition load_tail_reduce_minmax_f32_partial_solve_wit_7_pure := 
(
forall (num_elements_pre: Z) (input_pre: Z) (qcpp_vmax_pre: Z) (max_pre: Z) (M0: fp32) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk: Z) (num_elements: Z) (PreH1 : (num_elements = 0)) (PreH2 : (0 <= num_elements)) (PreH3 : (0 <= kk)) (PreH4 : (kk = (num_elements_pre - num_elements ))) (PreH5 : (num_elements_pre < 8)) (PreH6 : ((Zlength (V)) = 8)) (PreH7 : ((Zlength (L)) = n)) (PreH8 : (0 <= idx)) (PreH9 : ((idx + num_elements_pre ) <= n)) (PreH10 : (input = (base + ((idx + kk ) * sizeof(FLOAT) ) ))) (PreH11 : (num_elements_pre < 8)) (PreH12 : (0 <= n)) (PreH13 : ((Zlength (L)) = n)) (PreH14 : ((Zlength (V)) = 8)) (PreH15 : (0 <= num_elements_pre)) (PreH16 : (num_elements_pre < 8)) (PreH17 : (0 <= idx)) (PreH18 : ((idx + num_elements_pre ) <= n)) (PreH19 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  ((( &( "num_elements" ) )) # UInt64  |-> num_elements)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "max" ) )) # Ptr  |-> max_pre)
  **  ((( &( "qcpp_vmax" ) )) # Ptr  |-> qcpp_vmax_pre)
  **  (FloatArray.full base (idx + kk ) (sublist (0) ((idx + kk )) (L)) )
  **  (FloatArray.full input ((n - idx ) - kk ) (sublist ((idx + kk )) (n) (L)) )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 (avx_tail_vec (V) (L) (idx) (kk)) )
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ ((Zlength ((avx_tail_vec (V) (L) (idx) (kk)))) = 8) ” 
  &&  “ ((Zlength ((avx_tail_vec (V) (L) (idx) ((num_elements_pre - num_elements ))))) = 8) ”
) \/
(
forall (num_elements_pre: Z) (input_pre: Z) (qcpp_vmax_pre: Z) (max_pre: Z) (M0: fp32) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk: Z) (num_elements: Z) (PreH1 : (num_elements <= UINT64_MAX)) (PreH2 : (num_elements >= 0)) (PreH3 : (0 <= ((n - idx ) - kk ))) (PreH4 : (0 <= (idx + kk ))) (PreH5 : (num_elements = 0)) (PreH6 : (0 <= num_elements)) (PreH7 : (0 <= kk)) (PreH8 : (kk = (num_elements_pre - num_elements ))) (PreH9 : (num_elements_pre < 8)) (PreH10 : ((Zlength (V)) = 8)) (PreH11 : ((Zlength (L)) = n)) (PreH12 : (0 <= idx)) (PreH13 : ((idx + num_elements_pre ) <= n)) (PreH14 : (input = (base + ((idx + kk ) * sizeof(FLOAT) ) ))) (PreH15 : (num_elements_pre < 8)) (PreH16 : (0 <= n)) (PreH17 : ((Zlength (L)) = n)) (PreH18 : ((Zlength (V)) = 8)) (PreH19 : (0 <= num_elements_pre)) (PreH20 : (num_elements_pre < 8)) (PreH21 : (0 <= idx)) (PreH22 : ((idx + num_elements_pre ) <= n)) (PreH23 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  ((( &( "num_elements" ) )) # UInt64  |-> num_elements)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "max" ) )) # Ptr  |-> max_pre)
  **  ((( &( "qcpp_vmax" ) )) # Ptr  |-> qcpp_vmax_pre)
  **  (FloatArray.full base (idx + kk ) (sublist (0) ((idx + kk )) (L)) )
  **  (FloatArray.full input ((n - idx ) - kk ) (sublist ((idx + kk )) (n) (L)) )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 (avx_tail_vec (V) (L) (idx) (kk)) )
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ ((Zlength ((avx_tail_vec (V) (L) (idx) ((num_elements_pre - 0 ))))) = 8) ” 
  &&  “ ((Zlength ((avx_tail_vec (V) (L) (idx) ((num_elements_pre - num_elements ))))) = 8) ”
).

Definition load_tail_reduce_minmax_f32_partial_solve_wit_7_pure_split_goal_1 := 
forall (num_elements_pre: Z) (input_pre: Z) (qcpp_vmax_pre: Z) (max_pre: Z) (M0: fp32) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk: Z) (num_elements: Z) (PreH1 : (num_elements <= UINT64_MAX)) (PreH2 : (num_elements >= 0)) (PreH3 : (0 <= ((n - idx ) - kk ))) (PreH4 : (0 <= (idx + kk ))) (PreH5 : (num_elements = 0)) (PreH6 : (0 <= num_elements)) (PreH7 : (0 <= kk)) (PreH8 : (kk = (num_elements_pre - num_elements ))) (PreH9 : (num_elements_pre < 8)) (PreH10 : ((Zlength (V)) = 8)) (PreH11 : ((Zlength (L)) = n)) (PreH12 : (0 <= idx)) (PreH13 : ((idx + num_elements_pre ) <= n)) (PreH14 : (input = (base + ((idx + kk ) * sizeof(FLOAT) ) ))) (PreH15 : (num_elements_pre < 8)) (PreH16 : (0 <= n)) (PreH17 : ((Zlength (L)) = n)) (PreH18 : ((Zlength (V)) = 8)) (PreH19 : (0 <= num_elements_pre)) (PreH20 : (num_elements_pre < 8)) (PreH21 : (0 <= idx)) (PreH22 : ((idx + num_elements_pre ) <= n)) (PreH23 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  ((( &( "num_elements" ) )) # UInt64  |-> num_elements)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "max" ) )) # Ptr  |-> max_pre)
  **  ((( &( "qcpp_vmax" ) )) # Ptr  |-> qcpp_vmax_pre)
  **  (FloatArray.full base (idx + kk ) (sublist (0) ((idx + kk )) (L)) )
  **  (FloatArray.full input ((n - idx ) - kk ) (sublist ((idx + kk )) (n) (L)) )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 (avx_tail_vec (V) (L) (idx) (kk)) )
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ ((Zlength ((avx_tail_vec (V) (L) (idx) ((num_elements_pre - 0 ))))) = 8) ”
.

Definition load_tail_reduce_minmax_f32_partial_solve_wit_7_pure_split_goal_2 := 
forall (num_elements_pre: Z) (input_pre: Z) (qcpp_vmax_pre: Z) (max_pre: Z) (M0: fp32) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk: Z) (num_elements: Z) (PreH1 : (num_elements <= UINT64_MAX)) (PreH2 : (num_elements >= 0)) (PreH3 : (0 <= ((n - idx ) - kk ))) (PreH4 : (0 <= (idx + kk ))) (PreH5 : (num_elements = 0)) (PreH6 : (0 <= num_elements)) (PreH7 : (0 <= kk)) (PreH8 : (kk = (num_elements_pre - num_elements ))) (PreH9 : (num_elements_pre < 8)) (PreH10 : ((Zlength (V)) = 8)) (PreH11 : ((Zlength (L)) = n)) (PreH12 : (0 <= idx)) (PreH13 : ((idx + num_elements_pre ) <= n)) (PreH14 : (input = (base + ((idx + kk ) * sizeof(FLOAT) ) ))) (PreH15 : (num_elements_pre < 8)) (PreH16 : (0 <= n)) (PreH17 : ((Zlength (L)) = n)) (PreH18 : ((Zlength (V)) = 8)) (PreH19 : (0 <= num_elements_pre)) (PreH20 : (num_elements_pre < 8)) (PreH21 : (0 <= idx)) (PreH22 : ((idx + num_elements_pre ) <= n)) (PreH23 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  ((( &( "num_elements" ) )) # UInt64  |-> num_elements)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "max" ) )) # Ptr  |-> max_pre)
  **  ((( &( "qcpp_vmax" ) )) # Ptr  |-> qcpp_vmax_pre)
  **  (FloatArray.full base (idx + kk ) (sublist (0) ((idx + kk )) (L)) )
  **  (FloatArray.full input ((n - idx ) - kk ) (sublist ((idx + kk )) (n) (L)) )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 (avx_tail_vec (V) (L) (idx) (kk)) )
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ ((Zlength ((avx_tail_vec (V) (L) (idx) ((num_elements_pre - num_elements ))))) = 8) ”
.

Definition load_tail_reduce_minmax_f32_partial_solve_wit_7_aux := 
forall (num_elements_pre: Z) (input_pre: Z) (qcpp_vmax_pre: Z) (max_pre: Z) (M0: fp32) (V: (@list Z)) (L: (@list fp32)) (idx: Z) (n: Z) (base: Z) (input: Z) (kk: Z) (num_elements: Z) (PreH1 : (num_elements = 0)) (PreH2 : (0 <= num_elements)) (PreH3 : (0 <= kk)) (PreH4 : (kk = (num_elements_pre - num_elements ))) (PreH5 : (num_elements_pre < 8)) (PreH6 : ((Zlength (V)) = 8)) (PreH7 : ((Zlength (L)) = n)) (PreH8 : (0 <= idx)) (PreH9 : ((idx + num_elements_pre ) <= n)) (PreH10 : (input = (base + ((idx + kk ) * sizeof(FLOAT) ) ))) (PreH11 : (num_elements_pre < 8)) (PreH12 : (0 <= n)) (PreH13 : ((Zlength (L)) = n)) (PreH14 : ((Zlength (V)) = 8)) (PreH15 : (0 <= num_elements_pre)) (PreH16 : (num_elements_pre < 8)) (PreH17 : (0 <= idx)) (PreH18 : ((idx + num_elements_pre ) <= n)) (PreH19 : (input_pre = (base + (idx * sizeof(FLOAT) ) ))) ,
  (FloatArray.full base (idx + kk ) (sublist (0) ((idx + kk )) (L)) )
  **  (FloatArray.full input ((n - idx ) - kk ) (sublist ((idx + kk )) (n) (L)) )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 (avx_tail_vec (V) (L) (idx) (kk)) )
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
|--
  “ ((Zlength ((avx_tail_vec (V) (L) (idx) (kk)))) = 8) ” 
  &&  “ ((Zlength ((avx_tail_vec (V) (L) (idx) ((num_elements_pre - num_elements ))))) = 8) ” 
  &&  “ (0 <= ((n - idx ) - kk )) ” 
  &&  “ (0 <= (idx + kk )) ” 
  &&  “ (num_elements = 0) ” 
  &&  “ (0 <= num_elements) ” 
  &&  “ (0 <= kk) ” 
  &&  “ (kk = (num_elements_pre - num_elements )) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ ((Zlength (V)) = 8) ” 
  &&  “ ((Zlength (L)) = n) ” 
  &&  “ (0 <= idx) ” 
  &&  “ ((idx + num_elements_pre ) <= n) ” 
  &&  “ (input = (base + ((idx + kk ) * sizeof(FLOAT) ) )) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((Zlength (L)) = n) ” 
  &&  “ ((Zlength (V)) = 8) ” 
  &&  “ (0 <= num_elements_pre) ” 
  &&  “ (num_elements_pre < 8) ” 
  &&  “ (0 <= idx) ” 
  &&  “ ((idx + num_elements_pre ) <= n) ” 
  &&  “ (input_pre = (base + (idx * sizeof(FLOAT) ) )) ”
  &&  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 8 (avx_tail_vec (V) (L) (idx) (kk)) )
  **  (FloatArray.full base (idx + kk ) (sublist (0) ((idx + kk )) (L)) )
  **  (FloatArray.full input ((n - idx ) - kk ) (sublist ((idx + kk )) (n) (L)) )
  **  ((max_pre) # Float  |-> M0)
  **  (UIntArray.full &((qcpp_vmax_pre)  # "__m256" ->ₛ "s") 8 V )
.

Definition load_tail_reduce_minmax_f32_partial_solve_wit_7 := load_tail_reduce_minmax_f32_partial_solve_wit_7_pure -> load_tail_reduce_minmax_f32_partial_solve_wit_7_aux.

(*----- Function xnn_f32_rmax_ukernel__avx_u32_acc4 -----*)

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_1 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (0 < batch_pre)) (PreH2 : ((batch_pre % ( 4 ) ) = 0)) (PreH3 : (input_pre <> 0)) (PreH4 : (output_pre <> 0)) (PreH5 : (no_nan Init )) (PreH6 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH7 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_2 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (batch_pre = 0)) (PreH2 : (0 < batch_pre)) (PreH3 : ((batch_pre % ( 4 ) ) = 0)) (PreH4 : (input_pre <> 0)) (PreH5 : (output_pre <> 0)) (PreH6 : (no_nan Init )) (PreH7 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH8 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ False ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_3 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (0 <= (Z.shiftr batch_pre 2))) (PreH2 : (batch_pre <> 0)) (PreH3 : (0 < batch_pre)) (PreH4 : ((batch_pre % ( 4 ) ) = 0)) (PreH5 : (input_pre <> 0)) (PreH6 : (output_pre <> 0)) (PreH7 : (no_nan Init )) (PreH8 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH9 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (sizeof(FLOAT) <> 0) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_4 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (0 <= (Z.shiftr batch_pre 2))) (PreH2 : (batch_pre <> 0)) (PreH3 : (0 < batch_pre)) (PreH4 : ((batch_pre % ( 4 ) ) = 0)) (PreH5 : (input_pre <> 0)) (PreH6 : (output_pre <> 0)) (PreH7 : (no_nan Init )) (PreH8 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH9 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_5 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : ((batch_pre % ( sizeof(FLOAT) ) ) <> 0)) (PreH2 : (0 <= (Z.shiftr batch_pre 2))) (PreH3 : (batch_pre <> 0)) (PreH4 : (0 < batch_pre)) (PreH5 : ((batch_pre % ( 4 ) ) = 0)) (PreH6 : (input_pre <> 0)) (PreH7 : (output_pre <> 0)) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ False ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_6 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH2 : (0 <= (Z.shiftr batch_pre 2))) (PreH3 : (batch_pre <> 0)) (PreH4 : (0 < batch_pre)) (PreH5 : ((batch_pre % ( 4 ) ) = 0)) (PreH6 : (input_pre <> 0)) (PreH7 : (output_pre <> 0)) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_7 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (input_pre = 0)) (PreH2 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH3 : (0 <= (Z.shiftr batch_pre 2))) (PreH4 : (batch_pre <> 0)) (PreH5 : (0 < batch_pre)) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_pre <> 0)) (PreH8 : (output_pre <> 0)) (PreH9 : (no_nan Init )) (PreH10 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH11 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ False ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_8 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (input_pre <> 0)) (PreH2 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH3 : (0 <= (Z.shiftr batch_pre 2))) (PreH4 : (batch_pre <> 0)) (PreH5 : (0 < batch_pre)) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_pre <> 0)) (PreH8 : (output_pre <> 0)) (PreH9 : (no_nan Init )) (PreH10 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH11 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_9 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre = 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ False ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_10 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vmax0" ) ) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_11 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (0 <= batch)) (PreH2 : (batch <= batch_pre)) (PreH3 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH4 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH8 : ((batch_pre % ( 4 ) ) = 0)) (PreH9 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH13 : (output_pre <> 0)) (PreH14 : (input_pre <> 0)) (PreH15 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH16 : (0 <= (Z.shiftr batch_pre 2))) (PreH17 : (batch_pre <> 0)) (PreH18 : (0 < batch_pre)) (PreH19 : ((batch_pre % ( 4 ) ) = 0)) (PreH20 : (input_pre <> 0)) (PreH21 : (output_pre <> 0)) (PreH22 : (no_nan Init )) (PreH23 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH24 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_12 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt0" ) ) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_13 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt1" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (8 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 8) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_14 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt2" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (16 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 16) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_15 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt3" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (24 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 24) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_16 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt3" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))) )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_17 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 (avx_max256_list (V3) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))))) )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 (avx_max256_list (V2) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))))) )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 (avx_max256_list (V1) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))))) )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))))) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> (input + (32 * sizeof(FLOAT))))
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_18 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input_2: Z) (V0_2: (@list Z)) (batch_2: Z) (PreH1 : (0 <= batch_2)) (PreH2 : (batch_2 <= batch_pre)) (PreH3 : (((batch_pre - batch_2 ) % ( 32 ) ) = 0)) (PreH4 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 8 0 V0_2 )) (PreH5 : ((batch_pre % ( 4 ) ) = 0)) (PreH6 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH7 : (no_nan Init )) (PreH8 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH9 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH10 : (batch < (32 * sizeof(FLOAT) ))) (PreH11 : (0 <= batch)) (PreH12 : (batch <= batch_pre)) (PreH13 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH14 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH15 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH16 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH18 : ((batch_pre % ( 4 ) ) = 0)) (PreH19 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH20 : (no_nan Init )) (PreH21 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH22 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH23 : (output_pre <> 0)) (PreH24 : (input_pre <> 0)) (PreH25 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH26 : (0 <= (Z.shiftr batch_pre 2))) (PreH27 : (batch_pre <> 0)) (PreH28 : (0 < batch_pre)) (PreH29 : ((batch_pre % ( 4 ) ) = 0)) (PreH30 : (input_pre <> 0)) (PreH31 : (output_pre <> 0)) (PreH32 : (no_nan Init )) (PreH33 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH34 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_2)
  **  ((( &( "input" ) )) # Ptr  |-> input_2)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0_2 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (8 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 8) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_19 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input_2: Z) (V0_2: (@list Z)) (batch_2: Z) (PreH1 : (batch_2 >= (8 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch_2)) (PreH3 : (batch_2 <= batch_pre)) (PreH4 : (((batch_pre - batch_2 ) % ( 32 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 8 0 V0_2 )) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH11 : (batch < (32 * sizeof(FLOAT) ))) (PreH12 : (0 <= batch)) (PreH13 : (batch <= batch_pre)) (PreH14 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH15 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH16 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH19 : ((batch_pre % ( 4 ) ) = 0)) (PreH20 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH23 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (no_nan Init )) (PreH34 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH35 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) ((Z.shiftr (batch_pre - batch_2 ) 2))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_2)
  **  ((( &( "input" ) )) # Ptr  |-> input_2)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0_2 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (8 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 8) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_20 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input_2: Z) (V0_2: (@list Z)) (batch_2: Z) (PreH1 : (batch_2 >= (8 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch_2)) (PreH3 : (batch_2 <= batch_pre)) (PreH4 : (((batch_pre - batch_2 ) % ( 32 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 8 0 V0_2 )) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH11 : (batch < (32 * sizeof(FLOAT) ))) (PreH12 : (0 <= batch)) (PreH13 : (batch <= batch_pre)) (PreH14 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH15 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH16 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH19 : ((batch_pre % ( 4 ) ) = 0)) (PreH20 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH23 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (no_nan Init )) (PreH34 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH35 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0_2) ((avx_loadu_ps_list (X) ((Z.shiftr (batch_pre - batch_2 ) 2))))) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_2)
  **  ((( &( "input" ) )) # Ptr  |-> (input_2 + (8 * sizeof(FLOAT))))
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (8 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 8) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_21 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input_2: Z) (V0_2: (@list Z)) (batch_2: Z) (PreH1 : (batch_2 < (8 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch_2)) (PreH3 : (batch_2 <= batch_pre)) (PreH4 : (((batch_pre - batch_2 ) % ( 32 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 8 0 V0_2 )) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH11 : (batch < (32 * sizeof(FLOAT) ))) (PreH12 : (0 <= batch)) (PreH13 : (batch <= batch_pre)) (PreH14 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH15 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH16 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH19 : ((batch_pre % ( 4 ) ) = 0)) (PreH20 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH23 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (no_nan Init )) (PreH34 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH35 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_2)
  **  ((( &( "input" ) )) # Ptr  |-> input_2)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0_2 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (2 <= 63) ” 
  &&  “ (0 <= 2) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_22 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input_2: Z) (V0_2: (@list Z)) (batch_2: Z) (PreH1 : (batch_2 < (8 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch_2)) (PreH3 : (batch_2 <= batch_pre)) (PreH4 : (((batch_pre - batch_2 ) % ( 32 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 8 0 V0_2 )) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH11 : (batch < (32 * sizeof(FLOAT) ))) (PreH12 : (0 <= batch)) (PreH13 : (batch <= batch_pre)) (PreH14 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH15 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH16 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH19 : ((batch_pre % ( 4 ) ) = 0)) (PreH20 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH23 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (no_nan Init )) (PreH34 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH35 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_2)
  **  ((( &( "input" ) )) # Ptr  |-> input_2)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0_2 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_23 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input_2: Z) (V0_2: (@list Z)) (batch_2: Z) (PreH1 : (batch_2 < (8 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch_2)) (PreH3 : (batch_2 <= batch_pre)) (PreH4 : (((batch_pre - batch_2 ) % ( 32 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 8 0 V0_2 )) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH11 : (batch < (32 * sizeof(FLOAT) ))) (PreH12 : (0 <= batch)) (PreH13 : (batch <= batch_pre)) (PreH14 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH15 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH16 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH19 : ((batch_pre % ( 4 ) ) = 0)) (PreH20 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH23 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (no_nan Init )) (PreH34 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH35 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_2)
  **  ((( &( "input" ) )) # Ptr  |-> input_2)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0_2 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_1 := 
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_set1_list (Init)) )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 (avx_set1_list (Init)) )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 (avx_set1_list (Init)) )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 (avx_set1_list (Init)) )
  **  (((output_pre + (0 * sizeof(FLOAT)))) # Float  |-> Init)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
|--
  EX (V3: (@list Z))  (V2: (@list Z))  (V1: (@list Z))  (V0: (@list Z)) ,
  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <= batch_pre) ” 
  &&  “ (((batch_pre - batch_pre ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_pre ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_pre ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_pre ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_pre ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre = (input_pre + ((Z.shiftr (batch_pre - batch_pre ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
) \/
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  TT && emp 
|--
  “ (input_pre = (input_pre + ((Z.shiftr (batch_pre - batch_pre ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_pre ) 2) 32 24 (avx_set1_list (Init)) ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_pre ) 2) 32 16 (avx_set1_list (Init)) ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_pre ) 2) 32 8 (avx_set1_list (Init)) ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_pre ) 2) 32 0 (avx_set1_list (Init)) ) ” 
  &&  “ (((batch_pre - batch_pre ) % ( 128 ) ) = 0) ”
  &&  emp
).

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_1_split_goal_1 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (input_pre = (input_pre + ((Z.shiftr (batch_pre - batch_pre ) 2) * sizeof(FLOAT))))
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_1_split_goal_2 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_pre ) 2) 32 24 (avx_set1_list (Init)) )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_1_split_goal_3 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_pre ) 2) 32 16 (avx_set1_list (Init)) )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_1_split_goal_4 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_pre ) 2) 32 8 (avx_set1_list (Init)) )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_1_split_goal_5 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_pre ) 2) 32 0 (avx_set1_list (Init)) )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_1_split_goal_6 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (((batch_pre - batch_pre ) % ( 128 ) ) = 0)
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_2 := 
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (V0_2: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0_2 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1_2 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2_2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3_2 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 (avx_max256_list (V3_2) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))))) )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 (avx_max256_list (V2_2) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))))) )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 (avx_max256_list (V1_2) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))))) )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0_2) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))))) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  EX (V3: (@list Z))  (V2: (@list Z))  (V1: (@list Z))  (V0: (@list Z)) ,
  “ (0 <= (batch - (32 * sizeof(FLOAT) ) )) ” 
  &&  “ ((batch - (32 * sizeof(FLOAT) ) ) <= batch_pre) ” 
  &&  “ (((batch_pre - (batch - (32 * sizeof(FLOAT) ) ) ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - (batch - (32 * sizeof(FLOAT) ) ) ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - (batch - (32 * sizeof(FLOAT) ) ) ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - (batch - (32 * sizeof(FLOAT) ) ) ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - (batch - (32 * sizeof(FLOAT) ) ) ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ ((input + (32 * sizeof(FLOAT))) = (input_pre + ((Z.shiftr (batch_pre - (batch - (32 * sizeof(FLOAT) ) ) ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
) \/
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (V0_2: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0_2 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1_2 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2_2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3_2 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  TT && emp 
|--
  “ ((input + (32 * sizeof(FLOAT))) = (input_pre + ((Z.shiftr (batch_pre - (batch - (32 * sizeof(FLOAT) ) ) ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - (batch - (32 * sizeof(FLOAT) ) ) ) 2) 32 24 (avx_max256_list (V3_2) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))))) ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - (batch - (32 * sizeof(FLOAT) ) ) ) 2) 32 16 (avx_max256_list (V2_2) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))))) ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - (batch - (32 * sizeof(FLOAT) ) ) ) 2) 32 8 (avx_max256_list (V1_2) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))))) ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - (batch - (32 * sizeof(FLOAT) ) ) ) 2) 32 0 (avx_max256_list (V0_2) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))))) ) ” 
  &&  “ (((batch_pre - (batch - (32 * sizeof(FLOAT) ) ) ) % ( 128 ) ) = 0) ”
  &&  emp
).

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_2_split_goal_1 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (V0_2: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0_2 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1_2 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2_2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3_2 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((input + (32 * sizeof(FLOAT))) = (input_pre + ((Z.shiftr (batch_pre - (batch - (32 * sizeof(FLOAT) ) ) ) 2) * sizeof(FLOAT))))
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_2_split_goal_2 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (V0_2: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0_2 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1_2 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2_2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3_2 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - (batch - (32 * sizeof(FLOAT) ) ) ) 2) 32 24 (avx_max256_list (V3_2) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))))) )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_2_split_goal_3 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (V0_2: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0_2 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1_2 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2_2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3_2 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - (batch - (32 * sizeof(FLOAT) ) ) ) 2) 32 16 (avx_max256_list (V2_2) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))))) )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_2_split_goal_4 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (V0_2: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0_2 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1_2 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2_2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3_2 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - (batch - (32 * sizeof(FLOAT) ) ) ) 2) 32 8 (avx_max256_list (V1_2) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))))) )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_2_split_goal_5 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (V0_2: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0_2 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1_2 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2_2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3_2 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - (batch - (32 * sizeof(FLOAT) ) ) ) 2) 32 0 (avx_max256_list (V0_2) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))))) )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_2_split_goal_6 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (V0_2: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0_2 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1_2 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2_2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3_2 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (((batch_pre - (batch - (32 * sizeof(FLOAT) ) ) ) % ( 128 ) ) = 0)
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_3 := 
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch < (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list ((avx_max256_list (V0) (V1))) ((avx_max256_list (V2) (V3)))) )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 (avx_max256_list (V2) (V3)) )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  EX (V3_2: (@list Z))  (V2_2: (@list Z))  (V1_2: (@list Z))  (V0_2: (@list Z)) ,
  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 32 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 8 0 V0_2 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch < (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0_2 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
) \/
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch < (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  TT && emp 
|--
  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 8 0 (avx_max256_list ((avx_max256_list (V0) (V1))) ((avx_max256_list (V2) (V3)))) ) ” 
  &&  “ (((batch_pre - batch ) % ( 32 ) ) = 0) ”
  &&  emp
).

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_3_split_goal_1 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch < (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 8 0 (avx_max256_list ((avx_max256_list (V0) (V1))) ((avx_max256_list (V2) (V3)))) )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_3_split_goal_2 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch < (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (((batch_pre - batch ) % ( 32 ) ) = 0)
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_4 := 
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (V3_3: (@list Z)) (V2_3: (@list Z)) (V1_3: (@list Z)) (input_2: Z) (V0_3: (@list Z)) (batch_2: Z) (PreH1 : (batch_2 >= (8 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch_2)) (PreH3 : (batch_2 <= batch_pre)) (PreH4 : (((batch_pre - batch_2 ) % ( 32 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 8 0 V0_3 )) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH11 : (batch < (32 * sizeof(FLOAT) ))) (PreH12 : (0 <= batch)) (PreH13 : (batch <= batch_pre)) (PreH14 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH15 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH16 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH19 : ((batch_pre % ( 4 ) ) = 0)) (PreH20 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH23 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (no_nan Init )) (PreH34 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH35 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0_3) ((avx_loadu_ps_list (X) ((Z.shiftr (batch_pre - batch_2 ) 2))))) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_3 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_3 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_3 )
|--
  EX (V3_2: (@list Z))  (V2_2: (@list Z))  (V1_2: (@list Z))  (V0_2: (@list Z)) ,
  “ (0 <= (batch_2 - (8 * sizeof(FLOAT) ) )) ” 
  &&  “ ((batch_2 - (8 * sizeof(FLOAT) ) ) <= batch_pre) ” 
  &&  “ (((batch_pre - (batch_2 - (8 * sizeof(FLOAT) ) ) ) % ( 32 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - (batch_2 - (8 * sizeof(FLOAT) ) ) ) 2) 8 0 V0_2 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ ((input_2 + (8 * sizeof(FLOAT))) = (input_pre + ((Z.shiftr (batch_pre - (batch_2 - (8 * sizeof(FLOAT) ) ) ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch < (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0_2 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
) \/
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (input_2: Z) (V0_3: (@list Z)) (batch_2: Z) (PreH1 : (batch_2 >= (8 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch_2)) (PreH3 : (batch_2 <= batch_pre)) (PreH4 : (((batch_pre - batch_2 ) % ( 32 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 8 0 V0_3 )) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH11 : (batch < (32 * sizeof(FLOAT) ))) (PreH12 : (0 <= batch)) (PreH13 : (batch <= batch_pre)) (PreH14 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH15 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH16 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH19 : ((batch_pre % ( 4 ) ) = 0)) (PreH20 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH23 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (no_nan Init )) (PreH34 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH35 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  TT && emp 
|--
  “ ((input_2 + (8 * sizeof(FLOAT))) = (input_pre + ((Z.shiftr (batch_pre - (batch_2 - (8 * sizeof(FLOAT) ) ) ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - (batch_2 - (8 * sizeof(FLOAT) ) ) ) 2) 8 0 (avx_max256_list (V0_3) ((avx_loadu_ps_list (X) ((Z.shiftr (batch_pre - batch_2 ) 2))))) ) ” 
  &&  “ (((batch_pre - (batch_2 - (8 * sizeof(FLOAT) ) ) ) % ( 32 ) ) = 0) ”
  &&  emp
).

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_4_split_goal_1 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (input_2: Z) (V0_3: (@list Z)) (batch_2: Z) (PreH1 : (batch_2 >= (8 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch_2)) (PreH3 : (batch_2 <= batch_pre)) (PreH4 : (((batch_pre - batch_2 ) % ( 32 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 8 0 V0_3 )) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH11 : (batch < (32 * sizeof(FLOAT) ))) (PreH12 : (0 <= batch)) (PreH13 : (batch <= batch_pre)) (PreH14 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH15 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH16 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH19 : ((batch_pre % ( 4 ) ) = 0)) (PreH20 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH23 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (no_nan Init )) (PreH34 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH35 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((input_2 + (8 * sizeof(FLOAT))) = (input_pre + ((Z.shiftr (batch_pre - (batch_2 - (8 * sizeof(FLOAT) ) ) ) 2) * sizeof(FLOAT))))
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_4_split_goal_2 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (input_2: Z) (V0_3: (@list Z)) (batch_2: Z) (PreH1 : (batch_2 >= (8 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch_2)) (PreH3 : (batch_2 <= batch_pre)) (PreH4 : (((batch_pre - batch_2 ) % ( 32 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 8 0 V0_3 )) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH11 : (batch < (32 * sizeof(FLOAT) ))) (PreH12 : (0 <= batch)) (PreH13 : (batch <= batch_pre)) (PreH14 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH15 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH16 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH19 : ((batch_pre % ( 4 ) ) = 0)) (PreH20 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH23 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (no_nan Init )) (PreH34 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH35 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - (batch_2 - (8 * sizeof(FLOAT) ) ) ) 2) 8 0 (avx_max256_list (V0_3) ((avx_loadu_ps_list (X) ((Z.shiftr (batch_pre - batch_2 ) 2))))) )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_4_split_goal_3 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (input_2: Z) (V0_3: (@list Z)) (batch_2: Z) (PreH1 : (batch_2 >= (8 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch_2)) (PreH3 : (batch_2 <= batch_pre)) (PreH4 : (((batch_pre - batch_2 ) % ( 32 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 8 0 V0_3 )) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH11 : (batch < (32 * sizeof(FLOAT) ))) (PreH12 : (0 <= batch)) (PreH13 : (batch <= batch_pre)) (PreH14 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH15 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH16 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH19 : ((batch_pre % ( 4 ) ) = 0)) (PreH20 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH23 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (no_nan Init )) (PreH34 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH35 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (((batch_pre - (batch_2 - (8 * sizeof(FLOAT) ) ) ) % ( 32 ) ) = 0)
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_return_wit_1 := 
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (input_2: Z) (V0_2: (@list Z)) (batch_2: Z) (PreH1 : (batch_2 < (8 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch_2)) (PreH3 : (batch_2 <= batch_pre)) (PreH4 : (((batch_pre - batch_2 ) % ( 32 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 8 0 V0_2 )) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH11 : (batch < (32 * sizeof(FLOAT) ))) (PreH12 : (0 <= batch)) (PreH13 : (batch <= batch_pre)) (PreH14 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH15 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH16 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH19 : ((batch_pre % ( 4 ) ) = 0)) (PreH20 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH23 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (no_nan Init )) (PreH34 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH35 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (((output_pre + (0 * sizeof(FLOAT)))) # Float  |-> (of32 ((avx_tail_red (V0_2) (X) ((Z.shiftr (batch_pre - batch_2 ) 2)) ((Z.shiftr batch_2 2))))))
|--
  EX (R: fp32) ,
  “ (fp32_eq R (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)) ) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> R)
) \/
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (input_2: Z) (V0_2: (@list Z)) (batch_2: Z) (PreH1 : (batch_2 < (8 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch_2)) (PreH3 : (batch_2 <= batch_pre)) (PreH4 : (((batch_pre - batch_2 ) % ( 32 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 8 0 V0_2 )) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH11 : (batch < (32 * sizeof(FLOAT) ))) (PreH12 : (0 <= batch)) (PreH13 : (batch <= batch_pre)) (PreH14 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH15 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH16 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH19 : ((batch_pre % ( 4 ) ) = 0)) (PreH20 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH23 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (no_nan Init )) (PreH34 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH35 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  TT && emp 
|--
  “ (fp32_eq (of32 ((avx_tail_red (V0_2) (X) ((Z.shiftr (batch_pre - batch_2 ) 2)) ((Z.shiftr batch_2 2))))) (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)) ) ”
  &&  emp
).

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_return_wit_1_split_goal_1 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (input_2: Z) (V0_2: (@list Z)) (batch_2: Z) (PreH1 : (batch_2 < (8 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch_2)) (PreH3 : (batch_2 <= batch_pre)) (PreH4 : (((batch_pre - batch_2 ) % ( 32 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 8 0 V0_2 )) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH11 : (batch < (32 * sizeof(FLOAT) ))) (PreH12 : (0 <= batch)) (PreH13 : (batch <= batch_pre)) (PreH14 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH15 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH16 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH19 : ((batch_pre % ( 4 ) ) = 0)) (PreH20 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH23 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (no_nan Init )) (PreH34 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH35 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (fp32_eq (of32 ((avx_tail_red (V0_2) (X) ((Z.shiftr (batch_pre - batch_2 ) 2)) ((Z.shiftr batch_2 2))))) (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)) )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_1_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (batch_pre <> 0)) (PreH2 : (0 < batch_pre)) (PreH3 : ((batch_pre % ( 4 ) ) = 0)) (PreH4 : (input_pre <> 0)) (PreH5 : (output_pre <> 0)) (PreH6 : (no_nan Init )) (PreH7 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH8 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (1 <> 0) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_1_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (batch_pre <> 0)) (PreH2 : (0 < batch_pre)) (PreH3 : ((batch_pre % ( 4 ) ) = 0)) (PreH4 : (input_pre <> 0)) (PreH5 : (output_pre <> 0)) (PreH6 : (no_nan Init )) (PreH7 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH8 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (1 <> 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_1 := xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_1_pure -> xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_1_aux.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_2_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH2 : (0 <= (Z.shiftr batch_pre 2))) (PreH3 : (batch_pre <> 0)) (PreH4 : (0 < batch_pre)) (PreH5 : ((batch_pre % ( 4 ) ) = 0)) (PreH6 : (input_pre <> 0)) (PreH7 : (output_pre <> 0)) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (1 <> 0) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_2_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH2 : (0 <= (Z.shiftr batch_pre 2))) (PreH3 : (batch_pre <> 0)) (PreH4 : (0 < batch_pre)) (PreH5 : ((batch_pre % ( 4 ) ) = 0)) (PreH6 : (input_pre <> 0)) (PreH7 : (output_pre <> 0)) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (1 <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_2 := xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_2_pure -> xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_2_aux.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_3_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (input_pre <> 0)) (PreH2 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH3 : (0 <= (Z.shiftr batch_pre 2))) (PreH4 : (batch_pre <> 0)) (PreH5 : (0 < batch_pre)) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_pre <> 0)) (PreH8 : (output_pre <> 0)) (PreH9 : (no_nan Init )) (PreH10 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH11 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (1 <> 0) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_3_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (input_pre <> 0)) (PreH2 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH3 : (0 <= (Z.shiftr batch_pre 2))) (PreH4 : (batch_pre <> 0)) (PreH5 : (0 < batch_pre)) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_pre <> 0)) (PreH8 : (output_pre <> 0)) (PreH9 : (no_nan Init )) (PreH10 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH11 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (1 <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_3 := xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_3_pure -> xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_3_aux.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_4_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (1 <> 0) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_4_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (1 <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_4 := xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_4_pure -> xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_4_aux.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_5 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vmax0" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (((output_pre + (0 * sizeof(FLOAT)))) # Float  |-> Init)
  **  (UndefStructPred__m256 ( &( "vmax0" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_6 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (((output_pre + (0 * sizeof(FLOAT)))) # Float  |-> Init)
  **  (UndefStructPred__m256 ( &( "vmax0" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
|--
  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.undef_full &(( &( "vmax0" ) )->ₛ "s") 8 )
  **  (((output_pre + (0 * sizeof(FLOAT)))) # Float  |-> Init)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_7 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vmax1" ) ) )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_set1_list (Init)) )
  **  (((output_pre + (0 * sizeof(FLOAT)))) # Float  |-> Init)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
|--
  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.undef_full &(( &( "vmax1" ) )->ₛ "s") 8 )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_set1_list (Init)) )
  **  (((output_pre + (0 * sizeof(FLOAT)))) # Float  |-> Init)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_8 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vmax2" ) ) )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_set1_list (Init)) )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 (avx_set1_list (Init)) )
  **  (((output_pre + (0 * sizeof(FLOAT)))) # Float  |-> Init)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
|--
  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.undef_full &(( &( "vmax2" ) )->ₛ "s") 8 )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_set1_list (Init)) )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 (avx_set1_list (Init)) )
  **  (((output_pre + (0 * sizeof(FLOAT)))) # Float  |-> Init)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_9 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vmax3" ) ) )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_set1_list (Init)) )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 (avx_set1_list (Init)) )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 (avx_set1_list (Init)) )
  **  (((output_pre + (0 * sizeof(FLOAT)))) # Float  |-> Init)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
|--
  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.undef_full &(( &( "vmax3" ) )->ₛ "s") 8 )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_set1_list (Init)) )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 (avx_set1_list (Init)) )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 (avx_set1_list (Init)) )
  **  (((output_pre + (0 * sizeof(FLOAT)))) # Float  |-> Init)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_10_pure := 
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt0" ) ) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((input + (0 * sizeof(FLOAT))) = (input_pre + (((Z.shiftr (batch_pre - batch ) 2) + 0 ) * sizeof(FLOAT) ) )) ” 
  &&  “ ((((Z.shiftr (batch_pre - batch ) 2) + 0 ) + 8 ) <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (0 <= ((Z.shiftr (batch_pre - batch ) 2) + 0 )) ”
) \/
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch >= (32 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH9 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH10 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH11 : ((batch_pre % ( 4 ) ) = 0)) (PreH12 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH13 : (no_nan Init )) (PreH14 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH15 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH16 : (output_pre <> 0)) (PreH17 : (input_pre <> 0)) (PreH18 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH19 : (0 <= (Z.shiftr batch_pre 2))) (PreH20 : (batch_pre <> 0)) (PreH21 : (0 < batch_pre)) (PreH22 : ((batch_pre % ( 4 ) ) = 0)) (PreH23 : (input_pre <> 0)) (PreH24 : (output_pre <> 0)) (PreH25 : (no_nan Init )) (PreH26 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH27 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt0" ) ) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= ((Z.shiftr (batch_pre - batch ) 2) + 0 )) ” 
  &&  “ ((((Z.shiftr (batch_pre - batch ) 2) + 0 ) + 8 ) <= (Z.shiftr batch_pre 2)) ” 
  &&  “ ((input + (0 * sizeof(FLOAT))) = (input_pre + (((Z.shiftr (batch_pre - batch ) 2) + 0 ) * sizeof(FLOAT) ) )) ”
).

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_10_pure_split_goal_1 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch >= (32 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH9 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH10 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH11 : ((batch_pre % ( 4 ) ) = 0)) (PreH12 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH13 : (no_nan Init )) (PreH14 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH15 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH16 : (output_pre <> 0)) (PreH17 : (input_pre <> 0)) (PreH18 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH19 : (0 <= (Z.shiftr batch_pre 2))) (PreH20 : (batch_pre <> 0)) (PreH21 : (0 < batch_pre)) (PreH22 : ((batch_pre % ( 4 ) ) = 0)) (PreH23 : (input_pre <> 0)) (PreH24 : (output_pre <> 0)) (PreH25 : (no_nan Init )) (PreH26 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH27 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt0" ) ) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= ((Z.shiftr (batch_pre - batch ) 2) + 0 )) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_10_pure_split_goal_2 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch >= (32 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH9 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH10 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH11 : ((batch_pre % ( 4 ) ) = 0)) (PreH12 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH13 : (no_nan Init )) (PreH14 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH15 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH16 : (output_pre <> 0)) (PreH17 : (input_pre <> 0)) (PreH18 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH19 : (0 <= (Z.shiftr batch_pre 2))) (PreH20 : (batch_pre <> 0)) (PreH21 : (0 < batch_pre)) (PreH22 : ((batch_pre % ( 4 ) ) = 0)) (PreH23 : (input_pre <> 0)) (PreH24 : (output_pre <> 0)) (PreH25 : (no_nan Init )) (PreH26 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH27 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt0" ) ) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((((Z.shiftr (batch_pre - batch ) 2) + 0 ) + 8 ) <= (Z.shiftr batch_pre 2)) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_10_pure_split_goal_3 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch >= (32 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH9 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH10 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH11 : ((batch_pre % ( 4 ) ) = 0)) (PreH12 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH13 : (no_nan Init )) (PreH14 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH15 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH16 : (output_pre <> 0)) (PreH17 : (input_pre <> 0)) (PreH18 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH19 : (0 <= (Z.shiftr batch_pre 2))) (PreH20 : (batch_pre <> 0)) (PreH21 : (0 < batch_pre)) (PreH22 : ((batch_pre % ( 4 ) ) = 0)) (PreH23 : (input_pre <> 0)) (PreH24 : (output_pre <> 0)) (PreH25 : (no_nan Init )) (PreH26 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH27 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt0" ) ) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((input + (0 * sizeof(FLOAT))) = (input_pre + (((Z.shiftr (batch_pre - batch ) 2) + 0 ) * sizeof(FLOAT) ) )) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_10_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt0" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
|--
  “ ((input + (0 * sizeof(FLOAT))) = (input_pre + (((Z.shiftr (batch_pre - batch ) 2) + 0 ) * sizeof(FLOAT) ) )) ” 
  &&  “ ((((Z.shiftr (batch_pre - batch ) 2) + 0 ) + 8 ) <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (0 <= ((Z.shiftr (batch_pre - batch ) 2) + 0 )) ” 
  &&  “ (batch >= (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.undef_full &(( &( "vt0" ) )->ₛ "s") 8 )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_10 := xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_10_pure -> xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_10_aux.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_11_pure := 
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt1" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((input + (8 * sizeof(FLOAT))) = (input_pre + (((Z.shiftr (batch_pre - batch ) 2) + 8 ) * sizeof(FLOAT) ) )) ” 
  &&  “ ((((Z.shiftr (batch_pre - batch ) 2) + 8 ) + 8 ) <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (0 <= ((Z.shiftr (batch_pre - batch ) 2) + 8 )) ”
) \/
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch >= (32 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH9 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH10 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH11 : ((batch_pre % ( 4 ) ) = 0)) (PreH12 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH13 : (no_nan Init )) (PreH14 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH15 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH16 : (output_pre <> 0)) (PreH17 : (input_pre <> 0)) (PreH18 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH19 : (0 <= (Z.shiftr batch_pre 2))) (PreH20 : (batch_pre <> 0)) (PreH21 : (0 < batch_pre)) (PreH22 : ((batch_pre % ( 4 ) ) = 0)) (PreH23 : (input_pre <> 0)) (PreH24 : (output_pre <> 0)) (PreH25 : (no_nan Init )) (PreH26 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH27 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt1" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= ((Z.shiftr (batch_pre - batch ) 2) + 8 )) ” 
  &&  “ ((((Z.shiftr (batch_pre - batch ) 2) + 8 ) + 8 ) <= (Z.shiftr batch_pre 2)) ” 
  &&  “ ((input + (8 * sizeof(FLOAT))) = (input_pre + (((Z.shiftr (batch_pre - batch ) 2) + 8 ) * sizeof(FLOAT) ) )) ”
).

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_11_pure_split_goal_1 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch >= (32 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH9 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH10 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH11 : ((batch_pre % ( 4 ) ) = 0)) (PreH12 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH13 : (no_nan Init )) (PreH14 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH15 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH16 : (output_pre <> 0)) (PreH17 : (input_pre <> 0)) (PreH18 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH19 : (0 <= (Z.shiftr batch_pre 2))) (PreH20 : (batch_pre <> 0)) (PreH21 : (0 < batch_pre)) (PreH22 : ((batch_pre % ( 4 ) ) = 0)) (PreH23 : (input_pre <> 0)) (PreH24 : (output_pre <> 0)) (PreH25 : (no_nan Init )) (PreH26 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH27 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt1" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= ((Z.shiftr (batch_pre - batch ) 2) + 8 )) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_11_pure_split_goal_2 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch >= (32 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH9 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH10 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH11 : ((batch_pre % ( 4 ) ) = 0)) (PreH12 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH13 : (no_nan Init )) (PreH14 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH15 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH16 : (output_pre <> 0)) (PreH17 : (input_pre <> 0)) (PreH18 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH19 : (0 <= (Z.shiftr batch_pre 2))) (PreH20 : (batch_pre <> 0)) (PreH21 : (0 < batch_pre)) (PreH22 : ((batch_pre % ( 4 ) ) = 0)) (PreH23 : (input_pre <> 0)) (PreH24 : (output_pre <> 0)) (PreH25 : (no_nan Init )) (PreH26 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH27 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt1" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((((Z.shiftr (batch_pre - batch ) 2) + 8 ) + 8 ) <= (Z.shiftr batch_pre 2)) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_11_pure_split_goal_3 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch >= (32 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH9 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH10 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH11 : ((batch_pre % ( 4 ) ) = 0)) (PreH12 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH13 : (no_nan Init )) (PreH14 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH15 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH16 : (output_pre <> 0)) (PreH17 : (input_pre <> 0)) (PreH18 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH19 : (0 <= (Z.shiftr batch_pre 2))) (PreH20 : (batch_pre <> 0)) (PreH21 : (0 < batch_pre)) (PreH22 : ((batch_pre % ( 4 ) ) = 0)) (PreH23 : (input_pre <> 0)) (PreH24 : (output_pre <> 0)) (PreH25 : (no_nan Init )) (PreH26 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH27 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt1" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((input + (8 * sizeof(FLOAT))) = (input_pre + (((Z.shiftr (batch_pre - batch ) 2) + 8 ) * sizeof(FLOAT) ) )) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_11_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt1" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
|--
  “ ((input + (8 * sizeof(FLOAT))) = (input_pre + (((Z.shiftr (batch_pre - batch ) 2) + 8 ) * sizeof(FLOAT) ) )) ” 
  &&  “ ((((Z.shiftr (batch_pre - batch ) 2) + 8 ) + 8 ) <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (0 <= ((Z.shiftr (batch_pre - batch ) 2) + 8 )) ” 
  &&  “ (batch >= (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.undef_full &(( &( "vt1" ) )->ₛ "s") 8 )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_11 := xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_11_pure -> xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_11_aux.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_12_pure := 
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt2" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((input + (16 * sizeof(FLOAT))) = (input_pre + (((Z.shiftr (batch_pre - batch ) 2) + 16 ) * sizeof(FLOAT) ) )) ” 
  &&  “ ((((Z.shiftr (batch_pre - batch ) 2) + 16 ) + 8 ) <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (0 <= ((Z.shiftr (batch_pre - batch ) 2) + 16 )) ”
) \/
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch >= (32 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH9 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH10 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH11 : ((batch_pre % ( 4 ) ) = 0)) (PreH12 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH13 : (no_nan Init )) (PreH14 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH15 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH16 : (output_pre <> 0)) (PreH17 : (input_pre <> 0)) (PreH18 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH19 : (0 <= (Z.shiftr batch_pre 2))) (PreH20 : (batch_pre <> 0)) (PreH21 : (0 < batch_pre)) (PreH22 : ((batch_pre % ( 4 ) ) = 0)) (PreH23 : (input_pre <> 0)) (PreH24 : (output_pre <> 0)) (PreH25 : (no_nan Init )) (PreH26 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH27 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt2" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= ((Z.shiftr (batch_pre - batch ) 2) + 16 )) ” 
  &&  “ ((((Z.shiftr (batch_pre - batch ) 2) + 16 ) + 8 ) <= (Z.shiftr batch_pre 2)) ” 
  &&  “ ((input + (16 * sizeof(FLOAT))) = (input_pre + (((Z.shiftr (batch_pre - batch ) 2) + 16 ) * sizeof(FLOAT) ) )) ”
).

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_12_pure_split_goal_1 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch >= (32 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH9 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH10 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH11 : ((batch_pre % ( 4 ) ) = 0)) (PreH12 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH13 : (no_nan Init )) (PreH14 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH15 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH16 : (output_pre <> 0)) (PreH17 : (input_pre <> 0)) (PreH18 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH19 : (0 <= (Z.shiftr batch_pre 2))) (PreH20 : (batch_pre <> 0)) (PreH21 : (0 < batch_pre)) (PreH22 : ((batch_pre % ( 4 ) ) = 0)) (PreH23 : (input_pre <> 0)) (PreH24 : (output_pre <> 0)) (PreH25 : (no_nan Init )) (PreH26 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH27 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt2" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= ((Z.shiftr (batch_pre - batch ) 2) + 16 )) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_12_pure_split_goal_2 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch >= (32 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH9 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH10 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH11 : ((batch_pre % ( 4 ) ) = 0)) (PreH12 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH13 : (no_nan Init )) (PreH14 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH15 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH16 : (output_pre <> 0)) (PreH17 : (input_pre <> 0)) (PreH18 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH19 : (0 <= (Z.shiftr batch_pre 2))) (PreH20 : (batch_pre <> 0)) (PreH21 : (0 < batch_pre)) (PreH22 : ((batch_pre % ( 4 ) ) = 0)) (PreH23 : (input_pre <> 0)) (PreH24 : (output_pre <> 0)) (PreH25 : (no_nan Init )) (PreH26 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH27 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt2" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((((Z.shiftr (batch_pre - batch ) 2) + 16 ) + 8 ) <= (Z.shiftr batch_pre 2)) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_12_pure_split_goal_3 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch >= (32 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH9 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH10 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH11 : ((batch_pre % ( 4 ) ) = 0)) (PreH12 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH13 : (no_nan Init )) (PreH14 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH15 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH16 : (output_pre <> 0)) (PreH17 : (input_pre <> 0)) (PreH18 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH19 : (0 <= (Z.shiftr batch_pre 2))) (PreH20 : (batch_pre <> 0)) (PreH21 : (0 < batch_pre)) (PreH22 : ((batch_pre % ( 4 ) ) = 0)) (PreH23 : (input_pre <> 0)) (PreH24 : (output_pre <> 0)) (PreH25 : (no_nan Init )) (PreH26 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH27 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt2" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((input + (16 * sizeof(FLOAT))) = (input_pre + (((Z.shiftr (batch_pre - batch ) 2) + 16 ) * sizeof(FLOAT) ) )) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_12_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt2" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
|--
  “ ((input + (16 * sizeof(FLOAT))) = (input_pre + (((Z.shiftr (batch_pre - batch ) 2) + 16 ) * sizeof(FLOAT) ) )) ” 
  &&  “ ((((Z.shiftr (batch_pre - batch ) 2) + 16 ) + 8 ) <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (0 <= ((Z.shiftr (batch_pre - batch ) 2) + 16 )) ” 
  &&  “ (batch >= (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.undef_full &(( &( "vt2" ) )->ₛ "s") 8 )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_12 := xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_12_pure -> xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_12_aux.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_13_pure := 
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt3" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((input + (24 * sizeof(FLOAT))) = (input_pre + (((Z.shiftr (batch_pre - batch ) 2) + 24 ) * sizeof(FLOAT) ) )) ” 
  &&  “ ((((Z.shiftr (batch_pre - batch ) 2) + 24 ) + 8 ) <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (0 <= ((Z.shiftr (batch_pre - batch ) 2) + 24 )) ”
) \/
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch >= (32 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH9 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH10 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH11 : ((batch_pre % ( 4 ) ) = 0)) (PreH12 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH13 : (no_nan Init )) (PreH14 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH15 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH16 : (output_pre <> 0)) (PreH17 : (input_pre <> 0)) (PreH18 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH19 : (0 <= (Z.shiftr batch_pre 2))) (PreH20 : (batch_pre <> 0)) (PreH21 : (0 < batch_pre)) (PreH22 : ((batch_pre % ( 4 ) ) = 0)) (PreH23 : (input_pre <> 0)) (PreH24 : (output_pre <> 0)) (PreH25 : (no_nan Init )) (PreH26 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH27 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt3" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= ((Z.shiftr (batch_pre - batch ) 2) + 24 )) ” 
  &&  “ ((((Z.shiftr (batch_pre - batch ) 2) + 24 ) + 8 ) <= (Z.shiftr batch_pre 2)) ” 
  &&  “ ((input + (24 * sizeof(FLOAT))) = (input_pre + (((Z.shiftr (batch_pre - batch ) 2) + 24 ) * sizeof(FLOAT) ) )) ”
).

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_13_pure_split_goal_1 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch >= (32 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH9 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH10 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH11 : ((batch_pre % ( 4 ) ) = 0)) (PreH12 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH13 : (no_nan Init )) (PreH14 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH15 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH16 : (output_pre <> 0)) (PreH17 : (input_pre <> 0)) (PreH18 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH19 : (0 <= (Z.shiftr batch_pre 2))) (PreH20 : (batch_pre <> 0)) (PreH21 : (0 < batch_pre)) (PreH22 : ((batch_pre % ( 4 ) ) = 0)) (PreH23 : (input_pre <> 0)) (PreH24 : (output_pre <> 0)) (PreH25 : (no_nan Init )) (PreH26 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH27 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt3" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= ((Z.shiftr (batch_pre - batch ) 2) + 24 )) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_13_pure_split_goal_2 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch >= (32 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH9 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH10 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH11 : ((batch_pre % ( 4 ) ) = 0)) (PreH12 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH13 : (no_nan Init )) (PreH14 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH15 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH16 : (output_pre <> 0)) (PreH17 : (input_pre <> 0)) (PreH18 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH19 : (0 <= (Z.shiftr batch_pre 2))) (PreH20 : (batch_pre <> 0)) (PreH21 : (0 < batch_pre)) (PreH22 : ((batch_pre % ( 4 ) ) = 0)) (PreH23 : (input_pre <> 0)) (PreH24 : (output_pre <> 0)) (PreH25 : (no_nan Init )) (PreH26 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH27 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt3" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((((Z.shiftr (batch_pre - batch ) 2) + 24 ) + 8 ) <= (Z.shiftr batch_pre 2)) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_13_pure_split_goal_3 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch >= (32 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH9 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH10 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH11 : ((batch_pre % ( 4 ) ) = 0)) (PreH12 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH13 : (no_nan Init )) (PreH14 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH15 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH16 : (output_pre <> 0)) (PreH17 : (input_pre <> 0)) (PreH18 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH19 : (0 <= (Z.shiftr batch_pre 2))) (PreH20 : (batch_pre <> 0)) (PreH21 : (0 < batch_pre)) (PreH22 : ((batch_pre % ( 4 ) ) = 0)) (PreH23 : (input_pre <> 0)) (PreH24 : (output_pre <> 0)) (PreH25 : (no_nan Init )) (PreH26 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH27 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt3" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((input + (24 * sizeof(FLOAT))) = (input_pre + (((Z.shiftr (batch_pre - batch ) 2) + 24 ) * sizeof(FLOAT) ) )) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_13_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt3" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
|--
  “ ((input + (24 * sizeof(FLOAT))) = (input_pre + (((Z.shiftr (batch_pre - batch ) 2) + 24 ) * sizeof(FLOAT) ) )) ” 
  &&  “ ((((Z.shiftr (batch_pre - batch ) 2) + 24 ) + 8 ) <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (0 <= ((Z.shiftr (batch_pre - batch ) 2) + 24 )) ” 
  &&  “ (batch >= (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.undef_full &(( &( "vt3" ) )->ₛ "s") 8 )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_13 := xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_13_pure -> xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_13_aux.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_14 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "qcpv_t7" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt3" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))) )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
|--
  “ (batch >= (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  (UIntArray.undef_full &(( &( "qcpv_t7" ) )->ₛ "s") 8 )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt3" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))) )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_15 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  (UIntArray.full &(( &( "qcpv_t7" ) )->ₛ "s") 8 (avx_max256_list (V0) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))))) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt3" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))) )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
|--
  “ (batch >= (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.undef_full &(( &( "vmax0" ) )->ₛ "s") 8 )
  **  (UIntArray.full &(( &( "qcpv_t7" ) )->ₛ "s") 8 (avx_max256_list (V0) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt3" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))) )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_16 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "qcpv_t8" ) ) )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt3" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))) )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
|--
  “ (batch >= (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.undef_full &(( &( "qcpv_t8" ) )->ₛ "s") 8 )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt3" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))) )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_17 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "qcpv_t8" ) )->ₛ "s") 8 (avx_max256_list (V1) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))))) )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt3" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))) )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
|--
  “ (batch >= (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.undef_full &(( &( "vmax1" ) )->ₛ "s") 8 )
  **  (UIntArray.full &(( &( "qcpv_t8" ) )->ₛ "s") 8 (avx_max256_list (V1) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt3" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))) )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_18 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "qcpv_t9" ) ) )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 (avx_max256_list (V1) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt3" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))) )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
|--
  “ (batch >= (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.undef_full &(( &( "qcpv_t9" ) )->ₛ "s") 8 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 (avx_max256_list (V1) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt3" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_19 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.full &(( &( "qcpv_t9" ) )->ₛ "s") 8 (avx_max256_list (V2) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))))) )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 (avx_max256_list (V1) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt3" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
|--
  “ (batch >= (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.undef_full &(( &( "vmax2" ) )->ₛ "s") 8 )
  **  (UIntArray.full &(( &( "qcpv_t9" ) )->ₛ "s") 8 (avx_max256_list (V2) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))))) )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 (avx_max256_list (V1) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt3" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_20 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "qcpv_t10" ) ) )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 (avx_max256_list (V2) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))))) )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 (avx_max256_list (V1) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt3" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
|--
  “ (batch >= (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  (UIntArray.full &(( &( "vt3" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))) )
  **  (UIntArray.undef_full &(( &( "qcpv_t10" ) )->ₛ "s") 8 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 (avx_max256_list (V2) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))))) )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 (avx_max256_list (V1) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_21 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch >= (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  (UIntArray.full &(( &( "vt3" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))) )
  **  (UIntArray.full &(( &( "qcpv_t10" ) )->ₛ "s") 8 (avx_max256_list (V3) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))))) )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 (avx_max256_list (V2) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))))) )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 (avx_max256_list (V1) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (batch >= (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.undef_full &(( &( "vmax3" ) )->ₛ "s") 8 )
  **  (UIntArray.full &(( &( "qcpv_t10" ) )->ₛ "s") 8 (avx_max256_list (V3) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))))) )
  **  (UIntArray.full &(( &( "vt3" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 24 ))) )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 (avx_max256_list (V2) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))))) )
  **  (UIntArray.full &(( &( "vt2" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 16 ))) )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 (avx_max256_list (V1) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))))) )
  **  (UIntArray.full &(( &( "vt1" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 8 ))) )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0) ((avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))))) )
  **  (UIntArray.full &(( &( "vt0" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) (((Z.shiftr (batch_pre - batch ) 2) + 0 ))) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_22 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch < (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "qcpv_t4" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
|--
  “ (batch < (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.undef_full &(( &( "qcpv_t4" ) )->ₛ "s") 8 )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_23 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch < (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (UIntArray.full &(( &( "qcpv_t4" ) )->ₛ "s") 8 (avx_max256_list (V0) (V1)) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
|--
  “ (batch < (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.undef_full &(( &( "vmax0" ) )->ₛ "s") 8 )
  **  (UIntArray.full &(( &( "qcpv_t4" ) )->ₛ "s") 8 (avx_max256_list (V0) (V1)) )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_24 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch < (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "qcpv_t5" ) ) )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0) (V1)) )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
|--
  “ (batch < (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  (UIntArray.undef_full &(( &( "qcpv_t5" ) )->ₛ "s") 8 )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0) (V1)) )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_25 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch < (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  (UIntArray.full &(( &( "qcpv_t5" ) )->ₛ "s") 8 (avx_max256_list (V2) (V3)) )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0) (V1)) )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (batch < (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.undef_full &(( &( "vmax2" ) )->ₛ "s") 8 )
  **  (UIntArray.full &(( &( "qcpv_t5" ) )->ₛ "s") 8 (avx_max256_list (V2) (V3)) )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0) (V1)) )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_26 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch < (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "qcpv_t6" ) ) )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 (avx_max256_list (V2) (V3)) )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0) (V1)) )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (batch < (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0) (V1)) )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 (avx_max256_list (V2) (V3)) )
  **  (UIntArray.undef_full &(( &( "qcpv_t6" ) )->ₛ "s") 8 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_27 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (PreH1 : (batch < (32 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH6 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH8 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH9 : ((batch_pre % ( 4 ) ) = 0)) (PreH10 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH14 : (output_pre <> 0)) (PreH15 : (input_pre <> 0)) (PreH16 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH17 : (0 <= (Z.shiftr batch_pre 2))) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : ((batch_pre % ( 4 ) ) = 0)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 (avx_max256_list (V0) (V1)) )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 (avx_max256_list (V2) (V3)) )
  **  (UIntArray.full &(( &( "qcpv_t6" ) )->ₛ "s") 8 (avx_max256_list ((avx_max256_list (V0) (V1))) ((avx_max256_list (V2) (V3)))) )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (batch < (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.undef_full &(( &( "vmax0" ) )->ₛ "s") 8 )
  **  (UIntArray.full &(( &( "qcpv_t6" ) )->ₛ "s") 8 (avx_max256_list ((avx_max256_list (V0) (V1))) ((avx_max256_list (V2) (V3)))) )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 (avx_max256_list (V2) (V3)) )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1 )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_28_pure := 
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input_2: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch_2: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input: Z) (V0_2: (@list Z)) (batch: Z) (PreH1 : (batch >= (8 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 32 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 8 0 V0_2 )) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH11 : (batch_2 < (32 * sizeof(FLOAT) ))) (PreH12 : (0 <= batch_2)) (PreH13 : (batch_2 <= batch_pre)) (PreH14 : (((batch_pre - batch_2 ) % ( 128 ) ) = 0)) (PreH15 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 0 V0 )) (PreH16 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 8 V1 )) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 16 V2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 24 V3 )) (PreH19 : ((batch_pre % ( 4 ) ) = 0)) (PreH20 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH23 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (no_nan Init )) (PreH34 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH35 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt" ) ) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0_2 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT) ) )) ” 
  &&  “ (((Z.shiftr (batch_pre - batch ) 2) + 8 ) <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (0 <= (Z.shiftr (batch_pre - batch ) 2)) ”
) \/
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input_2: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch_2: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input: Z) (V0_2: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch >= (8 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 32 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 8 0 V0_2 )) (PreH8 : ((batch_pre % ( 4 ) ) = 0)) (PreH9 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH13 : (batch_2 < (32 * sizeof(FLOAT) ))) (PreH14 : (0 <= batch_2)) (PreH15 : (batch_2 <= batch_pre)) (PreH16 : (((batch_pre - batch_2 ) % ( 128 ) ) = 0)) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 0 V0 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 8 V1 )) (PreH19 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 16 V2 )) (PreH20 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 24 V3 )) (PreH21 : ((batch_pre % ( 4 ) ) = 0)) (PreH22 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH26 : (output_pre <> 0)) (PreH27 : (input_pre <> 0)) (PreH28 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH29 : (0 <= (Z.shiftr batch_pre 2))) (PreH30 : (batch_pre <> 0)) (PreH31 : (0 < batch_pre)) (PreH32 : ((batch_pre % ( 4 ) ) = 0)) (PreH33 : (input_pre <> 0)) (PreH34 : (output_pre <> 0)) (PreH35 : (no_nan Init )) (PreH36 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH37 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt" ) ) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0_2 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= (Z.shiftr (batch_pre - batch ) 2)) ” 
  &&  “ (((Z.shiftr (batch_pre - batch ) 2) + 8 ) <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT) ) )) ”
).

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_28_pure_split_goal_1 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input_2: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch_2: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input: Z) (V0_2: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch >= (8 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 32 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 8 0 V0_2 )) (PreH8 : ((batch_pre % ( 4 ) ) = 0)) (PreH9 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH13 : (batch_2 < (32 * sizeof(FLOAT) ))) (PreH14 : (0 <= batch_2)) (PreH15 : (batch_2 <= batch_pre)) (PreH16 : (((batch_pre - batch_2 ) % ( 128 ) ) = 0)) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 0 V0 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 8 V1 )) (PreH19 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 16 V2 )) (PreH20 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 24 V3 )) (PreH21 : ((batch_pre % ( 4 ) ) = 0)) (PreH22 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH26 : (output_pre <> 0)) (PreH27 : (input_pre <> 0)) (PreH28 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH29 : (0 <= (Z.shiftr batch_pre 2))) (PreH30 : (batch_pre <> 0)) (PreH31 : (0 < batch_pre)) (PreH32 : ((batch_pre % ( 4 ) ) = 0)) (PreH33 : (input_pre <> 0)) (PreH34 : (output_pre <> 0)) (PreH35 : (no_nan Init )) (PreH36 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH37 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt" ) ) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0_2 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= (Z.shiftr (batch_pre - batch ) 2)) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_28_pure_split_goal_2 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input_2: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch_2: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input: Z) (V0_2: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch >= (8 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 32 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 8 0 V0_2 )) (PreH8 : ((batch_pre % ( 4 ) ) = 0)) (PreH9 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH13 : (batch_2 < (32 * sizeof(FLOAT) ))) (PreH14 : (0 <= batch_2)) (PreH15 : (batch_2 <= batch_pre)) (PreH16 : (((batch_pre - batch_2 ) % ( 128 ) ) = 0)) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 0 V0 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 8 V1 )) (PreH19 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 16 V2 )) (PreH20 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 24 V3 )) (PreH21 : ((batch_pre % ( 4 ) ) = 0)) (PreH22 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH26 : (output_pre <> 0)) (PreH27 : (input_pre <> 0)) (PreH28 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH29 : (0 <= (Z.shiftr batch_pre 2))) (PreH30 : (batch_pre <> 0)) (PreH31 : (0 < batch_pre)) (PreH32 : ((batch_pre % ( 4 ) ) = 0)) (PreH33 : (input_pre <> 0)) (PreH34 : (output_pre <> 0)) (PreH35 : (no_nan Init )) (PreH36 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH37 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt" ) ) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0_2 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (((Z.shiftr (batch_pre - batch ) 2) + 8 ) <= (Z.shiftr batch_pre 2)) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_28_pure_split_goal_3 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input_2: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch_2: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input: Z) (V0_2: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch >= (8 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 32 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 8 0 V0_2 )) (PreH8 : ((batch_pre % ( 4 ) ) = 0)) (PreH9 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH13 : (batch_2 < (32 * sizeof(FLOAT) ))) (PreH14 : (0 <= batch_2)) (PreH15 : (batch_2 <= batch_pre)) (PreH16 : (((batch_pre - batch_2 ) % ( 128 ) ) = 0)) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 0 V0 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 8 V1 )) (PreH19 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 16 V2 )) (PreH20 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 24 V3 )) (PreH21 : ((batch_pre % ( 4 ) ) = 0)) (PreH22 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH26 : (output_pre <> 0)) (PreH27 : (input_pre <> 0)) (PreH28 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH29 : (0 <= (Z.shiftr batch_pre 2))) (PreH30 : (batch_pre <> 0)) (PreH31 : (0 < batch_pre)) (PreH32 : ((batch_pre % ( 4 ) ) = 0)) (PreH33 : (input_pre <> 0)) (PreH34 : (output_pre <> 0)) (PreH35 : (no_nan Init )) (PreH36 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH37 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt" ) ) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0_2 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT) ) )) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_28_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input_2: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch_2: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input: Z) (V0_2: (@list Z)) (batch: Z) (PreH1 : (batch >= (8 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 32 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 8 0 V0_2 )) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH11 : (batch_2 < (32 * sizeof(FLOAT) ))) (PreH12 : (0 <= batch_2)) (PreH13 : (batch_2 <= batch_pre)) (PreH14 : (((batch_pre - batch_2 ) % ( 128 ) ) = 0)) (PreH15 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 0 V0 )) (PreH16 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 8 V1 )) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 16 V2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 24 V3 )) (PreH19 : ((batch_pre % ( 4 ) ) = 0)) (PreH20 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH23 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (no_nan Init )) (PreH34 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH35 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "vt" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0_2 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
|--
  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT) ) )) ” 
  &&  “ (((Z.shiftr (batch_pre - batch ) 2) + 8 ) <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (0 <= (Z.shiftr (batch_pre - batch ) 2)) ” 
  &&  “ (batch >= (8 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 32 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 8 0 V0_2 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_2 < (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch_2) ” 
  &&  “ (batch_2 <= batch_pre) ” 
  &&  “ (((batch_pre - batch_2 ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.undef_full &(( &( "vt" ) )->ₛ "s") 8 )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0_2 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_28 := xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_28_pure -> xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_28_aux.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_29 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input_2: Z) (V0_2: (@list Z)) (batch_2: Z) (PreH1 : (batch_2 >= (8 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch_2)) (PreH3 : (batch_2 <= batch_pre)) (PreH4 : (((batch_pre - batch_2 ) % ( 32 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 8 0 V0_2 )) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH11 : (batch < (32 * sizeof(FLOAT) ))) (PreH12 : (0 <= batch)) (PreH13 : (batch <= batch_pre)) (PreH14 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH15 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH16 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH19 : ((batch_pre % ( 4 ) ) = 0)) (PreH20 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH23 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (no_nan Init )) (PreH34 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH35 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPred__m256 ( &( "qcpv_t11" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "vt" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) ((Z.shiftr (batch_pre - batch_2 ) 2))) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0_2 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
|--
  “ (batch_2 >= (8 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch_2) ” 
  &&  “ (batch_2 <= batch_pre) ” 
  &&  “ (((batch_pre - batch_2 ) % ( 32 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 8 0 V0_2 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch < (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0_2 )
  **  (UIntArray.full &(( &( "vt" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) ((Z.shiftr (batch_pre - batch_2 ) 2))) )
  **  (UIntArray.undef_full &(( &( "qcpv_t11" ) )->ₛ "s") 8 )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_30 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0: (@list Z)) (batch: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input_2: Z) (V0_2: (@list Z)) (batch_2: Z) (PreH1 : (batch_2 >= (8 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch_2)) (PreH3 : (batch_2 <= batch_pre)) (PreH4 : (((batch_pre - batch_2 ) % ( 32 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 8 0 V0_2 )) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH11 : (batch < (32 * sizeof(FLOAT) ))) (PreH12 : (0 <= batch)) (PreH13 : (batch <= batch_pre)) (PreH14 : (((batch_pre - batch ) % ( 128 ) ) = 0)) (PreH15 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 )) (PreH16 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 )) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 )) (PreH19 : ((batch_pre % ( 4 ) ) = 0)) (PreH20 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH23 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (no_nan Init )) (PreH34 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH35 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0_2 )
  **  (UIntArray.full &(( &( "vt" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) ((Z.shiftr (batch_pre - batch_2 ) 2))) )
  **  (UIntArray.full &(( &( "qcpv_t11" ) )->ₛ "s") 8 (avx_max256_list (V0_2) ((avx_loadu_ps_list (X) ((Z.shiftr (batch_pre - batch_2 ) 2))))) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
|--
  “ (batch_2 >= (8 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch_2) ” 
  &&  “ (batch_2 <= batch_pre) ” 
  &&  “ (((batch_pre - batch_2 ) % ( 32 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 8 0 V0_2 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch < (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 0 V0 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.undef_full &(( &( "vmax0" ) )->ₛ "s") 8 )
  **  (UIntArray.full &(( &( "qcpv_t11" ) )->ₛ "s") 8 (avx_max256_list (V0_2) ((avx_loadu_ps_list (X) ((Z.shiftr (batch_pre - batch_2 ) 2))))) )
  **  (UIntArray.full &(( &( "vt" ) )->ₛ "s") 8 (avx_loadu_ps_list (X) ((Z.shiftr (batch_pre - batch_2 ) 2))) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31_pure := 
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input_2: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0_2: (@list Z)) (batch_2: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input: Z) (V0: (@list Z)) (batch: Z) (PreH1 : (batch < (8 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 32 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 8 0 V0 )) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH11 : (batch_2 < (32 * sizeof(FLOAT) ))) (PreH12 : (0 <= batch_2)) (PreH13 : (batch_2 <= batch_pre)) (PreH14 : (((batch_pre - batch_2 ) % ( 128 ) ) = 0)) (PreH15 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 0 V0_2 )) (PreH16 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 8 V1 )) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 16 V2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 24 V3 )) (PreH19 : ((batch_pre % ( 4 ) ) = 0)) (PreH20 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH23 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (no_nan Init )) (PreH34 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH35 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT) ) )) ” 
  &&  “ (((Z.shiftr (batch_pre - batch ) 2) + (Z.shiftr batch 2) ) <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (0 <= (Z.shiftr (batch_pre - batch ) 2)) ” 
  &&  “ ((Z.shiftr batch 2) < 8) ” 
  &&  “ (0 <= (Z.shiftr batch 2)) ” 
  &&  “ ((Zlength (V0)) = 8) ”
) \/
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input_2: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0_2: (@list Z)) (batch_2: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input: Z) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch < (8 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 32 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 8 0 V0 )) (PreH8 : ((batch_pre % ( 4 ) ) = 0)) (PreH9 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH13 : (batch_2 < (32 * sizeof(FLOAT) ))) (PreH14 : (0 <= batch_2)) (PreH15 : (batch_2 <= batch_pre)) (PreH16 : (((batch_pre - batch_2 ) % ( 128 ) ) = 0)) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 0 V0_2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 8 V1 )) (PreH19 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 16 V2 )) (PreH20 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 24 V3 )) (PreH21 : ((batch_pre % ( 4 ) ) = 0)) (PreH22 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH26 : (output_pre <> 0)) (PreH27 : (input_pre <> 0)) (PreH28 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH29 : (0 <= (Z.shiftr batch_pre 2))) (PreH30 : (batch_pre <> 0)) (PreH31 : (0 < batch_pre)) (PreH32 : ((batch_pre % ( 4 ) ) = 0)) (PreH33 : (input_pre <> 0)) (PreH34 : (output_pre <> 0)) (PreH35 : (no_nan Init )) (PreH36 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH37 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((Zlength (V0)) = 8) ” 
  &&  “ (0 <= (Z.shiftr batch 2)) ” 
  &&  “ ((Z.shiftr batch 2) < 8) ” 
  &&  “ (0 <= (Z.shiftr (batch_pre - batch ) 2)) ” 
  &&  “ (((Z.shiftr (batch_pre - batch ) 2) + (Z.shiftr batch 2) ) <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT) ) )) ”
).

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31_pure_split_goal_1 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input_2: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0_2: (@list Z)) (batch_2: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input: Z) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch < (8 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 32 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 8 0 V0 )) (PreH8 : ((batch_pre % ( 4 ) ) = 0)) (PreH9 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH13 : (batch_2 < (32 * sizeof(FLOAT) ))) (PreH14 : (0 <= batch_2)) (PreH15 : (batch_2 <= batch_pre)) (PreH16 : (((batch_pre - batch_2 ) % ( 128 ) ) = 0)) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 0 V0_2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 8 V1 )) (PreH19 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 16 V2 )) (PreH20 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 24 V3 )) (PreH21 : ((batch_pre % ( 4 ) ) = 0)) (PreH22 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH26 : (output_pre <> 0)) (PreH27 : (input_pre <> 0)) (PreH28 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH29 : (0 <= (Z.shiftr batch_pre 2))) (PreH30 : (batch_pre <> 0)) (PreH31 : (0 < batch_pre)) (PreH32 : ((batch_pre % ( 4 ) ) = 0)) (PreH33 : (input_pre <> 0)) (PreH34 : (output_pre <> 0)) (PreH35 : (no_nan Init )) (PreH36 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH37 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((Zlength (V0)) = 8) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31_pure_split_goal_2 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input_2: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0_2: (@list Z)) (batch_2: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input: Z) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch < (8 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 32 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 8 0 V0 )) (PreH8 : ((batch_pre % ( 4 ) ) = 0)) (PreH9 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH13 : (batch_2 < (32 * sizeof(FLOAT) ))) (PreH14 : (0 <= batch_2)) (PreH15 : (batch_2 <= batch_pre)) (PreH16 : (((batch_pre - batch_2 ) % ( 128 ) ) = 0)) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 0 V0_2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 8 V1 )) (PreH19 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 16 V2 )) (PreH20 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 24 V3 )) (PreH21 : ((batch_pre % ( 4 ) ) = 0)) (PreH22 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH26 : (output_pre <> 0)) (PreH27 : (input_pre <> 0)) (PreH28 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH29 : (0 <= (Z.shiftr batch_pre 2))) (PreH30 : (batch_pre <> 0)) (PreH31 : (0 < batch_pre)) (PreH32 : ((batch_pre % ( 4 ) ) = 0)) (PreH33 : (input_pre <> 0)) (PreH34 : (output_pre <> 0)) (PreH35 : (no_nan Init )) (PreH36 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH37 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= (Z.shiftr batch 2)) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31_pure_split_goal_3 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input_2: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0_2: (@list Z)) (batch_2: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input: Z) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch < (8 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 32 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 8 0 V0 )) (PreH8 : ((batch_pre % ( 4 ) ) = 0)) (PreH9 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH13 : (batch_2 < (32 * sizeof(FLOAT) ))) (PreH14 : (0 <= batch_2)) (PreH15 : (batch_2 <= batch_pre)) (PreH16 : (((batch_pre - batch_2 ) % ( 128 ) ) = 0)) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 0 V0_2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 8 V1 )) (PreH19 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 16 V2 )) (PreH20 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 24 V3 )) (PreH21 : ((batch_pre % ( 4 ) ) = 0)) (PreH22 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH26 : (output_pre <> 0)) (PreH27 : (input_pre <> 0)) (PreH28 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH29 : (0 <= (Z.shiftr batch_pre 2))) (PreH30 : (batch_pre <> 0)) (PreH31 : (0 < batch_pre)) (PreH32 : ((batch_pre % ( 4 ) ) = 0)) (PreH33 : (input_pre <> 0)) (PreH34 : (output_pre <> 0)) (PreH35 : (no_nan Init )) (PreH36 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH37 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((Z.shiftr batch 2) < 8) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31_pure_split_goal_4 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input_2: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0_2: (@list Z)) (batch_2: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input: Z) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch < (8 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 32 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 8 0 V0 )) (PreH8 : ((batch_pre % ( 4 ) ) = 0)) (PreH9 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH13 : (batch_2 < (32 * sizeof(FLOAT) ))) (PreH14 : (0 <= batch_2)) (PreH15 : (batch_2 <= batch_pre)) (PreH16 : (((batch_pre - batch_2 ) % ( 128 ) ) = 0)) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 0 V0_2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 8 V1 )) (PreH19 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 16 V2 )) (PreH20 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 24 V3 )) (PreH21 : ((batch_pre % ( 4 ) ) = 0)) (PreH22 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH26 : (output_pre <> 0)) (PreH27 : (input_pre <> 0)) (PreH28 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH29 : (0 <= (Z.shiftr batch_pre 2))) (PreH30 : (batch_pre <> 0)) (PreH31 : (0 < batch_pre)) (PreH32 : ((batch_pre % ( 4 ) ) = 0)) (PreH33 : (input_pre <> 0)) (PreH34 : (output_pre <> 0)) (PreH35 : (no_nan Init )) (PreH36 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH37 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= (Z.shiftr (batch_pre - batch ) 2)) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31_pure_split_goal_5 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input_2: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0_2: (@list Z)) (batch_2: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input: Z) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch < (8 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 32 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 8 0 V0 )) (PreH8 : ((batch_pre % ( 4 ) ) = 0)) (PreH9 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH13 : (batch_2 < (32 * sizeof(FLOAT) ))) (PreH14 : (0 <= batch_2)) (PreH15 : (batch_2 <= batch_pre)) (PreH16 : (((batch_pre - batch_2 ) % ( 128 ) ) = 0)) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 0 V0_2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 8 V1 )) (PreH19 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 16 V2 )) (PreH20 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 24 V3 )) (PreH21 : ((batch_pre % ( 4 ) ) = 0)) (PreH22 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH26 : (output_pre <> 0)) (PreH27 : (input_pre <> 0)) (PreH28 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH29 : (0 <= (Z.shiftr batch_pre 2))) (PreH30 : (batch_pre <> 0)) (PreH31 : (0 < batch_pre)) (PreH32 : ((batch_pre % ( 4 ) ) = 0)) (PreH33 : (input_pre <> 0)) (PreH34 : (output_pre <> 0)) (PreH35 : (no_nan Init )) (PreH36 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH37 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (((Z.shiftr (batch_pre - batch ) 2) + (Z.shiftr batch 2) ) <= (Z.shiftr batch_pre 2)) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31_pure_split_goal_6 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input_2: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0_2: (@list Z)) (batch_2: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input: Z) (V0: (@list Z)) (batch: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (batch >= 0)) (PreH3 : (batch < (8 * sizeof(FLOAT) ))) (PreH4 : (0 <= batch)) (PreH5 : (batch <= batch_pre)) (PreH6 : (((batch_pre - batch ) % ( 32 ) ) = 0)) (PreH7 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 8 0 V0 )) (PreH8 : ((batch_pre % ( 4 ) ) = 0)) (PreH9 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH13 : (batch_2 < (32 * sizeof(FLOAT) ))) (PreH14 : (0 <= batch_2)) (PreH15 : (batch_2 <= batch_pre)) (PreH16 : (((batch_pre - batch_2 ) % ( 128 ) ) = 0)) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 0 V0_2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 8 V1 )) (PreH19 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 16 V2 )) (PreH20 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 24 V3 )) (PreH21 : ((batch_pre % ( 4 ) ) = 0)) (PreH22 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH23 : (no_nan Init )) (PreH24 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH25 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH26 : (output_pre <> 0)) (PreH27 : (input_pre <> 0)) (PreH28 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH29 : (0 <= (Z.shiftr batch_pre 2))) (PreH30 : (batch_pre <> 0)) (PreH31 : (0 < batch_pre)) (PreH32 : ((batch_pre % ( 4 ) ) = 0)) (PreH33 : (input_pre <> 0)) (PreH34 : (output_pre <> 0)) (PreH35 : (no_nan Init )) (PreH36 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH37 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT) ) )) ”
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: fp32) (X: (@list fp32)) (input_2: Z) (V3: (@list Z)) (V2: (@list Z)) (V1: (@list Z)) (V0_2: (@list Z)) (batch_2: Z) (V3_2: (@list Z)) (V2_2: (@list Z)) (V1_2: (@list Z)) (input: Z) (V0: (@list Z)) (batch: Z) (PreH1 : (batch < (8 * sizeof(FLOAT) ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (((batch_pre - batch ) % ( 32 ) ) = 0)) (PreH5 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 8 0 V0 )) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT))))) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH11 : (batch_2 < (32 * sizeof(FLOAT) ))) (PreH12 : (0 <= batch_2)) (PreH13 : (batch_2 <= batch_pre)) (PreH14 : (((batch_pre - batch_2 ) % ( 128 ) ) = 0)) (PreH15 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 0 V0_2 )) (PreH16 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 8 V1 )) (PreH17 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 16 V2 )) (PreH18 : (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 24 V3 )) (PreH19 : ((batch_pre % ( 4 ) ) = 0)) (PreH20 : (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT))))) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH23 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (no_nan Init )) (PreH34 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH35 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
|--
  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT) ) )) ” 
  &&  “ (((Z.shiftr (batch_pre - batch ) 2) + (Z.shiftr batch 2) ) <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (0 <= (Z.shiftr (batch_pre - batch ) 2)) ” 
  &&  “ ((Z.shiftr batch 2) < 8) ” 
  &&  “ (0 <= (Z.shiftr batch 2)) ” 
  &&  “ ((Zlength (V0)) = 8) ” 
  &&  “ (batch < (8 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (((batch_pre - batch ) % ( 32 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch ) 2) 8 0 V0 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input = (input_pre + ((Z.shiftr (batch_pre - batch ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_2 < (32 * sizeof(FLOAT) )) ” 
  &&  “ (0 <= batch_2) ” 
  &&  “ (batch_2 <= batch_pre) ” 
  &&  “ (((batch_pre - batch_2 ) % ( 128 ) ) = 0) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 0 V0_2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 8 V1 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 16 V2 ) ” 
  &&  “ (lane_inv8 (bits32 (Init)) (bitsl (X)) (Z.shiftr (batch_pre - batch_2 ) 2) 32 24 V3 ) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_2 = (input_pre + ((Z.shiftr (batch_pre - batch_2 ) 2) * sizeof(FLOAT)))) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (((output_pre + (0 * sizeof(FLOAT)))) # Float  |-> Init)
  **  (UIntArray.full &(( &( "vmax0" ) )->ₛ "s") 8 V0 )
  **  (UIntArray.full &(( &( "vmax1" ) )->ₛ "s") 8 V1_2 )
  **  (UIntArray.full &(( &( "vmax2" ) )->ₛ "s") 8 V2_2 )
  **  (UIntArray.full &(( &( "vmax3" ) )->ₛ "s") 8 V3_2 )
.

Definition xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31 := xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31_pure -> xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31_aux.

Module Type VC_Correct.

Include rmax_array_Strategy_Correct.

Axiom proof_of_xnn_max_f32_return_wit_1 : xnn_max_f32_return_wit_1.
Axiom proof_of_xnn_max_f32_partial_solve_wit_1 : xnn_max_f32_partial_solve_wit_1.
Axiom proof_of_xnn_reduce_max_f32_safety_wit_1 : xnn_reduce_max_f32_safety_wit_1.
Axiom proof_of_xnn_reduce_max_f32_return_wit_1 : xnn_reduce_max_f32_return_wit_1.
Axiom proof_of_xnn_reduce_max_f32_partial_solve_wit_1 : xnn_reduce_max_f32_partial_solve_wit_1.
Axiom proof_of_xnn_reduce_max_f32_partial_solve_wit_2_pure : xnn_reduce_max_f32_partial_solve_wit_2_pure.
Axiom proof_of_xnn_reduce_max_f32_partial_solve_wit_2 : xnn_reduce_max_f32_partial_solve_wit_2.
Axiom proof_of_xnn_reduce_max_f32_partial_solve_wit_3 : xnn_reduce_max_f32_partial_solve_wit_3.
Axiom proof_of_xnn_reduce_max_f32_partial_solve_wit_4 : xnn_reduce_max_f32_partial_solve_wit_4.
Axiom proof_of_xnn_reduce_max_f32_partial_solve_wit_5 : xnn_reduce_max_f32_partial_solve_wit_5.
Axiom proof_of_xnn_reduce_max_f32_partial_solve_wit_6 : xnn_reduce_max_f32_partial_solve_wit_6.
Axiom proof_of_xnn_reduce_max_f32_partial_solve_wit_7 : xnn_reduce_max_f32_partial_solve_wit_7.
Axiom proof_of_xnn_reduce_max_f32_partial_solve_wit_8 : xnn_reduce_max_f32_partial_solve_wit_8.
Axiom proof_of_xnn_reduce_max_f32_partial_solve_wit_9 : xnn_reduce_max_f32_partial_solve_wit_9.
Axiom proof_of_xnn_reduce_max_f32_partial_solve_wit_10 : xnn_reduce_max_f32_partial_solve_wit_10.
Axiom proof_of_xnn_reduce_max_f32_partial_solve_wit_11 : xnn_reduce_max_f32_partial_solve_wit_11.
Axiom proof_of_xnn_loadu_f32_return_wit_1 : xnn_loadu_f32_return_wit_1.
Axiom proof_of_xnn_loadu_f32_partial_solve_wit_1_pure : xnn_loadu_f32_partial_solve_wit_1_pure.
Axiom proof_of_xnn_loadu_f32_partial_solve_wit_1 : xnn_loadu_f32_partial_solve_wit_1.
Axiom proof_of_xnn_set1_f32_return_wit_1 : xnn_set1_f32_return_wit_1.
Axiom proof_of_xnn_set1_f32_partial_solve_wit_1 : xnn_set1_f32_partial_solve_wit_1.
Axiom proof_of_load_tail_reduce_minmax_f32_safety_wit_1 : load_tail_reduce_minmax_f32_safety_wit_1.
Axiom proof_of_load_tail_reduce_minmax_f32_safety_wit_2 : load_tail_reduce_minmax_f32_safety_wit_2.
Axiom proof_of_load_tail_reduce_minmax_f32_safety_wit_3 : load_tail_reduce_minmax_f32_safety_wit_3.
Axiom proof_of_load_tail_reduce_minmax_f32_safety_wit_4 : load_tail_reduce_minmax_f32_safety_wit_4.
Axiom proof_of_load_tail_reduce_minmax_f32_safety_wit_5 : load_tail_reduce_minmax_f32_safety_wit_5.
Axiom proof_of_load_tail_reduce_minmax_f32_entail_wit_1 : load_tail_reduce_minmax_f32_entail_wit_1.
Axiom proof_of_load_tail_reduce_minmax_f32_entail_wit_2 : load_tail_reduce_minmax_f32_entail_wit_2.
Axiom proof_of_load_tail_reduce_minmax_f32_return_wit_1 : load_tail_reduce_minmax_f32_return_wit_1.
Axiom proof_of_load_tail_reduce_minmax_f32_partial_solve_wit_1 : load_tail_reduce_minmax_f32_partial_solve_wit_1.
Axiom proof_of_load_tail_reduce_minmax_f32_partial_solve_wit_2_pure : load_tail_reduce_minmax_f32_partial_solve_wit_2_pure.
Axiom proof_of_load_tail_reduce_minmax_f32_partial_solve_wit_2 : load_tail_reduce_minmax_f32_partial_solve_wit_2.
Axiom proof_of_load_tail_reduce_minmax_f32_partial_solve_wit_3 : load_tail_reduce_minmax_f32_partial_solve_wit_3.
Axiom proof_of_load_tail_reduce_minmax_f32_partial_solve_wit_4 : load_tail_reduce_minmax_f32_partial_solve_wit_4.
Axiom proof_of_load_tail_reduce_minmax_f32_partial_solve_wit_5 : load_tail_reduce_minmax_f32_partial_solve_wit_5.
Axiom proof_of_load_tail_reduce_minmax_f32_partial_solve_wit_6 : load_tail_reduce_minmax_f32_partial_solve_wit_6.
Axiom proof_of_load_tail_reduce_minmax_f32_partial_solve_wit_7_pure : load_tail_reduce_minmax_f32_partial_solve_wit_7_pure.
Axiom proof_of_load_tail_reduce_minmax_f32_partial_solve_wit_7 : load_tail_reduce_minmax_f32_partial_solve_wit_7.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_1 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_1.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_2 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_2.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_3 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_3.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_4 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_4.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_5 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_5.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_6 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_6.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_7 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_7.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_8 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_8.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_9 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_9.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_10 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_10.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_11 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_11.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_12 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_12.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_13 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_13.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_14 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_14.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_15 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_15.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_16 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_16.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_17 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_17.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_18 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_18.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_19 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_19.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_20 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_20.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_21 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_21.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_22 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_22.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_23 : xnn_f32_rmax_ukernel__avx_u32_acc4_safety_wit_23.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_1 : xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_1.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_2 : xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_2.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_3 : xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_3.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_4 : xnn_f32_rmax_ukernel__avx_u32_acc4_entail_wit_4.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_return_wit_1 : xnn_f32_rmax_ukernel__avx_u32_acc4_return_wit_1.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_1_pure : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_1_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_1 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_1.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_2_pure : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_2_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_2 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_2.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_3_pure : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_3_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_3 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_3.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_4_pure : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_4_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_4 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_4.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_5 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_5.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_6 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_6.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_7 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_7.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_8 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_8.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_9 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_9.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_10_pure : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_10_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_10 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_10.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_11_pure : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_11_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_11 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_11.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_12_pure : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_12_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_12 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_12.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_13_pure : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_13_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_13 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_13.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_14 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_14.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_15 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_15.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_16 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_16.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_17 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_17.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_18 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_18.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_19 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_19.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_20 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_20.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_21 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_21.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_22 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_22.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_23 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_23.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_24 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_24.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_25 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_25.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_26 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_26.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_27 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_27.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_28_pure : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_28_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_28 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_28.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_29 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_29.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_30 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_30.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31_pure : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31 : xnn_f32_rmax_ukernel__avx_u32_acc4_partial_solve_wit_31.

End VC_Correct.
