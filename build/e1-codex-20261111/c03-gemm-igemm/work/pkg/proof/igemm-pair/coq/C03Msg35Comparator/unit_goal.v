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
Require Import C03Msg35Support.Pairing.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.

(*----- Function compare_igemm -----*)

Definition compare_igemm_safety_wit_1 := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= UINT64_MAX)) (PreH3 : (values_agree n_pre X Y )) ,
  ((( &( "i" ) )) # UInt64  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "y" ) )) # Ptr  |-> y_pre)
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  (FloatArray.full x_pre n_pre X )
  **  (FloatArray.full y_pre n_pre Y )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition compare_igemm_safety_wit_2 := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (fp32_eq (Znth (i) (Y) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH2 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (X) (fp32_zero)) )) (PreH3 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (i < n_pre)) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (n_pre <= UINT64_MAX)) (PreH12 : (values_agree n_pre X Y )) (PreH13 : (0 <= n_pre)) (PreH14 : (n_pre <= UINT64_MAX)) (PreH15 : (values_agree n_pre X Y )) ,
  ((( &( "vy" ) )) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  ((( &( "vx" ) )) # Float  |-> (Znth (i) (X) (fp32_zero)))
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "y" ) )) # Ptr  |-> y_pre)
  **  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  (FloatArray.missing_i x_pre i 0 n_pre X )
  **  (((x_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition compare_igemm_safety_wit_3 := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (fp32_eq (Znth (i) (X) (fp32_zero)) (Znth (i) (X) (fp32_zero)) )) (PreH2 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH3 : (0 <= i)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (i < n_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= n_pre)) (PreH10 : (n_pre <= UINT64_MAX)) (PreH11 : (values_agree n_pre X Y )) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= UINT64_MAX)) (PreH14 : (values_agree n_pre X Y )) ,
  ((( &( "vy" ) )) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  ((( &( "vx" ) )) # Float  |-> (Znth (i) (X) (fp32_zero)))
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "y" ) )) # Ptr  |-> y_pre)
  **  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  (FloatArray.missing_i x_pre i 0 n_pre X )
  **  (((x_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition compare_igemm_safety_wit_4 := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (n_pre <= UINT64_MAX)) (PreH5 : (values_agree n_pre X Y )) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= UINT64_MAX)) (PreH8 : (values_agree n_pre X Y )) ,
  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "y" ) )) # Ptr  |-> y_pre)
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  (FloatArray.full x_pre n_pre X )
  **  (FloatArray.full y_pre n_pre Y )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition compare_igemm_entail_wit_1 := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= UINT64_MAX)) (PreH3 : (values_agree n_pre X Y )) ,
  (FloatArray.full x_pre n_pre X )
  **  (FloatArray.full y_pre n_pre Y )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= UINT64_MAX) ” 
  &&  “ (values_agree n_pre X Y ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= UINT64_MAX) ” 
  &&  “ (values_agree n_pre X Y ) ”
  &&  (FloatArray.full x_pre n_pre X )
  **  (FloatArray.full y_pre n_pre Y )
.

Definition compare_igemm_entail_wit_2_1 := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (i < n_pre)) (PreH5 : (fp32_eq (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : (i < n_pre)) (PreH11 : (0 <= i)) (PreH12 : (i <= n_pre)) (PreH13 : (n_pre <= UINT64_MAX)) (PreH14 : (values_agree n_pre X Y )) (PreH15 : (0 <= n_pre)) (PreH16 : (n_pre <= UINT64_MAX)) (PreH17 : (values_agree n_pre X Y )) ,
  (FloatArray.full y_pre n_pre Y )
  **  (FloatArray.full x_pre n_pre X )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (n_pre <= UINT64_MAX) ” 
  &&  “ (values_agree n_pre X Y ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= UINT64_MAX) ” 
  &&  “ (values_agree n_pre X Y ) ”
  &&  (FloatArray.full x_pre n_pre X )
  **  (FloatArray.full y_pre n_pre Y )
.

Definition compare_igemm_entail_wit_2_2 := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (i < n_pre)) (PreH5 : (fp32_ne (Znth (i) (Y) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH6 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (X) (fp32_zero)) )) (PreH7 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= i)) (PreH14 : (i <= n_pre)) (PreH15 : (n_pre <= UINT64_MAX)) (PreH16 : (values_agree n_pre X Y )) (PreH17 : (0 <= n_pre)) (PreH18 : (n_pre <= UINT64_MAX)) (PreH19 : (values_agree n_pre X Y )) ,
  (FloatArray.full y_pre n_pre Y )
  **  (FloatArray.full x_pre n_pre X )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (n_pre <= UINT64_MAX) ” 
  &&  “ (values_agree n_pre X Y ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= UINT64_MAX) ” 
  &&  “ (values_agree n_pre X Y ) ”
  &&  (FloatArray.full x_pre n_pre X )
  **  (FloatArray.full y_pre n_pre Y )
.

Definition compare_igemm_return_wit_1 := 
(
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (n_pre <= UINT64_MAX)) (PreH5 : (values_agree n_pre X Y )) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= UINT64_MAX)) (PreH8 : (values_agree n_pre X Y )) ,
  (FloatArray.full x_pre n_pre X )
  **  (FloatArray.full y_pre n_pre Y )
|--
  “ (comparator_success 1 ) ”
  &&  (FloatArray.full x_pre n_pre X )
  **  (FloatArray.full y_pre n_pre Y )
) \/
(
forall (n_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (n_pre <= UINT64_MAX)) (PreH5 : (values_agree n_pre X Y )) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= UINT64_MAX)) (PreH8 : (values_agree n_pre X Y )) ,
  TT && emp 
|--
  “ (comparator_success 1 ) ”
  &&  emp
).

Definition compare_igemm_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (n_pre <= UINT64_MAX)) (PreH5 : (values_agree n_pre X Y )) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= UINT64_MAX)) (PreH8 : (values_agree n_pre X Y )) ,
  (comparator_success 1 )
.

Definition compare_igemm_return_wit_2 := 
(
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (fp32_eq (Znth (i) (Y) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH2 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (X) (fp32_zero)) )) (PreH3 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (i < n_pre)) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (n_pre <= UINT64_MAX)) (PreH12 : (values_agree n_pre X Y )) (PreH13 : (0 <= n_pre)) (PreH14 : (n_pre <= UINT64_MAX)) (PreH15 : (values_agree n_pre X Y )) ,
  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  (FloatArray.missing_i x_pre i 0 n_pre X )
  **  (((x_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
|--
  “ (comparator_success 0 ) ”
  &&  (FloatArray.full x_pre n_pre X )
  **  (FloatArray.full y_pre n_pre Y )
) \/
(
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (fp32_eq (Znth (i) (Y) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH2 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (X) (fp32_zero)) )) (PreH3 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (i < n_pre)) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (n_pre <= UINT64_MAX)) (PreH12 : (values_agree n_pre X Y )) (PreH13 : (0 <= n_pre)) (PreH14 : (n_pre <= UINT64_MAX)) (PreH15 : (values_agree n_pre X Y )) ,
  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  (FloatArray.missing_i x_pre i 0 n_pre X )
  **  (((x_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
|--
  “ (comparator_success 0 ) ”
  &&  (FloatArray.full x_pre n_pre X )
  **  (FloatArray.full y_pre n_pre Y )
).

Definition compare_igemm_return_wit_2_split_goal_1 := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (fp32_eq (Znth (i) (Y) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH2 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (X) (fp32_zero)) )) (PreH3 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (i < n_pre)) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (n_pre <= UINT64_MAX)) (PreH12 : (values_agree n_pre X Y )) (PreH13 : (0 <= n_pre)) (PreH14 : (n_pre <= UINT64_MAX)) (PreH15 : (values_agree n_pre X Y )) ,
  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  (FloatArray.missing_i x_pre i 0 n_pre X )
  **  (((x_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
|--
  “ (comparator_success 0 ) ”
.

Definition compare_igemm_return_wit_2_split_goal_spatial := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (fp32_eq (Znth (i) (Y) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH2 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (X) (fp32_zero)) )) (PreH3 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (i < n_pre)) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (n_pre <= UINT64_MAX)) (PreH12 : (values_agree n_pre X Y )) (PreH13 : (0 <= n_pre)) (PreH14 : (n_pre <= UINT64_MAX)) (PreH15 : (values_agree n_pre X Y )) ,
  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  (FloatArray.missing_i x_pre i 0 n_pre X )
  **  (((x_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
|--
  (FloatArray.full x_pre n_pre X )
  **  (FloatArray.full y_pre n_pre Y )
.

Definition compare_igemm_return_wit_3 := 
(
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (fp32_eq (Znth (i) (X) (fp32_zero)) (Znth (i) (X) (fp32_zero)) )) (PreH2 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH3 : (0 <= i)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (i < n_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= n_pre)) (PreH10 : (n_pre <= UINT64_MAX)) (PreH11 : (values_agree n_pre X Y )) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= UINT64_MAX)) (PreH14 : (values_agree n_pre X Y )) ,
  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  (FloatArray.missing_i x_pre i 0 n_pre X )
  **  (((x_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
|--
  “ (comparator_success 0 ) ”
  &&  (FloatArray.full x_pre n_pre X )
  **  (FloatArray.full y_pre n_pre Y )
) \/
(
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (fp32_eq (Znth (i) (X) (fp32_zero)) (Znth (i) (X) (fp32_zero)) )) (PreH2 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH3 : (0 <= i)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (i < n_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= n_pre)) (PreH10 : (n_pre <= UINT64_MAX)) (PreH11 : (values_agree n_pre X Y )) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= UINT64_MAX)) (PreH14 : (values_agree n_pre X Y )) ,
  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  (FloatArray.missing_i x_pre i 0 n_pre X )
  **  (((x_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
|--
  “ (comparator_success 0 ) ”
  &&  (FloatArray.full x_pre n_pre X )
  **  (FloatArray.full y_pre n_pre Y )
).

Definition compare_igemm_return_wit_3_split_goal_1 := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (fp32_eq (Znth (i) (X) (fp32_zero)) (Znth (i) (X) (fp32_zero)) )) (PreH2 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH3 : (0 <= i)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (i < n_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= n_pre)) (PreH10 : (n_pre <= UINT64_MAX)) (PreH11 : (values_agree n_pre X Y )) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= UINT64_MAX)) (PreH14 : (values_agree n_pre X Y )) ,
  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  (FloatArray.missing_i x_pre i 0 n_pre X )
  **  (((x_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
|--
  “ (comparator_success 0 ) ”
.

Definition compare_igemm_return_wit_3_split_goal_spatial := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (fp32_eq (Znth (i) (X) (fp32_zero)) (Znth (i) (X) (fp32_zero)) )) (PreH2 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH3 : (0 <= i)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (i < n_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= n_pre)) (PreH10 : (n_pre <= UINT64_MAX)) (PreH11 : (values_agree n_pre X Y )) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= UINT64_MAX)) (PreH14 : (values_agree n_pre X Y )) ,
  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  (FloatArray.missing_i x_pre i 0 n_pre X )
  **  (((x_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
|--
  (FloatArray.full x_pre n_pre X )
  **  (FloatArray.full y_pre n_pre Y )
.

Definition compare_igemm_partial_solve_wit_1_pure := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (n_pre <= UINT64_MAX)) (PreH5 : (values_agree n_pre X Y )) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= UINT64_MAX)) (PreH8 : (values_agree n_pre X Y )) ,
  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "y" ) )) # Ptr  |-> y_pre)
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  (FloatArray.full x_pre n_pre X )
  **  (FloatArray.full y_pre n_pre Y )
|--
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ”
.

Definition compare_igemm_partial_solve_wit_1_aux := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (n_pre <= UINT64_MAX)) (PreH5 : (values_agree n_pre X Y )) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= UINT64_MAX)) (PreH8 : (values_agree n_pre X Y )) ,
  (FloatArray.full x_pre n_pre X )
  **  (FloatArray.full y_pre n_pre Y )
|--
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (n_pre <= UINT64_MAX) ” 
  &&  “ (values_agree n_pre X Y ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= UINT64_MAX) ” 
  &&  “ (values_agree n_pre X Y ) ”
  &&  (FloatArray.full x_pre n_pre X )
  **  (FloatArray.full y_pre n_pre Y )
.

Definition compare_igemm_partial_solve_wit_1 := compare_igemm_partial_solve_wit_1_pure -> compare_igemm_partial_solve_wit_1_aux.

Definition compare_igemm_partial_solve_wit_2_pure := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n_pre)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (n_pre <= UINT64_MAX)) (PreH7 : (values_agree n_pre X Y )) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= UINT64_MAX)) (PreH10 : (values_agree n_pre X Y )) ,
  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  (FloatArray.missing_i x_pre i 0 n_pre X )
  **  (((x_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
  **  ((( &( "y" ) )) # Ptr  |-> y_pre)
  **  (FloatArray.full y_pre n_pre Y )
|--
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ”
.

Definition compare_igemm_partial_solve_wit_2_aux := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n_pre)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (n_pre <= UINT64_MAX)) (PreH7 : (values_agree n_pre X Y )) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= UINT64_MAX)) (PreH10 : (values_agree n_pre X Y )) ,
  (FloatArray.missing_i x_pre i 0 n_pre X )
  **  (((x_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
  **  (FloatArray.full y_pre n_pre Y )
|--
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (n_pre <= UINT64_MAX) ” 
  &&  “ (values_agree n_pre X Y ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= UINT64_MAX) ” 
  &&  “ (values_agree n_pre X Y ) ”
  &&  (FloatArray.full y_pre n_pre Y )
  **  (FloatArray.missing_i x_pre i 0 n_pre X )
  **  (((x_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
.

Definition compare_igemm_partial_solve_wit_2 := compare_igemm_partial_solve_wit_2_pure -> compare_igemm_partial_solve_wit_2_aux.

Definition compare_igemm_partial_solve_wit_3_pure := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (fp32_ne (Znth (i) (Y) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH2 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (X) (fp32_zero)) )) (PreH3 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (i < n_pre)) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (n_pre <= UINT64_MAX)) (PreH12 : (values_agree n_pre X Y )) (PreH13 : (0 <= n_pre)) (PreH14 : (n_pre <= UINT64_MAX)) (PreH15 : (values_agree n_pre X Y )) ,
  ((( &( "vy" ) )) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  ((( &( "vx" ) )) # Float  |-> (Znth (i) (X) (fp32_zero)))
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "y" ) )) # Ptr  |-> y_pre)
  **  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  (FloatArray.missing_i x_pre i 0 n_pre X )
  **  (((x_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
|--
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ”
.

Definition compare_igemm_partial_solve_wit_3_aux := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (fp32_ne (Znth (i) (Y) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH2 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (X) (fp32_zero)) )) (PreH3 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (i < n_pre)) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (n_pre <= UINT64_MAX)) (PreH12 : (values_agree n_pre X Y )) (PreH13 : (0 <= n_pre)) (PreH14 : (n_pre <= UINT64_MAX)) (PreH15 : (values_agree n_pre X Y )) ,
  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  (FloatArray.missing_i x_pre i 0 n_pre X )
  **  (((x_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
|--
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (fp32_ne (Znth (i) (Y) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) ) ” 
  &&  “ (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (X) (fp32_zero)) ) ” 
  &&  “ (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (n_pre <= UINT64_MAX) ” 
  &&  “ (values_agree n_pre X Y ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= UINT64_MAX) ” 
  &&  “ (values_agree n_pre X Y ) ”
  &&  (FloatArray.missing_i x_pre i 0 n_pre X )
  **  (((x_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
  **  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
.

Definition compare_igemm_partial_solve_wit_3 := compare_igemm_partial_solve_wit_3_pure -> compare_igemm_partial_solve_wit_3_aux.

Definition compare_igemm_partial_solve_wit_4_pure := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (fp32_eq (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH2 : (0 <= i)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (i < n_pre)) (PreH7 : (0 <= i)) (PreH8 : (i <= n_pre)) (PreH9 : (n_pre <= UINT64_MAX)) (PreH10 : (values_agree n_pre X Y )) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= UINT64_MAX)) (PreH13 : (values_agree n_pre X Y )) ,
  ((( &( "vy" ) )) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  ((( &( "vx" ) )) # Float  |-> (Znth (i) (X) (fp32_zero)))
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "y" ) )) # Ptr  |-> y_pre)
  **  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  (FloatArray.missing_i x_pre i 0 n_pre X )
  **  (((x_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
|--
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ”
.

Definition compare_igemm_partial_solve_wit_4_aux := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (fp32_eq (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH2 : (0 <= i)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (i < n_pre)) (PreH7 : (0 <= i)) (PreH8 : (i <= n_pre)) (PreH9 : (n_pre <= UINT64_MAX)) (PreH10 : (values_agree n_pre X Y )) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= UINT64_MAX)) (PreH13 : (values_agree n_pre X Y )) ,
  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  (FloatArray.missing_i x_pre i 0 n_pre X )
  **  (((x_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
|--
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (fp32_eq (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (n_pre <= UINT64_MAX) ” 
  &&  “ (values_agree n_pre X Y ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= UINT64_MAX) ” 
  &&  “ (values_agree n_pre X Y ) ”
  &&  (FloatArray.missing_i x_pre i 0 n_pre X )
  **  (((x_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
  **  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
.

Definition compare_igemm_partial_solve_wit_4 := compare_igemm_partial_solve_wit_4_pure -> compare_igemm_partial_solve_wit_4_aux.

Definition compare_igemm_partial_solve_wit_5_pure := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n_pre)) (PreH3 : (fp32_ne (Znth (i) (Y) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH4 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (X) (fp32_zero)) )) (PreH5 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : (i < n_pre)) (PreH11 : (0 <= i)) (PreH12 : (i <= n_pre)) (PreH13 : (n_pre <= UINT64_MAX)) (PreH14 : (values_agree n_pre X Y )) (PreH15 : (0 <= n_pre)) (PreH16 : (n_pre <= UINT64_MAX)) (PreH17 : (values_agree n_pre X Y )) ,
  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  (FloatArray.full x_pre n_pre X )
  **  ((( &( "vy" ) )) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  ((( &( "vx" ) )) # Float  |-> (Znth (i) (X) (fp32_zero)))
  **  ((( &( "y" ) )) # Ptr  |-> y_pre)
  **  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
|--
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ”
.

Definition compare_igemm_partial_solve_wit_5_aux := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n_pre)) (PreH3 : (fp32_ne (Znth (i) (Y) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH4 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (X) (fp32_zero)) )) (PreH5 : (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : (i < n_pre)) (PreH11 : (0 <= i)) (PreH12 : (i <= n_pre)) (PreH13 : (n_pre <= UINT64_MAX)) (PreH14 : (values_agree n_pre X Y )) (PreH15 : (0 <= n_pre)) (PreH16 : (n_pre <= UINT64_MAX)) (PreH17 : (values_agree n_pre X Y )) ,
  (FloatArray.full x_pre n_pre X )
  **  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
|--
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (fp32_ne (Znth (i) (Y) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) ) ” 
  &&  “ (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (X) (fp32_zero)) ) ” 
  &&  “ (fp32_ne (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (n_pre <= UINT64_MAX) ” 
  &&  “ (values_agree n_pre X Y ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= UINT64_MAX) ” 
  &&  “ (values_agree n_pre X Y ) ”
  &&  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  (FloatArray.full x_pre n_pre X )
.

Definition compare_igemm_partial_solve_wit_5 := compare_igemm_partial_solve_wit_5_pure -> compare_igemm_partial_solve_wit_5_aux.

Definition compare_igemm_partial_solve_wit_6_pure := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n_pre)) (PreH3 : (fp32_eq (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (i < n_pre)) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (n_pre <= UINT64_MAX)) (PreH12 : (values_agree n_pre X Y )) (PreH13 : (0 <= n_pre)) (PreH14 : (n_pre <= UINT64_MAX)) (PreH15 : (values_agree n_pre X Y )) ,
  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  (FloatArray.full x_pre n_pre X )
  **  ((( &( "vy" ) )) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  ((( &( "vx" ) )) # Float  |-> (Znth (i) (X) (fp32_zero)))
  **  ((( &( "y" ) )) # Ptr  |-> y_pre)
  **  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
|--
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ”
.

Definition compare_igemm_partial_solve_wit_6_aux := 
forall (n_pre: Z) (y_pre: Z) (x_pre: Z) (Y: (@list fp32)) (X: (@list fp32)) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n_pre)) (PreH3 : (fp32_eq (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) )) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (i < n_pre)) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (n_pre <= UINT64_MAX)) (PreH12 : (values_agree n_pre X Y )) (PreH13 : (0 <= n_pre)) (PreH14 : (n_pre <= UINT64_MAX)) (PreH15 : (values_agree n_pre X Y )) ,
  (FloatArray.full x_pre n_pre X )
  **  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
|--
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (fp32_eq (Znth (i) (X) (fp32_zero)) (Znth (i) (Y) (fp32_zero)) ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (n_pre <= UINT64_MAX) ” 
  &&  “ (values_agree n_pre X Y ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= UINT64_MAX) ” 
  &&  “ (values_agree n_pre X Y ) ”
  &&  (FloatArray.missing_i y_pre i 0 n_pre Y )
  **  (((y_pre + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
  **  (FloatArray.full x_pre n_pre X )
.

Definition compare_igemm_partial_solve_wit_6 := compare_igemm_partial_solve_wit_6_pure -> compare_igemm_partial_solve_wit_6_aux.

Definition compare_igemm_which_implies_wit_1 := 
(
forall (X: (@list fp32)) (i: Z) (n: Z) (x: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) ,
  (FloatArray.full x n X )
|--
  “ (0 <= i) ” 
  &&  “ (i < n) ”
  &&  (FloatArray.missing_i x i 0 n X )
  **  (((x + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
) \/
(
forall (X: (@list fp32)) (i: Z) (n: Z) (x: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) ,
  (FloatArray.full x n X )
|--
  (FloatArray.missing_i x i 0 n X )
  **  (((x + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
).

Definition compare_igemm_which_implies_wit_1_split_goal_spatial := 
forall (X: (@list fp32)) (i: Z) (n: Z) (x: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) ,
  (FloatArray.full x n X )
|--
  (FloatArray.missing_i x i 0 n X )
  **  (((x + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
.

Definition compare_igemm_which_implies_wit_2 := 
(
forall (Y: (@list fp32)) (i: Z) (n: Z) (y: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) ,
  (FloatArray.full y n Y )
|--
  “ (0 <= i) ” 
  &&  “ (i < n) ”
  &&  (FloatArray.missing_i y i 0 n Y )
  **  (((y + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
) \/
(
forall (Y: (@list fp32)) (i: Z) (n: Z) (y: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) ,
  (FloatArray.full y n Y )
|--
  (FloatArray.missing_i y i 0 n Y )
  **  (((y + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
).

Definition compare_igemm_which_implies_wit_2_split_goal_spatial := 
forall (Y: (@list fp32)) (i: Z) (n: Z) (y: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) ,
  (FloatArray.full y n Y )
|--
  (FloatArray.missing_i y i 0 n Y )
  **  (((y + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
.

Definition compare_igemm_which_implies_wit_3 := 
(
forall (X: (@list fp32)) (i: Z) (n: Z) (x: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) ,
  (FloatArray.missing_i x i 0 n X )
  **  (((x + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
|--
  “ (0 <= i) ” 
  &&  “ (i < n) ”
  &&  (FloatArray.full x n X )
) \/
(
forall (X: (@list fp32)) (i: Z) (n: Z) (x: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) ,
  (FloatArray.missing_i x i 0 n X )
  **  (((x + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
|--
  (FloatArray.full x n X )
).

Definition compare_igemm_which_implies_wit_3_split_goal_spatial := 
forall (X: (@list fp32)) (i: Z) (n: Z) (x: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) ,
  (FloatArray.missing_i x i 0 n X )
  **  (((x + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (X) (fp32_zero)))
|--
  (FloatArray.full x n X )
.

Definition compare_igemm_which_implies_wit_4 := 
(
forall (Y: (@list fp32)) (i: Z) (n: Z) (y: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) ,
  (FloatArray.missing_i y i 0 n Y )
  **  (((y + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
|--
  “ (0 <= i) ” 
  &&  “ (i < n) ”
  &&  (FloatArray.full y n Y )
) \/
(
forall (Y: (@list fp32)) (i: Z) (n: Z) (y: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) ,
  (FloatArray.missing_i y i 0 n Y )
  **  (((y + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
|--
  (FloatArray.full y n Y )
).

Definition compare_igemm_which_implies_wit_4_split_goal_spatial := 
forall (Y: (@list fp32)) (i: Z) (n: Z) (y: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) ,
  (FloatArray.missing_i y i 0 n Y )
  **  (((y + (i * sizeof(FLOAT)))) # Float  |-> (Znth (i) (Y) (fp32_zero)))
|--
  (FloatArray.full y n Y )
.

Module Type VC_Correct.

Include exact_array_Strategy_Correct.
Include neon_array_Strategy_Correct.

Axiom proof_of_compare_igemm_safety_wit_1 : compare_igemm_safety_wit_1.
Axiom proof_of_compare_igemm_safety_wit_2 : compare_igemm_safety_wit_2.
Axiom proof_of_compare_igemm_safety_wit_3 : compare_igemm_safety_wit_3.
Axiom proof_of_compare_igemm_safety_wit_4 : compare_igemm_safety_wit_4.
Axiom proof_of_compare_igemm_entail_wit_1 : compare_igemm_entail_wit_1.
Axiom proof_of_compare_igemm_entail_wit_2_1 : compare_igemm_entail_wit_2_1.
Axiom proof_of_compare_igemm_entail_wit_2_2 : compare_igemm_entail_wit_2_2.
Axiom proof_of_compare_igemm_return_wit_1 : compare_igemm_return_wit_1.
Axiom proof_of_compare_igemm_return_wit_2 : compare_igemm_return_wit_2.
Axiom proof_of_compare_igemm_return_wit_3 : compare_igemm_return_wit_3.
Axiom proof_of_compare_igemm_partial_solve_wit_1_pure : compare_igemm_partial_solve_wit_1_pure.
Axiom proof_of_compare_igemm_partial_solve_wit_1 : compare_igemm_partial_solve_wit_1.
Axiom proof_of_compare_igemm_partial_solve_wit_2_pure : compare_igemm_partial_solve_wit_2_pure.
Axiom proof_of_compare_igemm_partial_solve_wit_2 : compare_igemm_partial_solve_wit_2.
Axiom proof_of_compare_igemm_partial_solve_wit_3_pure : compare_igemm_partial_solve_wit_3_pure.
Axiom proof_of_compare_igemm_partial_solve_wit_3 : compare_igemm_partial_solve_wit_3.
Axiom proof_of_compare_igemm_partial_solve_wit_4_pure : compare_igemm_partial_solve_wit_4_pure.
Axiom proof_of_compare_igemm_partial_solve_wit_4 : compare_igemm_partial_solve_wit_4.
Axiom proof_of_compare_igemm_partial_solve_wit_5_pure : compare_igemm_partial_solve_wit_5_pure.
Axiom proof_of_compare_igemm_partial_solve_wit_5 : compare_igemm_partial_solve_wit_5.
Axiom proof_of_compare_igemm_partial_solve_wit_6_pure : compare_igemm_partial_solve_wit_6_pure.
Axiom proof_of_compare_igemm_partial_solve_wit_6 : compare_igemm_partial_solve_wit_6.
Axiom proof_of_compare_igemm_which_implies_wit_1 : compare_igemm_which_implies_wit_1.
Axiom proof_of_compare_igemm_which_implies_wit_2 : compare_igemm_which_implies_wit_2.
Axiom proof_of_compare_igemm_which_implies_wit_3 : compare_igemm_which_implies_wit_3.
Axiom proof_of_compare_igemm_which_implies_wit_4 : compare_igemm_which_implies_wit_4.

End VC_Correct.
