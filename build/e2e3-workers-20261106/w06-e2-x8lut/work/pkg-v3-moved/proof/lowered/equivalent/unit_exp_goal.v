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
Require Import LutSpec.LutSpec.
Require Import Spec.Observation.
Local Open Scope sac.
From AvxStrat Require Import avx2_strategy_goal.
From AvxStrat Require Import avx2_strategy_proof.
From AvxStrat Require Import mod1_strategy_goal.
From AvxStrat Require Import mod1_strategy_proof.

(*----- Function equivalent -----*)

Definition equivalent_safety_wit_1 := 
forall (output_c_pre: Z) (output_b_pre: Z) (output_a_pre: Z) (table_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (N: Z) (PreH1 : (0 <= ((Zlength (A)) - batch_pre ))) (PreH2 : (0 <= batch_pre)) (PreH3 : (0 <= (Zlength (A)))) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= N)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= N)) (PreH8 : (N <= INT64_MAX)) (PreH9 : (N >= (((batch_pre + 127 ) ÷ 128 ) * 128 ))) (PreH10 : ((Zlength (A)) = N)) (PreH11 : (input_pre <> 0)) (PreH12 : (output_a_pre <> 0)) (PreH13 : (output_b_pre <> 0)) (PreH14 : (output_c_pre <> 0)) (PreH15 : ((table_pre % ( 16 ) ) = 0)) ,
  (UCharArray.full input_pre batch_pre (sublist (0) (batch_pre) (A)) )
  **  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full output_b_pre batch_pre (lut_list (TB) ((sublist (0) (batch_pre) (A)))) )
  **  (UCharArray.full (input_pre + (batch_pre * sizeof(UCHAR))) ((Zlength (A)) - batch_pre ) (sublist (batch_pre) ((Zlength (A))) (A)) )
  **  (UCharArray.full output_c_pre batch_pre (lut_list (TB) ((sublist (0) (batch_pre) (A)))) )
  **  (UCharArray.full output_a_pre batch_pre (lut_list (TB) ((sublist (0) (batch_pre) (A)))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  ((( &( "output_a" ) )) # Ptr  |-> output_a_pre)
  **  ((( &( "output_b" ) )) # Ptr  |-> output_b_pre)
  **  ((( &( "output_c" ) )) # Ptr  |-> output_c_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition equivalent_return_wit_1 := 
(
forall (output_c_pre: Z) (output_b_pre: Z) (output_a_pre: Z) (table_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (N: Z) (PreH1 : (0 <= ((Zlength (A)) - batch_pre ))) (PreH2 : (0 <= batch_pre)) (PreH3 : (0 <= (Zlength (A)))) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= N)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= N)) (PreH8 : (N <= INT64_MAX)) (PreH9 : (N >= (((batch_pre + 127 ) ÷ 128 ) * 128 ))) (PreH10 : ((Zlength (A)) = N)) (PreH11 : (input_pre <> 0)) (PreH12 : (output_a_pre <> 0)) (PreH13 : (output_b_pre <> 0)) (PreH14 : (output_c_pre <> 0)) (PreH15 : ((table_pre % ( 16 ) ) = 0)) ,
  (UCharArray.full input_pre batch_pre (sublist (0) (batch_pre) (A)) )
  **  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full output_b_pre batch_pre (lut_list (TB) ((sublist (0) (batch_pre) (A)))) )
  **  (UCharArray.full (input_pre + (batch_pre * sizeof(UCHAR))) ((Zlength (A)) - batch_pre ) (sublist (batch_pre) ((Zlength (A))) (A)) )
  **  (UCharArray.full output_c_pre batch_pre (lut_list (TB) ((sublist (0) (batch_pre) (A)))) )
  **  (UCharArray.full output_a_pre batch_pre (lut_list (TB) ((sublist (0) (batch_pre) (A)))) )
|--
  EX (LC: (@list Z))  (LA: (@list Z))  (LB: (@list Z)) ,
  “ (1 = 1) ” 
  &&  “ (outputs_related LA LB ) ” 
  &&  “ (outputs_related LA LC ) ”
  &&  (UCharArray.full input_pre N A )
  **  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full output_a_pre batch_pre LA )
  **  (UCharArray.full output_b_pre batch_pre LB )
  **  (UCharArray.full output_c_pre batch_pre LC )
) \/
(
forall (output_c_pre: Z) (output_b_pre: Z) (output_a_pre: Z) (table_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (N: Z) (PreH1 : (0 <= ((Zlength (A)) - batch_pre ))) (PreH2 : (0 <= batch_pre)) (PreH3 : (0 <= (Zlength (A)))) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= N)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= N)) (PreH8 : (N <= INT64_MAX)) (PreH9 : (N >= (((batch_pre + 127 ) ÷ 128 ) * 128 ))) (PreH10 : ((Zlength (A)) = N)) (PreH11 : (input_pre <> 0)) (PreH12 : (output_a_pre <> 0)) (PreH13 : (output_b_pre <> 0)) (PreH14 : (output_c_pre <> 0)) (PreH15 : ((table_pre % ( 16 ) ) = 0)) ,
  TT && emp 
|--
  “ (outputs_related (lut_list (TB) ((sublist (0) (batch_pre) (A)))) (lut_list (TB) ((sublist (0) (batch_pre) (A)))) ) ” 
  &&  “ (outputs_related (lut_list (TB) ((sublist (0) (batch_pre) (A)))) (lut_list (TB) ((sublist (0) (batch_pre) (A)))) ) ” 
  &&  “ ((app ((sublist (0) (batch_pre) (A))) ((sublist (batch_pre) (N) (A)))) = A) ”
  &&  emp
).

Definition equivalent_return_wit_1_split_goal_1 := 
forall (output_c_pre: Z) (output_b_pre: Z) (output_a_pre: Z) (table_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (N: Z) (PreH1 : (0 <= ((Zlength (A)) - batch_pre ))) (PreH2 : (0 <= batch_pre)) (PreH3 : (0 <= (Zlength (A)))) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= N)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= N)) (PreH8 : (N <= INT64_MAX)) (PreH9 : (N >= (((batch_pre + 127 ) ÷ 128 ) * 128 ))) (PreH10 : ((Zlength (A)) = N)) (PreH11 : (input_pre <> 0)) (PreH12 : (output_a_pre <> 0)) (PreH13 : (output_b_pre <> 0)) (PreH14 : (output_c_pre <> 0)) (PreH15 : ((table_pre % ( 16 ) ) = 0)) ,
  (outputs_related (lut_list (TB) ((sublist (0) (batch_pre) (A)))) (lut_list (TB) ((sublist (0) (batch_pre) (A)))) )
.

Definition equivalent_return_wit_1_split_goal_2 := 
forall (output_c_pre: Z) (output_b_pre: Z) (output_a_pre: Z) (table_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (N: Z) (PreH1 : (0 <= ((Zlength (A)) - batch_pre ))) (PreH2 : (0 <= batch_pre)) (PreH3 : (0 <= (Zlength (A)))) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= N)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= N)) (PreH8 : (N <= INT64_MAX)) (PreH9 : (N >= (((batch_pre + 127 ) ÷ 128 ) * 128 ))) (PreH10 : ((Zlength (A)) = N)) (PreH11 : (input_pre <> 0)) (PreH12 : (output_a_pre <> 0)) (PreH13 : (output_b_pre <> 0)) (PreH14 : (output_c_pre <> 0)) (PreH15 : ((table_pre % ( 16 ) ) = 0)) ,
  (outputs_related (lut_list (TB) ((sublist (0) (batch_pre) (A)))) (lut_list (TB) ((sublist (0) (batch_pre) (A)))) )
.

Definition equivalent_return_wit_1_split_goal_3 := 
forall (output_c_pre: Z) (output_b_pre: Z) (output_a_pre: Z) (table_pre: Z) (input_pre: Z) (batch_pre: Z) (A: (@list Z)) (N: Z) (PreH1 : (0 <= ((Zlength (A)) - batch_pre ))) (PreH2 : (0 <= batch_pre)) (PreH3 : (0 <= (Zlength (A)))) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= N)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= N)) (PreH8 : (N <= INT64_MAX)) (PreH9 : (N >= (((batch_pre + 127 ) ÷ 128 ) * 128 ))) (PreH10 : ((Zlength (A)) = N)) (PreH11 : (input_pre <> 0)) (PreH12 : (output_a_pre <> 0)) (PreH13 : (output_b_pre <> 0)) (PreH14 : (output_c_pre <> 0)) (PreH15 : ((table_pre % ( 16 ) ) = 0)) ,
  ((app ((sublist (0) (batch_pre) (A))) ((sublist (batch_pre) (N) (A)))) = A)
.

Definition equivalent_partial_solve_wit_1_pure := 
(
forall (output_c_pre: Z) (output_b_pre: Z) (output_a_pre: Z) (table_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (N: Z) (PreH1 : (0 < batch_pre)) (PreH2 : (batch_pre <= N)) (PreH3 : (N <= INT64_MAX)) (PreH4 : (N >= (((batch_pre + 127 ) ÷ 128 ) * 128 ))) (PreH5 : ((Zlength (A)) = N)) (PreH6 : (input_pre <> 0)) (PreH7 : (output_a_pre <> 0)) (PreH8 : (output_b_pre <> 0)) (PreH9 : (output_c_pre <> 0)) (PreH10 : ((table_pre % ( 16 ) ) = 0)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  ((( &( "output_a" ) )) # Ptr  |-> output_a_pre)
  **  ((( &( "output_b" ) )) # Ptr  |-> output_b_pre)
  **  ((( &( "output_c" ) )) # Ptr  |-> output_c_pre)
  **  (UCharArray.full input_pre N A )
  **  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.undef_full output_a_pre batch_pre )
  **  (UCharArray.undef_full output_b_pre batch_pre )
  **  (UCharArray.undef_full output_c_pre batch_pre )
|--
  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= (Zlength (A))) ” 
  &&  “ ((Zlength (A)) <= INT64_MAX) ” 
  &&  “ ((Zlength (A)) >= (((batch_pre + 15 ) ÷ 16 ) * 16 )) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_a_pre <> 0) ” 
  &&  “ ((table_pre % ( 16 ) ) = 0) ” 
  &&  “ (N >= (((batch_pre + 15 ) ÷ 16 ) * 16 )) ”
) \/
(
forall (output_c_pre: Z) (output_b_pre: Z) (output_a_pre: Z) (table_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (N: Z) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : ((batch_pre % ( 1 ) ) = 0)) (PreH4 : (0 <= 256)) (PreH5 : (0 <= N)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= N)) (PreH8 : (N <= INT64_MAX)) (PreH9 : (N >= (((batch_pre + 127 ) ÷ 128 ) * 128 ))) (PreH10 : ((Zlength (A)) = N)) (PreH11 : (input_pre <> 0)) (PreH12 : (output_a_pre <> 0)) (PreH13 : (output_b_pre <> 0)) (PreH14 : (output_c_pre <> 0)) (PreH15 : ((table_pre % ( 16 ) ) = 0)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  ((( &( "output_a" ) )) # Ptr  |-> output_a_pre)
  **  ((( &( "output_b" ) )) # Ptr  |-> output_b_pre)
  **  ((( &( "output_c" ) )) # Ptr  |-> output_c_pre)
  **  (UCharArray.full input_pre N A )
  **  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.undef_full output_a_pre batch_pre )
  **  (UCharArray.undef_full output_b_pre batch_pre )
  **  (UCharArray.undef_full output_c_pre batch_pre )
|--
  “ (N >= (((batch_pre + 15 ) ÷ 16 ) * 16 )) ” 
  &&  “ (N >= (((batch_pre + 15 ) ÷ 16 ) * 16 )) ”
).

Definition equivalent_partial_solve_wit_1_pure_split_goal_1 := 
forall (output_c_pre: Z) (output_b_pre: Z) (output_a_pre: Z) (table_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (N: Z) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : ((batch_pre % ( 1 ) ) = 0)) (PreH4 : (0 <= 256)) (PreH5 : (0 <= N)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= N)) (PreH8 : (N <= INT64_MAX)) (PreH9 : (N >= (((batch_pre + 127 ) ÷ 128 ) * 128 ))) (PreH10 : ((Zlength (A)) = N)) (PreH11 : (input_pre <> 0)) (PreH12 : (output_a_pre <> 0)) (PreH13 : (output_b_pre <> 0)) (PreH14 : (output_c_pre <> 0)) (PreH15 : ((table_pre % ( 16 ) ) = 0)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  ((( &( "output_a" ) )) # Ptr  |-> output_a_pre)
  **  ((( &( "output_b" ) )) # Ptr  |-> output_b_pre)
  **  ((( &( "output_c" ) )) # Ptr  |-> output_c_pre)
  **  (UCharArray.full input_pre N A )
  **  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.undef_full output_a_pre batch_pre )
  **  (UCharArray.undef_full output_b_pre batch_pre )
  **  (UCharArray.undef_full output_c_pre batch_pre )
|--
  “ (N >= (((batch_pre + 15 ) ÷ 16 ) * 16 )) ”
.

Definition equivalent_partial_solve_wit_1_pure_split_goal_2 := 
forall (output_c_pre: Z) (output_b_pre: Z) (output_a_pre: Z) (table_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (N: Z) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : ((batch_pre % ( 1 ) ) = 0)) (PreH4 : (0 <= 256)) (PreH5 : (0 <= N)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= N)) (PreH8 : (N <= INT64_MAX)) (PreH9 : (N >= (((batch_pre + 127 ) ÷ 128 ) * 128 ))) (PreH10 : ((Zlength (A)) = N)) (PreH11 : (input_pre <> 0)) (PreH12 : (output_a_pre <> 0)) (PreH13 : (output_b_pre <> 0)) (PreH14 : (output_c_pre <> 0)) (PreH15 : ((table_pre % ( 16 ) ) = 0)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  ((( &( "output_a" ) )) # Ptr  |-> output_a_pre)
  **  ((( &( "output_b" ) )) # Ptr  |-> output_b_pre)
  **  ((( &( "output_c" ) )) # Ptr  |-> output_c_pre)
  **  (UCharArray.full input_pre N A )
  **  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.undef_full output_a_pre batch_pre )
  **  (UCharArray.undef_full output_b_pre batch_pre )
  **  (UCharArray.undef_full output_c_pre batch_pre )
|--
  “ (N >= (((batch_pre + 15 ) ÷ 16 ) * 16 )) ”
.

Definition equivalent_partial_solve_wit_1_aux := 
forall (output_c_pre: Z) (output_b_pre: Z) (output_a_pre: Z) (table_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (N: Z) (PreH1 : (0 < batch_pre)) (PreH2 : (batch_pre <= N)) (PreH3 : (N <= INT64_MAX)) (PreH4 : (N >= (((batch_pre + 127 ) ÷ 128 ) * 128 ))) (PreH5 : ((Zlength (A)) = N)) (PreH6 : (input_pre <> 0)) (PreH7 : (output_a_pre <> 0)) (PreH8 : (output_b_pre <> 0)) (PreH9 : (output_c_pre <> 0)) (PreH10 : ((table_pre % ( 16 ) ) = 0)) ,
  (UCharArray.full input_pre N A )
  **  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.undef_full output_a_pre batch_pre )
  **  (UCharArray.undef_full output_b_pre batch_pre )
  **  (UCharArray.undef_full output_c_pre batch_pre )
|--
  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= (Zlength (A))) ” 
  &&  “ ((Zlength (A)) <= INT64_MAX) ” 
  &&  “ ((Zlength (A)) >= (((batch_pre + 15 ) ÷ 16 ) * 16 )) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_a_pre <> 0) ” 
  &&  “ ((table_pre % ( 16 ) ) = 0) ” 
  &&  “ (N >= (((batch_pre + 15 ) ÷ 16 ) * 16 )) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= N) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= N) ” 
  &&  “ (N <= INT64_MAX) ” 
  &&  “ (N >= (((batch_pre + 127 ) ÷ 128 ) * 128 )) ” 
  &&  “ ((Zlength (A)) = N) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_a_pre <> 0) ” 
  &&  “ (output_b_pre <> 0) ” 
  &&  “ (output_c_pre <> 0) ” 
  &&  “ ((table_pre % ( 16 ) ) = 0) ”
  &&  (UCharArray.full input_pre (Zlength (A)) A )
  **  (UCharArray.undef_full output_a_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.undef_full output_b_pre batch_pre )
  **  (UCharArray.undef_full output_c_pre batch_pre )
.

Definition equivalent_partial_solve_wit_1 := equivalent_partial_solve_wit_1_pure -> equivalent_partial_solve_wit_1_aux.

Definition equivalent_partial_solve_wit_2_pure := 
forall (output_c_pre: Z) (output_b_pre: Z) (output_a_pre: Z) (table_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (N: Z) (PreH1 : ((batch_pre % ( 1 ) ) = 0)) (PreH2 : (0 <= N)) (PreH3 : (0 < batch_pre)) (PreH4 : (batch_pre <= N)) (PreH5 : (N <= INT64_MAX)) (PreH6 : (N >= (((batch_pre + 127 ) ÷ 128 ) * 128 ))) (PreH7 : ((Zlength (A)) = N)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_a_pre <> 0)) (PreH10 : (output_b_pre <> 0)) (PreH11 : (output_c_pre <> 0)) (PreH12 : ((table_pre % ( 16 ) ) = 0)) ,
  (UCharArray.full input_pre (Zlength (A)) A )
  **  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full output_a_pre batch_pre (lut_list (TB) ((sublist (0) (batch_pre) (A)))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  ((( &( "output_a" ) )) # Ptr  |-> output_a_pre)
  **  ((( &( "output_b" ) )) # Ptr  |-> output_b_pre)
  **  ((( &( "output_c" ) )) # Ptr  |-> output_c_pre)
  **  (UCharArray.undef_full output_b_pre batch_pre )
  **  (UCharArray.undef_full output_c_pre batch_pre )
|--
  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= (Zlength (A))) ” 
  &&  “ ((Zlength (A)) <= INT64_MAX) ” 
  &&  “ ((Zlength (A)) >= (((batch_pre + 127 ) ÷ 128 ) * 128 )) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_c_pre <> 0) ”
.

Definition equivalent_partial_solve_wit_2_aux := 
forall (output_c_pre: Z) (output_b_pre: Z) (output_a_pre: Z) (table_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (N: Z) (PreH1 : ((batch_pre % ( 1 ) ) = 0)) (PreH2 : (0 <= N)) (PreH3 : (0 < batch_pre)) (PreH4 : (batch_pre <= N)) (PreH5 : (N <= INT64_MAX)) (PreH6 : (N >= (((batch_pre + 127 ) ÷ 128 ) * 128 ))) (PreH7 : ((Zlength (A)) = N)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_a_pre <> 0)) (PreH10 : (output_b_pre <> 0)) (PreH11 : (output_c_pre <> 0)) (PreH12 : ((table_pre % ( 16 ) ) = 0)) ,
  (UCharArray.full input_pre (Zlength (A)) A )
  **  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full output_a_pre batch_pre (lut_list (TB) ((sublist (0) (batch_pre) (A)))) )
  **  (UCharArray.undef_full output_b_pre batch_pre )
  **  (UCharArray.undef_full output_c_pre batch_pre )
|--
  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= (Zlength (A))) ” 
  &&  “ ((Zlength (A)) <= INT64_MAX) ” 
  &&  “ ((Zlength (A)) >= (((batch_pre + 127 ) ÷ 128 ) * 128 )) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_c_pre <> 0) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (0 <= (Zlength (A))) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= N) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= N) ” 
  &&  “ (N <= INT64_MAX) ” 
  &&  “ (N >= (((batch_pre + 127 ) ÷ 128 ) * 128 )) ” 
  &&  “ ((Zlength (A)) = N) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_a_pre <> 0) ” 
  &&  “ (output_b_pre <> 0) ” 
  &&  “ (output_c_pre <> 0) ” 
  &&  “ ((table_pre % ( 16 ) ) = 0) ”
  &&  (UCharArray.full input_pre (Zlength (A)) A )
  **  (UCharArray.undef_full output_c_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full output_a_pre batch_pre (lut_list (TB) ((sublist (0) (batch_pre) (A)))) )
  **  (UCharArray.undef_full output_b_pre batch_pre )
.

Definition equivalent_partial_solve_wit_2 := equivalent_partial_solve_wit_2_pure -> equivalent_partial_solve_wit_2_aux.

Definition equivalent_partial_solve_wit_3_pure := 
forall (output_c_pre: Z) (output_b_pre: Z) (output_a_pre: Z) (table_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (N: Z) (PreH1 : (0 <= batch_pre)) (PreH2 : (0 <= (Zlength (A)))) (PreH3 : ((batch_pre % ( 1 ) ) = 0)) (PreH4 : (0 <= N)) (PreH5 : (0 < batch_pre)) (PreH6 : (batch_pre <= N)) (PreH7 : (N <= INT64_MAX)) (PreH8 : (N >= (((batch_pre + 127 ) ÷ 128 ) * 128 ))) (PreH9 : ((Zlength (A)) = N)) (PreH10 : (input_pre <> 0)) (PreH11 : (output_a_pre <> 0)) (PreH12 : (output_b_pre <> 0)) (PreH13 : (output_c_pre <> 0)) (PreH14 : ((table_pre % ( 16 ) ) = 0)) ,
  (UCharArray.full input_pre (Zlength (A)) A )
  **  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full output_c_pre batch_pre (lut_list (TB) ((sublist (0) (batch_pre) (A)))) )
  **  (UCharArray.full output_a_pre batch_pre (lut_list (TB) ((sublist (0) (batch_pre) (A)))) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  ((( &( "output_a" ) )) # Ptr  |-> output_a_pre)
  **  ((( &( "output_b" ) )) # Ptr  |-> output_b_pre)
  **  ((( &( "output_c" ) )) # Ptr  |-> output_c_pre)
  **  (UCharArray.undef_full output_b_pre batch_pre )
|--
  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_b_pre <> 0) ”
.

Definition equivalent_partial_solve_wit_3_aux := 
forall (output_c_pre: Z) (output_b_pre: Z) (output_a_pre: Z) (table_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (N: Z) (PreH1 : (0 <= batch_pre)) (PreH2 : (0 <= (Zlength (A)))) (PreH3 : ((batch_pre % ( 1 ) ) = 0)) (PreH4 : (0 <= N)) (PreH5 : (0 < batch_pre)) (PreH6 : (batch_pre <= N)) (PreH7 : (N <= INT64_MAX)) (PreH8 : (N >= (((batch_pre + 127 ) ÷ 128 ) * 128 ))) (PreH9 : ((Zlength (A)) = N)) (PreH10 : (input_pre <> 0)) (PreH11 : (output_a_pre <> 0)) (PreH12 : (output_b_pre <> 0)) (PreH13 : (output_c_pre <> 0)) (PreH14 : ((table_pre % ( 16 ) ) = 0)) ,
  (UCharArray.full input_pre (Zlength (A)) A )
  **  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full output_c_pre batch_pre (lut_list (TB) ((sublist (0) (batch_pre) (A)))) )
  **  (UCharArray.full output_a_pre batch_pre (lut_list (TB) ((sublist (0) (batch_pre) (A)))) )
  **  (UCharArray.undef_full output_b_pre batch_pre )
|--
  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_b_pre <> 0) ” 
  &&  “ (0 <= ((Zlength (A)) - batch_pre )) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (0 <= (Zlength (A))) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= N) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= N) ” 
  &&  “ (N <= INT64_MAX) ” 
  &&  “ (N >= (((batch_pre + 127 ) ÷ 128 ) * 128 )) ” 
  &&  “ ((Zlength (A)) = N) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_a_pre <> 0) ” 
  &&  “ (output_b_pre <> 0) ” 
  &&  “ (output_c_pre <> 0) ” 
  &&  “ ((table_pre % ( 16 ) ) = 0) ”
  &&  (UCharArray.full input_pre batch_pre (sublist (0) (batch_pre) (A)) )
  **  (UCharArray.undef_full output_b_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full (input_pre + (batch_pre * sizeof(UCHAR))) ((Zlength (A)) - batch_pre ) (sublist (batch_pre) ((Zlength (A))) (A)) )
  **  (UCharArray.full output_c_pre batch_pre (lut_list (TB) ((sublist (0) (batch_pre) (A)))) )
  **  (UCharArray.full output_a_pre batch_pre (lut_list (TB) ((sublist (0) (batch_pre) (A)))) )
.

Definition equivalent_partial_solve_wit_3 := equivalent_partial_solve_wit_3_pure -> equivalent_partial_solve_wit_3_aux.

Module Type VC_Correct.

Include avx2_Strategy_Correct.
Include mod1_Strategy_Correct.

Axiom proof_of_equivalent_safety_wit_1 : equivalent_safety_wit_1.
Axiom proof_of_equivalent_return_wit_1 : equivalent_return_wit_1.
Axiom proof_of_equivalent_partial_solve_wit_1_pure : equivalent_partial_solve_wit_1_pure.
Axiom proof_of_equivalent_partial_solve_wit_1 : equivalent_partial_solve_wit_1.
Axiom proof_of_equivalent_partial_solve_wit_2_pure : equivalent_partial_solve_wit_2_pure.
Axiom proof_of_equivalent_partial_solve_wit_2 : equivalent_partial_solve_wit_2.
Axiom proof_of_equivalent_partial_solve_wit_3_pure : equivalent_partial_solve_wit_3_pure.
Axiom proof_of_equivalent_partial_solve_wit_3 : equivalent_partial_solve_wit_3.

End VC_Correct.
