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
Require Import VekLib.Vspec.
Require Import VektoSpec.Observation.
Local Open Scope sac.

(*----- Function compare_outputs -----*)

Definition compare_outputs_return_wit_1 := 
(
forall (right_pre: Z) (left_pre: Z) (Y: Z) (X: Z) (PreH1 : (X <> Y)) (PreH2 : (outputs_related X Y )) ,
  ((left_pre) # UChar  |-> X)
  **  ((right_pre) # UChar  |-> Y)
|--
  “ (returned_one 0 ) ”
  &&  ((left_pre) # UChar  |-> X)
  **  ((right_pre) # UChar  |-> Y)
) \/
(
forall (Y: Z) (X: Z) (PreH1 : (X <> Y)) (PreH2 : (outputs_related X Y )) ,
  TT && emp 
|--
  “ (returned_one 0 ) ”
  &&  emp
).

Definition compare_outputs_return_wit_1_split_goal_1 := 
forall (Y: Z) (X: Z) (PreH1 : (X <> Y)) (PreH2 : (outputs_related X Y )) ,
  (returned_one 0 )
.

Definition compare_outputs_return_wit_2 := 
(
forall (right_pre: Z) (left_pre: Z) (Y: Z) (X: Z) (PreH1 : (X = Y)) (PreH2 : (outputs_related X Y )) ,
  ((left_pre) # UChar  |-> X)
  **  ((right_pre) # UChar  |-> Y)
|--
  “ (returned_one 1 ) ”
  &&  ((left_pre) # UChar  |-> X)
  **  ((right_pre) # UChar  |-> Y)
) \/
(
forall (Y: Z) (X: Z) (PreH1 : (X = Y)) (PreH2 : (outputs_related X Y )) ,
  TT && emp 
|--
  “ (returned_one 1 ) ”
  &&  emp
).

Definition compare_outputs_return_wit_2_split_goal_1 := 
forall (Y: Z) (X: Z) (PreH1 : (X = Y)) (PreH2 : (outputs_related X Y )) ,
  (returned_one 1 )
.

(*----- Function equivalent -----*)

Definition equivalent_safety_wit_1 := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (0 < n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_rvv_pre <> 0)) (PreH6 : (0 <= Init)) (PreH7 : (Init <= 255)) ,
  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
  **  (UCharArray.full input_pre n_pre A )
  **  ((out_neon_pre) # UChar  |-> Init)
  **  ((out_rvv_pre) # UChar  |-> Init)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition equivalent_safety_wit_2 := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (0 < n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_rvv_pre <> 0)) (PreH6 : (0 <= Init)) (PreH7 : (Init <= 255)) ,
  (UCharArray.full input_pre n_pre A )
  **  ((out_neon_pre) # UChar  |-> (rmax_values (Init) (n_pre) (A)))
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
  **  ((out_rvv_pre) # UChar  |-> Init)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition equivalent_return_wit_1 := 
(
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (PreH1 : (returned_one retval )) (PreH2 : (0 < n_pre)) (PreH3 : (n_pre <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (out_neon_pre <> 0)) (PreH6 : (out_rvv_pre <> 0)) (PreH7 : (0 <= Init)) (PreH8 : (Init <= 255)) ,
  ((out_neon_pre) # UChar  |-> (rmax_values (Init) (n_pre) (A)))
  **  ((out_rvv_pre) # UChar  |-> (rmax_values (Init) (n_pre) (A)))
  **  (UCharArray.full input_pre n_pre A )
|--
  EX (X: Z)  (Y: Z) ,
  “ (retval = 1) ” 
  &&  “ (outputs_related X Y ) ”
  &&  (UCharArray.full input_pre n_pre A )
  **  ((out_neon_pre) # UChar  |-> X)
  **  ((out_rvv_pre) # UChar  |-> Y)
) \/
(
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (PreH1 : (returned_one retval )) (PreH2 : (0 < n_pre)) (PreH3 : (n_pre <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (out_neon_pre <> 0)) (PreH6 : (out_rvv_pre <> 0)) (PreH7 : (0 <= Init)) (PreH8 : (Init <= 255)) ,
  TT && emp 
|--
  “ (outputs_related (rmax_values (Init) (n_pre) (A)) (rmax_values (Init) (n_pre) (A)) ) ” 
  &&  “ (retval = 1) ”
  &&  emp
).

Definition equivalent_return_wit_1_split_goal_1 := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (PreH1 : (returned_one retval )) (PreH2 : (0 < n_pre)) (PreH3 : (n_pre <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (out_neon_pre <> 0)) (PreH6 : (out_rvv_pre <> 0)) (PreH7 : (0 <= Init)) (PreH8 : (Init <= 255)) ,
  (outputs_related (rmax_values (Init) (n_pre) (A)) (rmax_values (Init) (n_pre) (A)) )
.

Definition equivalent_return_wit_1_split_goal_2 := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Init: Z) (retval: Z) (PreH1 : (returned_one retval )) (PreH2 : (0 < n_pre)) (PreH3 : (n_pre <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (out_neon_pre <> 0)) (PreH6 : (out_rvv_pre <> 0)) (PreH7 : (0 <= Init)) (PreH8 : (Init <= 255)) ,
  (retval = 1)
.

Definition equivalent_partial_solve_wit_1_pure := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (0 < n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_rvv_pre <> 0)) (PreH6 : (0 <= Init)) (PreH7 : (Init <= 255)) ,
  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
  **  (UCharArray.full input_pre n_pre A )
  **  ((out_neon_pre) # UChar  |-> Init)
  **  ((out_rvv_pre) # UChar  |-> Init)
|--
  “ (0 < n_pre) ” 
  &&  “ (n_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (0 <= Init) ” 
  &&  “ (Init <= 255) ”
.

Definition equivalent_partial_solve_wit_1_aux := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (0 < n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_rvv_pre <> 0)) (PreH6 : (0 <= Init)) (PreH7 : (Init <= 255)) ,
  (UCharArray.full input_pre n_pre A )
  **  ((out_neon_pre) # UChar  |-> Init)
  **  ((out_rvv_pre) # UChar  |-> Init)
|--
  “ (0 < n_pre) ” 
  &&  “ (n_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (0 <= Init) ” 
  &&  “ (Init <= 255) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (n_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_rvv_pre <> 0) ” 
  &&  “ (0 <= Init) ” 
  &&  “ (Init <= 255) ”
  &&  (UCharArray.full input_pre n_pre A )
  **  ((out_neon_pre) # UChar  |-> Init)
  **  ((out_rvv_pre) # UChar  |-> Init)
.

Definition equivalent_partial_solve_wit_1 := equivalent_partial_solve_wit_1_pure -> equivalent_partial_solve_wit_1_aux.

Definition equivalent_partial_solve_wit_2_pure := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (0 < n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_rvv_pre <> 0)) (PreH6 : (0 <= Init)) (PreH7 : (Init <= 255)) ,
  (UCharArray.full input_pre n_pre A )
  **  ((out_neon_pre) # UChar  |-> (rmax_values (Init) (n_pre) (A)))
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
  **  ((out_rvv_pre) # UChar  |-> Init)
|--
  “ (0 < n_pre) ” 
  &&  “ (n_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_rvv_pre <> 0) ” 
  &&  “ (0 <= Init) ” 
  &&  “ (Init <= 255) ”
.

Definition equivalent_partial_solve_wit_2_aux := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (0 < n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_rvv_pre <> 0)) (PreH6 : (0 <= Init)) (PreH7 : (Init <= 255)) ,
  (UCharArray.full input_pre n_pre A )
  **  ((out_neon_pre) # UChar  |-> (rmax_values (Init) (n_pre) (A)))
  **  ((out_rvv_pre) # UChar  |-> Init)
|--
  “ (0 < n_pre) ” 
  &&  “ (n_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_rvv_pre <> 0) ” 
  &&  “ (0 <= Init) ” 
  &&  “ (Init <= 255) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (n_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_rvv_pre <> 0) ” 
  &&  “ (0 <= Init) ” 
  &&  “ (Init <= 255) ”
  &&  (UCharArray.full input_pre n_pre A )
  **  ((out_rvv_pre) # UChar  |-> Init)
  **  ((out_neon_pre) # UChar  |-> (rmax_values (Init) (n_pre) (A)))
.

Definition equivalent_partial_solve_wit_2 := equivalent_partial_solve_wit_2_pure -> equivalent_partial_solve_wit_2_aux.

Definition equivalent_partial_solve_wit_3_pure := 
(
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (0 < n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_rvv_pre <> 0)) (PreH6 : (0 <= Init)) (PreH7 : (Init <= 255)) ,
  (UCharArray.full input_pre n_pre A )
  **  ((out_rvv_pre) # UChar  |-> (rmax_values (Init) (n_pre) (A)))
  **  ((out_neon_pre) # UChar  |-> (rmax_values (Init) (n_pre) (A)))
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
|--
  “ (outputs_related (rmax_values (Init) (n_pre) (A)) (rmax_values (Init) (n_pre) (A)) ) ”
) \/
(
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (n_pre <= UINT64_MAX)) (PreH2 : (n_pre >= 0)) (PreH3 : (0 < n_pre)) (PreH4 : (n_pre <= INT64_MAX)) (PreH5 : (input_pre <> 0)) (PreH6 : (out_neon_pre <> 0)) (PreH7 : (out_rvv_pre <> 0)) (PreH8 : (0 <= Init)) (PreH9 : (Init <= 255)) ,
  (UCharArray.full input_pre n_pre A )
  **  ((out_rvv_pre) # UChar  |-> (rmax_values (Init) (n_pre) (A)))
  **  ((out_neon_pre) # UChar  |-> (rmax_values (Init) (n_pre) (A)))
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
|--
  “ (outputs_related (rmax_values (Init) (n_pre) (A)) (rmax_values (Init) (n_pre) (A)) ) ”
).

Definition equivalent_partial_solve_wit_3_pure_split_goal_1 := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (n_pre <= UINT64_MAX)) (PreH2 : (n_pre >= 0)) (PreH3 : (0 < n_pre)) (PreH4 : (n_pre <= INT64_MAX)) (PreH5 : (input_pre <> 0)) (PreH6 : (out_neon_pre <> 0)) (PreH7 : (out_rvv_pre <> 0)) (PreH8 : (0 <= Init)) (PreH9 : (Init <= 255)) ,
  (UCharArray.full input_pre n_pre A )
  **  ((out_rvv_pre) # UChar  |-> (rmax_values (Init) (n_pre) (A)))
  **  ((out_neon_pre) # UChar  |-> (rmax_values (Init) (n_pre) (A)))
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
|--
  “ (outputs_related (rmax_values (Init) (n_pre) (A)) (rmax_values (Init) (n_pre) (A)) ) ”
.

Definition equivalent_partial_solve_wit_3_aux := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (0 < n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_rvv_pre <> 0)) (PreH6 : (0 <= Init)) (PreH7 : (Init <= 255)) ,
  (UCharArray.full input_pre n_pre A )
  **  ((out_rvv_pre) # UChar  |-> (rmax_values (Init) (n_pre) (A)))
  **  ((out_neon_pre) # UChar  |-> (rmax_values (Init) (n_pre) (A)))
|--
  “ (outputs_related (rmax_values (Init) (n_pre) (A)) (rmax_values (Init) (n_pre) (A)) ) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (n_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_rvv_pre <> 0) ” 
  &&  “ (0 <= Init) ” 
  &&  “ (Init <= 255) ”
  &&  ((out_neon_pre) # UChar  |-> (rmax_values (Init) (n_pre) (A)))
  **  ((out_rvv_pre) # UChar  |-> (rmax_values (Init) (n_pre) (A)))
  **  (UCharArray.full input_pre n_pre A )
.

Definition equivalent_partial_solve_wit_3 := equivalent_partial_solve_wit_3_pure -> equivalent_partial_solve_wit_3_aux.

Module Type VC_Correct.


Axiom proof_of_compare_outputs_return_wit_1 : compare_outputs_return_wit_1.
Axiom proof_of_compare_outputs_return_wit_2 : compare_outputs_return_wit_2.
Axiom proof_of_equivalent_safety_wit_1 : equivalent_safety_wit_1.
Axiom proof_of_equivalent_safety_wit_2 : equivalent_safety_wit_2.
Axiom proof_of_equivalent_return_wit_1 : equivalent_return_wit_1.
Axiom proof_of_equivalent_partial_solve_wit_1_pure : equivalent_partial_solve_wit_1_pure.
Axiom proof_of_equivalent_partial_solve_wit_1 : equivalent_partial_solve_wit_1.
Axiom proof_of_equivalent_partial_solve_wit_2_pure : equivalent_partial_solve_wit_2_pure.
Axiom proof_of_equivalent_partial_solve_wit_2 : equivalent_partial_solve_wit_2.
Axiom proof_of_equivalent_partial_solve_wit_3_pure : equivalent_partial_solve_wit_3_pure.
Axiom proof_of_equivalent_partial_solve_wit_3 : equivalent_partial_solve_wit_3.

End VC_Correct.
