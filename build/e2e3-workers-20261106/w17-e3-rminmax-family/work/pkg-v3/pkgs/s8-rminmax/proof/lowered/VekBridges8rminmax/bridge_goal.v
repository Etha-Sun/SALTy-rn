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

(*----- Function compare_outputs2 -----*)

Definition compare_outputs2_safety_wit_1 := 
forall (right_pre: Z) (left_pre: Z) (Y1: Z) (Y0: Z) (X1: Z) (X0: Z) (PreH1 : (X0 = Y0)) (PreH2 : (outputs_related X0 Y0 )) (PreH3 : (outputs_related X1 Y1 )) ,
  ((( &( "left" ) )) # Ptr  |-> left_pre)
  **  ((( &( "right" ) )) # Ptr  |-> right_pre)
  **  ((left_pre) # Char  |-> X0)
  **  (((left_pre + (1 * sizeof(CHAR)))) # Char  |-> X1)
  **  ((right_pre) # Char  |-> Y0)
  **  (((right_pre + (1 * sizeof(CHAR)))) # Char  |-> Y1)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition compare_outputs2_safety_wit_2 := 
forall (right_pre: Z) (left_pre: Z) (Y1: Z) (Y0: Z) (X1: Z) (X0: Z) (PreH1 : (X0 = Y0)) (PreH2 : (outputs_related X0 Y0 )) (PreH3 : (outputs_related X1 Y1 )) ,
  ((( &( "left" ) )) # Ptr  |-> left_pre)
  **  ((( &( "right" ) )) # Ptr  |-> right_pre)
  **  ((left_pre) # Char  |-> X0)
  **  (((left_pre + (1 * sizeof(CHAR)))) # Char  |-> X1)
  **  ((right_pre) # Char  |-> Y0)
  **  (((right_pre + (1 * sizeof(CHAR)))) # Char  |-> Y1)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition compare_outputs2_return_wit_1 := 
(
forall (right_pre: Z) (left_pre: Z) (Y1: Z) (Y0: Z) (X1: Z) (X0: Z) (PreH1 : (X0 <> Y0)) (PreH2 : (outputs_related X0 Y0 )) (PreH3 : (outputs_related X1 Y1 )) ,
  ((left_pre) # Char  |-> X0)
  **  (((left_pre + (1 * sizeof(CHAR)))) # Char  |-> X1)
  **  ((right_pre) # Char  |-> Y0)
  **  (((right_pre + (1 * sizeof(CHAR)))) # Char  |-> Y1)
|--
  “ (returned_one 0 ) ”
  &&  ((left_pre) # Char  |-> X0)
  **  (((left_pre + (1 * sizeof(CHAR)))) # Char  |-> X1)
  **  ((right_pre) # Char  |-> Y0)
  **  (((right_pre + (1 * sizeof(CHAR)))) # Char  |-> Y1)
) \/
(
forall (Y1: Z) (Y0: Z) (X1: Z) (X0: Z) (PreH1 : (X0 <> Y0)) (PreH2 : (outputs_related X0 Y0 )) (PreH3 : (outputs_related X1 Y1 )) ,
  TT && emp 
|--
  “ (returned_one 0 ) ”
  &&  emp
).

Definition compare_outputs2_return_wit_1_split_goal_1 := 
forall (Y1: Z) (Y0: Z) (X1: Z) (X0: Z) (PreH1 : (X0 <> Y0)) (PreH2 : (outputs_related X0 Y0 )) (PreH3 : (outputs_related X1 Y1 )) ,
  (returned_one 0 )
.

Definition compare_outputs2_return_wit_2 := 
(
forall (right_pre: Z) (left_pre: Z) (Y1: Z) (Y0: Z) (X1: Z) (X0: Z) (PreH1 : (X1 = Y1)) (PreH2 : (X0 = Y0)) (PreH3 : (outputs_related X0 Y0 )) (PreH4 : (outputs_related X1 Y1 )) ,
  ((left_pre) # Char  |-> X0)
  **  (((left_pre + (1 * sizeof(CHAR)))) # Char  |-> X1)
  **  ((right_pre) # Char  |-> Y0)
  **  (((right_pre + (1 * sizeof(CHAR)))) # Char  |-> Y1)
|--
  “ (returned_one 1 ) ”
  &&  ((left_pre) # Char  |-> X0)
  **  (((left_pre + (1 * sizeof(CHAR)))) # Char  |-> X1)
  **  ((right_pre) # Char  |-> Y0)
  **  (((right_pre + (1 * sizeof(CHAR)))) # Char  |-> Y1)
) \/
(
forall (Y1: Z) (Y0: Z) (X1: Z) (X0: Z) (PreH1 : (X1 = Y1)) (PreH2 : (X0 = Y0)) (PreH3 : (outputs_related X0 Y0 )) (PreH4 : (outputs_related X1 Y1 )) ,
  TT && emp 
|--
  “ (returned_one 1 ) ”
  &&  emp
).

Definition compare_outputs2_return_wit_2_split_goal_1 := 
forall (Y1: Z) (Y0: Z) (X1: Z) (X0: Z) (PreH1 : (X1 = Y1)) (PreH2 : (X0 = Y0)) (PreH3 : (outputs_related X0 Y0 )) (PreH4 : (outputs_related X1 Y1 )) ,
  (returned_one 1 )
.

Definition compare_outputs2_return_wit_3 := 
(
forall (right_pre: Z) (left_pre: Z) (Y1: Z) (Y0: Z) (X1: Z) (X0: Z) (PreH1 : (X1 <> Y1)) (PreH2 : (X0 = Y0)) (PreH3 : (outputs_related X0 Y0 )) (PreH4 : (outputs_related X1 Y1 )) ,
  ((left_pre) # Char  |-> X0)
  **  (((left_pre + (1 * sizeof(CHAR)))) # Char  |-> X1)
  **  ((right_pre) # Char  |-> Y0)
  **  (((right_pre + (1 * sizeof(CHAR)))) # Char  |-> Y1)
|--
  “ (returned_one 0 ) ”
  &&  ((left_pre) # Char  |-> X0)
  **  (((left_pre + (1 * sizeof(CHAR)))) # Char  |-> X1)
  **  ((right_pre) # Char  |-> Y0)
  **  (((right_pre + (1 * sizeof(CHAR)))) # Char  |-> Y1)
) \/
(
forall (Y1: Z) (Y0: Z) (X1: Z) (X0: Z) (PreH1 : (X1 <> Y1)) (PreH2 : (X0 = Y0)) (PreH3 : (outputs_related X0 Y0 )) (PreH4 : (outputs_related X1 Y1 )) ,
  TT && emp 
|--
  “ (returned_one 0 ) ”
  &&  emp
).

Definition compare_outputs2_return_wit_3_split_goal_1 := 
forall (Y1: Z) (Y0: Z) (X1: Z) (X0: Z) (PreH1 : (X1 <> Y1)) (PreH2 : (X0 = Y0)) (PreH3 : (outputs_related X0 Y0 )) (PreH4 : (outputs_related X1 Y1 )) ,
  (returned_one 0 )
.

(*----- Function equivalent -----*)

Definition equivalent_safety_wit_1 := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (0 < n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_rvv_pre <> 0)) (PreH6 : ((-128) <= Imin)) (PreH7 : (Imin <= 127)) (PreH8 : ((-128) <= Imax)) (PreH9 : (Imax <= 127)) ,
  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
  **  (CharArray.full input_pre n_pre A )
  **  ((out_neon_pre) # Char  |-> Imin)
  **  (((out_neon_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  ((out_rvv_pre) # Char  |-> Imin)
  **  (((out_rvv_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition equivalent_safety_wit_2 := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (0 < n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_rvv_pre <> 0)) (PreH6 : ((-128) <= Imin)) (PreH7 : (Imin <= 127)) (PreH8 : ((-128) <= Imax)) (PreH9 : (Imax <= 127)) ,
  (CharArray.full input_pre n_pre A )
  **  ((out_neon_pre) # Char  |-> (rmin_values (Imin) (n_pre) (A)))
  **  (((out_neon_pre + (1 * sizeof(CHAR)))) # Char  |-> (rmax_values (Imax) (n_pre) (A)))
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
  **  ((out_rvv_pre) # Char  |-> Imin)
  **  (((out_rvv_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition equivalent_return_wit_1 := 
(
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (PreH1 : (returned_one retval )) (PreH2 : (0 < n_pre)) (PreH3 : (n_pre <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (out_neon_pre <> 0)) (PreH6 : (out_rvv_pre <> 0)) (PreH7 : ((-128) <= Imin)) (PreH8 : (Imin <= 127)) (PreH9 : ((-128) <= Imax)) (PreH10 : (Imax <= 127)) ,
  ((out_neon_pre) # Char  |-> (rmin_values (Imin) (n_pre) (A)))
  **  (((out_neon_pre + (1 * sizeof(CHAR)))) # Char  |-> (rmax_values (Imax) (n_pre) (A)))
  **  ((out_rvv_pre) # Char  |-> (rmin_values (Imin) (n_pre) (A)))
  **  (((out_rvv_pre + (1 * sizeof(CHAR)))) # Char  |-> (rmax_values (Imax) (n_pre) (A)))
  **  (CharArray.full input_pre n_pre A )
|--
  EX (X1: Z)  (Y1: Z)  (X0: Z)  (Y0: Z) ,
  “ (retval = 1) ” 
  &&  “ (outputs_related X0 Y0 ) ” 
  &&  “ (outputs_related X1 Y1 ) ”
  &&  (CharArray.full input_pre n_pre A )
  **  ((out_neon_pre) # Char  |-> X0)
  **  (((out_neon_pre + (1 * sizeof(CHAR)))) # Char  |-> X1)
  **  ((out_rvv_pre) # Char  |-> Y0)
  **  (((out_rvv_pre + (1 * sizeof(CHAR)))) # Char  |-> Y1)
) \/
(
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (PreH1 : (returned_one retval )) (PreH2 : (0 < n_pre)) (PreH3 : (n_pre <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (out_neon_pre <> 0)) (PreH6 : (out_rvv_pre <> 0)) (PreH7 : ((-128) <= Imin)) (PreH8 : (Imin <= 127)) (PreH9 : ((-128) <= Imax)) (PreH10 : (Imax <= 127)) ,
  TT && emp 
|--
  “ (outputs_related (rmax_values (Imax) (n_pre) (A)) (rmax_values (Imax) (n_pre) (A)) ) ” 
  &&  “ (outputs_related (rmin_values (Imin) (n_pre) (A)) (rmin_values (Imin) (n_pre) (A)) ) ” 
  &&  “ (retval = 1) ”
  &&  emp
).

Definition equivalent_return_wit_1_split_goal_1 := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (PreH1 : (returned_one retval )) (PreH2 : (0 < n_pre)) (PreH3 : (n_pre <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (out_neon_pre <> 0)) (PreH6 : (out_rvv_pre <> 0)) (PreH7 : ((-128) <= Imin)) (PreH8 : (Imin <= 127)) (PreH9 : ((-128) <= Imax)) (PreH10 : (Imax <= 127)) ,
  (outputs_related (rmax_values (Imax) (n_pre) (A)) (rmax_values (Imax) (n_pre) (A)) )
.

Definition equivalent_return_wit_1_split_goal_2 := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (PreH1 : (returned_one retval )) (PreH2 : (0 < n_pre)) (PreH3 : (n_pre <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (out_neon_pre <> 0)) (PreH6 : (out_rvv_pre <> 0)) (PreH7 : ((-128) <= Imin)) (PreH8 : (Imin <= 127)) (PreH9 : ((-128) <= Imax)) (PreH10 : (Imax <= 127)) ,
  (outputs_related (rmin_values (Imin) (n_pre) (A)) (rmin_values (Imin) (n_pre) (A)) )
.

Definition equivalent_return_wit_1_split_goal_3 := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Imax: Z) (Imin: Z) (retval: Z) (PreH1 : (returned_one retval )) (PreH2 : (0 < n_pre)) (PreH3 : (n_pre <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (out_neon_pre <> 0)) (PreH6 : (out_rvv_pre <> 0)) (PreH7 : ((-128) <= Imin)) (PreH8 : (Imin <= 127)) (PreH9 : ((-128) <= Imax)) (PreH10 : (Imax <= 127)) ,
  (retval = 1)
.

Definition equivalent_partial_solve_wit_1_pure := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (0 < n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_rvv_pre <> 0)) (PreH6 : ((-128) <= Imin)) (PreH7 : (Imin <= 127)) (PreH8 : ((-128) <= Imax)) (PreH9 : (Imax <= 127)) ,
  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
  **  (CharArray.full input_pre n_pre A )
  **  ((out_neon_pre) # Char  |-> Imin)
  **  (((out_neon_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  ((out_rvv_pre) # Char  |-> Imin)
  **  (((out_rvv_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (0 < n_pre) ” 
  &&  “ (n_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
.

Definition equivalent_partial_solve_wit_1_aux := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (0 < n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_rvv_pre <> 0)) (PreH6 : ((-128) <= Imin)) (PreH7 : (Imin <= 127)) (PreH8 : ((-128) <= Imax)) (PreH9 : (Imax <= 127)) ,
  (CharArray.full input_pre n_pre A )
  **  ((out_neon_pre) # Char  |-> Imin)
  **  (((out_neon_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  ((out_rvv_pre) # Char  |-> Imin)
  **  (((out_rvv_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (0 < n_pre) ” 
  &&  “ (n_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (n_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_rvv_pre <> 0) ” 
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.full input_pre n_pre A )
  **  ((out_neon_pre) # Char  |-> Imin)
  **  (((out_neon_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  ((out_rvv_pre) # Char  |-> Imin)
  **  (((out_rvv_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
.

Definition equivalent_partial_solve_wit_1 := equivalent_partial_solve_wit_1_pure -> equivalent_partial_solve_wit_1_aux.

Definition equivalent_partial_solve_wit_2_pure := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (0 < n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_rvv_pre <> 0)) (PreH6 : ((-128) <= Imin)) (PreH7 : (Imin <= 127)) (PreH8 : ((-128) <= Imax)) (PreH9 : (Imax <= 127)) ,
  (CharArray.full input_pre n_pre A )
  **  ((out_neon_pre) # Char  |-> (rmin_values (Imin) (n_pre) (A)))
  **  (((out_neon_pre + (1 * sizeof(CHAR)))) # Char  |-> (rmax_values (Imax) (n_pre) (A)))
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
  **  ((out_rvv_pre) # Char  |-> Imin)
  **  (((out_rvv_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (0 < n_pre) ” 
  &&  “ (n_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_rvv_pre <> 0) ” 
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
.

Definition equivalent_partial_solve_wit_2_aux := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (0 < n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_rvv_pre <> 0)) (PreH6 : ((-128) <= Imin)) (PreH7 : (Imin <= 127)) (PreH8 : ((-128) <= Imax)) (PreH9 : (Imax <= 127)) ,
  (CharArray.full input_pre n_pre A )
  **  ((out_neon_pre) # Char  |-> (rmin_values (Imin) (n_pre) (A)))
  **  (((out_neon_pre + (1 * sizeof(CHAR)))) # Char  |-> (rmax_values (Imax) (n_pre) (A)))
  **  ((out_rvv_pre) # Char  |-> Imin)
  **  (((out_rvv_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (0 < n_pre) ” 
  &&  “ (n_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_rvv_pre <> 0) ” 
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (n_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_rvv_pre <> 0) ” 
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.full input_pre n_pre A )
  **  ((out_rvv_pre) # Char  |-> Imin)
  **  (((out_rvv_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  ((out_neon_pre) # Char  |-> (rmin_values (Imin) (n_pre) (A)))
  **  (((out_neon_pre + (1 * sizeof(CHAR)))) # Char  |-> (rmax_values (Imax) (n_pre) (A)))
.

Definition equivalent_partial_solve_wit_2 := equivalent_partial_solve_wit_2_pure -> equivalent_partial_solve_wit_2_aux.

Definition equivalent_partial_solve_wit_3_pure := 
(
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (0 < n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_rvv_pre <> 0)) (PreH6 : ((-128) <= Imin)) (PreH7 : (Imin <= 127)) (PreH8 : ((-128) <= Imax)) (PreH9 : (Imax <= 127)) ,
  (CharArray.full input_pre n_pre A )
  **  ((out_rvv_pre) # Char  |-> (rmin_values (Imin) (n_pre) (A)))
  **  (((out_rvv_pre + (1 * sizeof(CHAR)))) # Char  |-> (rmax_values (Imax) (n_pre) (A)))
  **  ((out_neon_pre) # Char  |-> (rmin_values (Imin) (n_pre) (A)))
  **  (((out_neon_pre + (1 * sizeof(CHAR)))) # Char  |-> (rmax_values (Imax) (n_pre) (A)))
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
|--
  “ (outputs_related (rmax_values (Imax) (n_pre) (A)) (rmax_values (Imax) (n_pre) (A)) ) ” 
  &&  “ (outputs_related (rmin_values (Imin) (n_pre) (A)) (rmin_values (Imin) (n_pre) (A)) ) ”
) \/
(
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (n_pre <= UINT64_MAX)) (PreH2 : (n_pre >= 0)) (PreH3 : (0 < n_pre)) (PreH4 : (n_pre <= INT64_MAX)) (PreH5 : (input_pre <> 0)) (PreH6 : (out_neon_pre <> 0)) (PreH7 : (out_rvv_pre <> 0)) (PreH8 : ((-128) <= Imin)) (PreH9 : (Imin <= 127)) (PreH10 : ((-128) <= Imax)) (PreH11 : (Imax <= 127)) ,
  (CharArray.full input_pre n_pre A )
  **  ((out_rvv_pre) # Char  |-> (rmin_values (Imin) (n_pre) (A)))
  **  (((out_rvv_pre + (1 * sizeof(CHAR)))) # Char  |-> (rmax_values (Imax) (n_pre) (A)))
  **  ((out_neon_pre) # Char  |-> (rmin_values (Imin) (n_pre) (A)))
  **  (((out_neon_pre + (1 * sizeof(CHAR)))) # Char  |-> (rmax_values (Imax) (n_pre) (A)))
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
|--
  “ (outputs_related (rmin_values (Imin) (n_pre) (A)) (rmin_values (Imin) (n_pre) (A)) ) ” 
  &&  “ (outputs_related (rmax_values (Imax) (n_pre) (A)) (rmax_values (Imax) (n_pre) (A)) ) ”
).

Definition equivalent_partial_solve_wit_3_pure_split_goal_1 := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (n_pre <= UINT64_MAX)) (PreH2 : (n_pre >= 0)) (PreH3 : (0 < n_pre)) (PreH4 : (n_pre <= INT64_MAX)) (PreH5 : (input_pre <> 0)) (PreH6 : (out_neon_pre <> 0)) (PreH7 : (out_rvv_pre <> 0)) (PreH8 : ((-128) <= Imin)) (PreH9 : (Imin <= 127)) (PreH10 : ((-128) <= Imax)) (PreH11 : (Imax <= 127)) ,
  (CharArray.full input_pre n_pre A )
  **  ((out_rvv_pre) # Char  |-> (rmin_values (Imin) (n_pre) (A)))
  **  (((out_rvv_pre + (1 * sizeof(CHAR)))) # Char  |-> (rmax_values (Imax) (n_pre) (A)))
  **  ((out_neon_pre) # Char  |-> (rmin_values (Imin) (n_pre) (A)))
  **  (((out_neon_pre + (1 * sizeof(CHAR)))) # Char  |-> (rmax_values (Imax) (n_pre) (A)))
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
|--
  “ (outputs_related (rmin_values (Imin) (n_pre) (A)) (rmin_values (Imin) (n_pre) (A)) ) ”
.

Definition equivalent_partial_solve_wit_3_pure_split_goal_2 := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (n_pre <= UINT64_MAX)) (PreH2 : (n_pre >= 0)) (PreH3 : (0 < n_pre)) (PreH4 : (n_pre <= INT64_MAX)) (PreH5 : (input_pre <> 0)) (PreH6 : (out_neon_pre <> 0)) (PreH7 : (out_rvv_pre <> 0)) (PreH8 : ((-128) <= Imin)) (PreH9 : (Imin <= 127)) (PreH10 : ((-128) <= Imax)) (PreH11 : (Imax <= 127)) ,
  (CharArray.full input_pre n_pre A )
  **  ((out_rvv_pre) # Char  |-> (rmin_values (Imin) (n_pre) (A)))
  **  (((out_rvv_pre + (1 * sizeof(CHAR)))) # Char  |-> (rmax_values (Imax) (n_pre) (A)))
  **  ((out_neon_pre) # Char  |-> (rmin_values (Imin) (n_pre) (A)))
  **  (((out_neon_pre + (1 * sizeof(CHAR)))) # Char  |-> (rmax_values (Imax) (n_pre) (A)))
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
|--
  “ (outputs_related (rmax_values (Imax) (n_pre) (A)) (rmax_values (Imax) (n_pre) (A)) ) ”
.

Definition equivalent_partial_solve_wit_3_aux := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (n_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (0 < n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_rvv_pre <> 0)) (PreH6 : ((-128) <= Imin)) (PreH7 : (Imin <= 127)) (PreH8 : ((-128) <= Imax)) (PreH9 : (Imax <= 127)) ,
  (CharArray.full input_pre n_pre A )
  **  ((out_rvv_pre) # Char  |-> (rmin_values (Imin) (n_pre) (A)))
  **  (((out_rvv_pre + (1 * sizeof(CHAR)))) # Char  |-> (rmax_values (Imax) (n_pre) (A)))
  **  ((out_neon_pre) # Char  |-> (rmin_values (Imin) (n_pre) (A)))
  **  (((out_neon_pre + (1 * sizeof(CHAR)))) # Char  |-> (rmax_values (Imax) (n_pre) (A)))
|--
  “ (outputs_related (rmax_values (Imax) (n_pre) (A)) (rmax_values (Imax) (n_pre) (A)) ) ” 
  &&  “ (outputs_related (rmin_values (Imin) (n_pre) (A)) (rmin_values (Imin) (n_pre) (A)) ) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (n_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_rvv_pre <> 0) ” 
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  ((out_neon_pre) # Char  |-> (rmin_values (Imin) (n_pre) (A)))
  **  (((out_neon_pre + (1 * sizeof(CHAR)))) # Char  |-> (rmax_values (Imax) (n_pre) (A)))
  **  ((out_rvv_pre) # Char  |-> (rmin_values (Imin) (n_pre) (A)))
  **  (((out_rvv_pre + (1 * sizeof(CHAR)))) # Char  |-> (rmax_values (Imax) (n_pre) (A)))
  **  (CharArray.full input_pre n_pre A )
.

Definition equivalent_partial_solve_wit_3 := equivalent_partial_solve_wit_3_pure -> equivalent_partial_solve_wit_3_aux.

Module Type VC_Correct.


Axiom proof_of_compare_outputs2_safety_wit_1 : compare_outputs2_safety_wit_1.
Axiom proof_of_compare_outputs2_safety_wit_2 : compare_outputs2_safety_wit_2.
Axiom proof_of_compare_outputs2_return_wit_1 : compare_outputs2_return_wit_1.
Axiom proof_of_compare_outputs2_return_wit_2 : compare_outputs2_return_wit_2.
Axiom proof_of_compare_outputs2_return_wit_3 : compare_outputs2_return_wit_3.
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
