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
Require Import RmaxBridge.Model.
Require Import RmaxF32.LaneBase.
Require Import RmaxF32.Core.
Require Import RvvLib.RvvLanes.
Require Import VektoSpec.Observation.
Local Open Scope sac.

(*----- Function equivalent -----*)

Definition equivalent_safety_wit_1 := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (vmax: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (0 < batch_pre)) (PreH2 : ((batch_pre % ( 4 ) ) = 0)) (PreH3 : (batch_pre <= UINT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (out_neon_pre <> 0)) (PreH6 : (out_rvv_pre <> 0)) (PreH7 : (vmax_checked vmax )) (PreH8 : (vsl_ok vmax vf )) (PreH9 : (no_nan Init )) (PreH10 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH11 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPredxnn_f32_default_params ( &( "params" ) ) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((out_neon_pre) # Float  |-> Init)
  **  ((out_rvv_pre) # Float  |-> Init)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition equivalent_return_wit_1 := 
(
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (vmax: Z) (Init: fp32) (X: (@list fp32)) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : (0 < batch_pre)) (PreH3 : ((batch_pre % ( 4 ) ) = 0)) (PreH4 : (batch_pre <= UINT64_MAX)) (PreH5 : (input_pre <> 0)) (PreH6 : (out_neon_pre <> 0)) (PreH7 : (out_rvv_pre <> 0)) (PreH8 : (vmax_checked vmax )) (PreH9 : (vsl_ok vmax vf )) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((out_neon_pre) # Float  |-> (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)))
  **  ((out_rvv_pre) # Float  |-> (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)))
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
|--
  EX (L: fp32)  (R: fp32) ,
  “ (retval = 1) ” 
  &&  “ (outputs_related L R ) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((out_neon_pre) # Float  |-> L)
  **  ((out_rvv_pre) # Float  |-> R)
) \/
(
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (vmax: Z) (Init: fp32) (X: (@list fp32)) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : (0 < batch_pre)) (PreH3 : ((batch_pre % ( 4 ) ) = 0)) (PreH4 : (batch_pre <= UINT64_MAX)) (PreH5 : (input_pre <> 0)) (PreH6 : (out_neon_pre <> 0)) (PreH7 : (out_rvv_pre <> 0)) (PreH8 : (vmax_checked vmax )) (PreH9 : (vsl_ok vmax vf )) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  TT && emp 
|--
  “ (outputs_related (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)) (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)) ) ”
  &&  emp
).

Definition equivalent_return_wit_1_split_goal_1 := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (vmax: Z) (Init: fp32) (X: (@list fp32)) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : (0 < batch_pre)) (PreH3 : ((batch_pre % ( 4 ) ) = 0)) (PreH4 : (batch_pre <= UINT64_MAX)) (PreH5 : (input_pre <> 0)) (PreH6 : (out_neon_pre <> 0)) (PreH7 : (out_rvv_pre <> 0)) (PreH8 : (vmax_checked vmax )) (PreH9 : (vsl_ok vmax vf )) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (outputs_related (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)) (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)) )
.

Definition equivalent_partial_solve_wit_1_pure := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (vmax: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (0 < batch_pre)) (PreH2 : ((batch_pre % ( 4 ) ) = 0)) (PreH3 : (batch_pre <= UINT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (out_neon_pre <> 0)) (PreH6 : (out_rvv_pre <> 0)) (PreH7 : (vmax_checked vmax )) (PreH8 : (vsl_ok vmax vf )) (PreH9 : (no_nan Init )) (PreH10 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH11 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((&(( &( "params" ) )->ₛ "unused")) # Char  |-> 0)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((out_neon_pre) # Float  |-> Init)
  **  ((out_rvv_pre) # Float  |-> Init)
|--
  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
.

Definition equivalent_partial_solve_wit_1_aux := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (vmax: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (0 < batch_pre)) (PreH2 : ((batch_pre % ( 4 ) ) = 0)) (PreH3 : (batch_pre <= UINT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (out_neon_pre <> 0)) (PreH6 : (out_rvv_pre <> 0)) (PreH7 : (vmax_checked vmax )) (PreH8 : (vsl_ok vmax vf )) (PreH9 : (no_nan Init )) (PreH10 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH11 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((&(( &( "params" ) )->ₛ "unused")) # Char  |-> 0)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((out_neon_pre) # Float  |-> Init)
  **  ((out_rvv_pre) # Float  |-> Init)
|--
  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (batch_pre <= UINT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_rvv_pre <> 0) ” 
  &&  “ (vmax_checked vmax ) ” 
  &&  “ (vsl_ok vmax vf ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((out_neon_pre) # Float  |-> Init)
  **  ((&(( &( "params" ) )->ₛ "unused")) # Char  |-> 0)
  **  ((out_rvv_pre) # Float  |-> Init)
.

Definition equivalent_partial_solve_wit_1 := equivalent_partial_solve_wit_1_pure -> equivalent_partial_solve_wit_1_aux.

Definition equivalent_partial_solve_wit_2_pure := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (vmax: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (0 < batch_pre)) (PreH2 : ((batch_pre % ( 4 ) ) = 0)) (PreH3 : (batch_pre <= UINT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (out_neon_pre <> 0)) (PreH6 : (out_rvv_pre <> 0)) (PreH7 : (vmax_checked vmax )) (PreH8 : (vsl_ok vmax vf )) (PreH9 : (no_nan Init )) (PreH10 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH11 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((out_neon_pre) # Float  |-> (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)))
  **  ((&(( &( "params" ) )->ₛ "unused")) # Char  |-> 0)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
  **  ((out_rvv_pre) # Float  |-> Init)
|--
  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_rvv_pre <> 0) ” 
  &&  “ (vmax_checked vmax ) ” 
  &&  “ (vsl_ok vmax vf ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
.

Definition equivalent_partial_solve_wit_2_aux := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (vmax: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (0 < batch_pre)) (PreH2 : ((batch_pre % ( 4 ) ) = 0)) (PreH3 : (batch_pre <= UINT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (out_neon_pre <> 0)) (PreH6 : (out_rvv_pre <> 0)) (PreH7 : (vmax_checked vmax )) (PreH8 : (vsl_ok vmax vf )) (PreH9 : (no_nan Init )) (PreH10 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH11 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((out_neon_pre) # Float  |-> (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)))
  **  ((&(( &( "params" ) )->ₛ "unused")) # Char  |-> 0)
  **  ((out_rvv_pre) # Float  |-> Init)
|--
  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_rvv_pre <> 0) ” 
  &&  “ (vmax_checked vmax ) ” 
  &&  “ (vsl_ok vmax vf ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (batch_pre <= UINT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_rvv_pre <> 0) ” 
  &&  “ (vmax_checked vmax ) ” 
  &&  “ (vsl_ok vmax vf ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((out_rvv_pre) # Float  |-> Init)
  **  ((out_neon_pre) # Float  |-> (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)))
  **  ((&(( &( "params" ) )->ₛ "unused")) # Char  |-> 0)
.

Definition equivalent_partial_solve_wit_2 := equivalent_partial_solve_wit_2_pure -> equivalent_partial_solve_wit_2_aux.

Definition equivalent_partial_solve_wit_3_pure := 
(
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (vmax: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (0 < batch_pre)) (PreH2 : ((batch_pre % ( 4 ) ) = 0)) (PreH3 : (batch_pre <= UINT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (out_neon_pre <> 0)) (PreH6 : (out_rvv_pre <> 0)) (PreH7 : (vmax_checked vmax )) (PreH8 : (vsl_ok vmax vf )) (PreH9 : (no_nan Init )) (PreH10 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH11 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((out_rvv_pre) # Float  |-> (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)))
  **  ((out_neon_pre) # Float  |-> (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)))
  **  ((&(( &( "params" ) )->ₛ "unused")) # Char  |-> 0)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
|--
  “ (outputs_related (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)) (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)) ) ”
) \/
(
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (vmax: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (0 < batch_pre)) (PreH4 : ((batch_pre % ( 4 ) ) = 0)) (PreH5 : (batch_pre <= UINT64_MAX)) (PreH6 : (input_pre <> 0)) (PreH7 : (out_neon_pre <> 0)) (PreH8 : (out_rvv_pre <> 0)) (PreH9 : (vmax_checked vmax )) (PreH10 : (vsl_ok vmax vf )) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((out_rvv_pre) # Float  |-> (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)))
  **  ((out_neon_pre) # Float  |-> (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)))
  **  ((&(( &( "params" ) )->ₛ "unused")) # Char  |-> 0)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
|--
  “ (outputs_related (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)) (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)) ) ”
).

Definition equivalent_partial_solve_wit_3_pure_split_goal_1 := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (vmax: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (0 < batch_pre)) (PreH4 : ((batch_pre % ( 4 ) ) = 0)) (PreH5 : (batch_pre <= UINT64_MAX)) (PreH6 : (input_pre <> 0)) (PreH7 : (out_neon_pre <> 0)) (PreH8 : (out_rvv_pre <> 0)) (PreH9 : (vmax_checked vmax )) (PreH10 : (vsl_ok vmax vf )) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((out_rvv_pre) # Float  |-> (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)))
  **  ((out_neon_pre) # Float  |-> (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)))
  **  ((&(( &( "params" ) )->ₛ "unused")) # Char  |-> 0)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
|--
  “ (outputs_related (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)) (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)) ) ”
.

Definition equivalent_partial_solve_wit_3_aux := 
forall (out_rvv_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (vmax: Z) (Init: fp32) (X: (@list fp32)) (PreH1 : (0 < batch_pre)) (PreH2 : ((batch_pre % ( 4 ) ) = 0)) (PreH3 : (batch_pre <= UINT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (out_neon_pre <> 0)) (PreH6 : (out_rvv_pre <> 0)) (PreH7 : (vmax_checked vmax )) (PreH8 : (vsl_ok vmax vf )) (PreH9 : (no_nan Init )) (PreH10 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH11 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((out_rvv_pre) # Float  |-> (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)))
  **  ((out_neon_pre) # Float  |-> (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)))
  **  ((&(( &( "params" ) )->ₛ "unused")) # Char  |-> 0)
|--
  “ (outputs_related (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)) (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)) ) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (batch_pre <= UINT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_rvv_pre <> 0) ” 
  &&  “ (vmax_checked vmax ) ” 
  &&  “ (vsl_ok vmax vf ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  ((out_neon_pre) # Float  |-> (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)))
  **  ((out_rvv_pre) # Float  |-> (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)))
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((&(( &( "params" ) )->ₛ "unused")) # Char  |-> 0)
.

Definition equivalent_partial_solve_wit_3 := equivalent_partial_solve_wit_3_pure -> equivalent_partial_solve_wit_3_aux.

Module Type VC_Correct.


Axiom proof_of_equivalent_safety_wit_1 : equivalent_safety_wit_1.
Axiom proof_of_equivalent_return_wit_1 : equivalent_return_wit_1.
Axiom proof_of_equivalent_partial_solve_wit_1_pure : equivalent_partial_solve_wit_1_pure.
Axiom proof_of_equivalent_partial_solve_wit_1 : equivalent_partial_solve_wit_1.
Axiom proof_of_equivalent_partial_solve_wit_2_pure : equivalent_partial_solve_wit_2_pure.
Axiom proof_of_equivalent_partial_solve_wit_2 : equivalent_partial_solve_wit_2.
Axiom proof_of_equivalent_partial_solve_wit_3_pure : equivalent_partial_solve_wit_3_pure.
Axiom proof_of_equivalent_partial_solve_wit_3 : equivalent_partial_solve_wit_3.

End VC_Correct.
