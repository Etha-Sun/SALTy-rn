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
Require Import VcvtLanes.LaneBase.
Require Import VcvtLanes.NeonLanes.
Require Import VcvtLanes.AvxLanes.
Require Import VektoSpec.Observation.
Local Open Scope sac.

(*----- Function equivalent -----*)

Definition equivalent_return_wit_1 := 
(
forall (scale_pre: fp32) (zero_point_pre: Z) (out_avx_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (X: (@list Z)) (L_2: (@list fp32)) (L_3: (@list fp32)) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : (cvt_avx_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L_3 )) (PreH3 : (cvt_neon_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L_2 )) (PreH4 : (0 < batch_pre)) (PreH5 : (batch_pre <= 2305843009213693951)) (PreH6 : ((Zlength (X)) = (batch_pre + 7 ))) (PreH7 : ((-128) <= zero_point_pre)) (PreH8 : (zero_point_pre <= 127)) (PreH9 : (input_pre <> 0)) (PreH10 : (out_neon_pre <> 0)) (PreH11 : (out_avx_pre <> 0)) ,
  (FloatArray.full out_neon_pre batch_pre L_2 )
  **  (FloatArray.full out_avx_pre batch_pre L_3 )
  **  (CharArray.full input_pre (batch_pre + 7 ) X )
|--
  EX (L: (@list fp32))  (R: (@list fp32)) ,
  “ (retval = 1) ” 
  &&  “ (outputs_related L R ) ”
  &&  (CharArray.full input_pre (batch_pre + 7 ) X )
  **  (FloatArray.full out_neon_pre batch_pre L )
  **  (FloatArray.full out_avx_pre batch_pre R )
) \/
(
forall (scale_pre: fp32) (zero_point_pre: Z) (out_avx_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (X: (@list Z)) (L_2: (@list fp32)) (L_3: (@list fp32)) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : (cvt_avx_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L_3 )) (PreH3 : (cvt_neon_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L_2 )) (PreH4 : (0 < batch_pre)) (PreH5 : (batch_pre <= 2305843009213693951)) (PreH6 : ((Zlength (X)) = (batch_pre + 7 ))) (PreH7 : ((-128) <= zero_point_pre)) (PreH8 : (zero_point_pre <= 127)) (PreH9 : (input_pre <> 0)) (PreH10 : (out_neon_pre <> 0)) (PreH11 : (out_avx_pre <> 0)) ,
  TT && emp 
|--
  “ (outputs_related L_2 L_3 ) ”
  &&  emp
).

Definition equivalent_return_wit_1_split_goal_1 := 
forall (scale_pre: fp32) (zero_point_pre: Z) (out_avx_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (X: (@list Z)) (L_2: (@list fp32)) (L_3: (@list fp32)) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : (cvt_avx_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L_3 )) (PreH3 : (cvt_neon_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L_2 )) (PreH4 : (0 < batch_pre)) (PreH5 : (batch_pre <= 2305843009213693951)) (PreH6 : ((Zlength (X)) = (batch_pre + 7 ))) (PreH7 : ((-128) <= zero_point_pre)) (PreH8 : (zero_point_pre <= 127)) (PreH9 : (input_pre <> 0)) (PreH10 : (out_neon_pre <> 0)) (PreH11 : (out_avx_pre <> 0)) ,
  (outputs_related L_2 L_3 )
.

Definition equivalent_partial_solve_wit_1_pure := 
(
forall (scale_pre: fp32) (zero_point_pre: Z) (out_avx_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (X: (@list Z)) (PreH1 : (0 < batch_pre)) (PreH2 : (batch_pre <= 2305843009213693951)) (PreH3 : ((Zlength (X)) = (batch_pre + 7 ))) (PreH4 : ((-128) <= zero_point_pre)) (PreH5 : (zero_point_pre <= 127)) (PreH6 : (input_pre <> 0)) (PreH7 : (out_neon_pre <> 0)) (PreH8 : (out_avx_pre <> 0)) ,
  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "scale")) # Float  |-> scale_pre)
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "zero_point")) # Int  |-> zero_point_pre)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx" ) )) # Ptr  |-> out_avx_pre)
  **  ((( &( "zero_point" ) )) # Int  |-> zero_point_pre)
  **  ((( &( "scale" ) )) # Float  |-> scale_pre)
  **  (CharArray.full input_pre (batch_pre + 7 ) X )
  **  (FloatArray.undef_full out_neon_pre batch_pre )
  **  (FloatArray.undef_full out_avx_pre batch_pre )
|--
  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ ((Zlength (X)) = (batch_pre + 7 )) ” 
  &&  “ ((-128) <= zero_point_pre) ” 
  &&  “ (zero_point_pre <= 127) ” 
  &&  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ”
) \/
(
forall (scale_pre: fp32) (zero_point_pre: Z) (out_avx_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (X: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (zero_point_pre <= INT_MAX)) (PreH4 : (zero_point_pre >= INT_MIN)) (PreH5 : (0 < batch_pre)) (PreH6 : (batch_pre <= 2305843009213693951)) (PreH7 : ((Zlength (X)) = (batch_pre + 7 ))) (PreH8 : ((-128) <= zero_point_pre)) (PreH9 : (zero_point_pre <= 127)) (PreH10 : (input_pre <> 0)) (PreH11 : (out_neon_pre <> 0)) (PreH12 : (out_avx_pre <> 0)) ,
  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "scale")) # Float  |-> scale_pre)
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "zero_point")) # Int  |-> zero_point_pre)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx" ) )) # Ptr  |-> out_avx_pre)
  **  ((( &( "zero_point" ) )) # Int  |-> zero_point_pre)
  **  ((( &( "scale" ) )) # Float  |-> scale_pre)
  **  (CharArray.full input_pre (batch_pre + 7 ) X )
  **  (FloatArray.undef_full out_neon_pre batch_pre )
  **  (FloatArray.undef_full out_avx_pre batch_pre )
|--
  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ”
).

Definition equivalent_partial_solve_wit_1_pure_split_goal_1 := 
forall (scale_pre: fp32) (zero_point_pre: Z) (out_avx_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (X: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (zero_point_pre <= INT_MAX)) (PreH4 : (zero_point_pre >= INT_MIN)) (PreH5 : (0 < batch_pre)) (PreH6 : (batch_pre <= 2305843009213693951)) (PreH7 : ((Zlength (X)) = (batch_pre + 7 ))) (PreH8 : ((-128) <= zero_point_pre)) (PreH9 : (zero_point_pre <= 127)) (PreH10 : (input_pre <> 0)) (PreH11 : (out_neon_pre <> 0)) (PreH12 : (out_avx_pre <> 0)) ,
  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "scale")) # Float  |-> scale_pre)
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "zero_point")) # Int  |-> zero_point_pre)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx" ) )) # Ptr  |-> out_avx_pre)
  **  ((( &( "zero_point" ) )) # Int  |-> zero_point_pre)
  **  ((( &( "scale" ) )) # Float  |-> scale_pre)
  **  (CharArray.full input_pre (batch_pre + 7 ) X )
  **  (FloatArray.undef_full out_neon_pre batch_pre )
  **  (FloatArray.undef_full out_avx_pre batch_pre )
|--
  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ”
.

Definition equivalent_partial_solve_wit_1_aux := 
forall (scale_pre: fp32) (zero_point_pre: Z) (out_avx_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (X: (@list Z)) (PreH1 : (0 < batch_pre)) (PreH2 : (batch_pre <= 2305843009213693951)) (PreH3 : ((Zlength (X)) = (batch_pre + 7 ))) (PreH4 : ((-128) <= zero_point_pre)) (PreH5 : (zero_point_pre <= 127)) (PreH6 : (input_pre <> 0)) (PreH7 : (out_neon_pre <> 0)) (PreH8 : (out_avx_pre <> 0)) ,
  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "scale")) # Float  |-> scale_pre)
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "zero_point")) # Int  |-> zero_point_pre)
  **  (CharArray.full input_pre (batch_pre + 7 ) X )
  **  (FloatArray.undef_full out_neon_pre batch_pre )
  **  (FloatArray.undef_full out_avx_pre batch_pre )
|--
  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ ((Zlength (X)) = (batch_pre + 7 )) ” 
  &&  “ ((-128) <= zero_point_pre) ” 
  &&  “ (zero_point_pre <= 127) ” 
  &&  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= 2305843009213693951) ” 
  &&  “ ((Zlength (X)) = (batch_pre + 7 )) ” 
  &&  “ ((-128) <= zero_point_pre) ” 
  &&  “ (zero_point_pre <= 127) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_avx_pre <> 0) ”
  &&  (CharArray.full input_pre (batch_pre + 7 ) X )
  **  (FloatArray.undef_full out_neon_pre batch_pre )
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "zero_point")) # Int  |-> zero_point_pre)
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "scale")) # Float  |-> scale_pre)
  **  (FloatArray.undef_full out_avx_pre batch_pre )
.

Definition equivalent_partial_solve_wit_1 := equivalent_partial_solve_wit_1_pure -> equivalent_partial_solve_wit_1_aux.

Definition equivalent_partial_solve_wit_2_pure := 
(
forall (scale_pre: fp32) (zero_point_pre: Z) (out_avx_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (X: (@list Z)) (L: (@list fp32)) (PreH1 : (cvt_neon_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L )) (PreH2 : (0 < batch_pre)) (PreH3 : (batch_pre <= 2305843009213693951)) (PreH4 : ((Zlength (X)) = (batch_pre + 7 ))) (PreH5 : ((-128) <= zero_point_pre)) (PreH6 : (zero_point_pre <= 127)) (PreH7 : (input_pre <> 0)) (PreH8 : (out_neon_pre <> 0)) (PreH9 : (out_avx_pre <> 0)) ,
  (CharArray.full input_pre (batch_pre + 7 ) X )
  **  (FloatArray.full out_neon_pre batch_pre L )
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "zero_point")) # Int  |-> zero_point_pre)
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "scale")) # Float  |-> scale_pre)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx" ) )) # Ptr  |-> out_avx_pre)
  **  ((( &( "zero_point" ) )) # Int  |-> zero_point_pre)
  **  ((( &( "scale" ) )) # Float  |-> scale_pre)
  **  (FloatArray.undef_full out_avx_pre batch_pre )
|--
  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_avx_pre <> 0) ” 
  &&  “ ((Zlength (X)) = (batch_pre + 7 )) ” 
  &&  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ”
) \/
(
forall (scale_pre: fp32) (zero_point_pre: Z) (out_avx_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (X: (@list Z)) (L: (@list fp32)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (zero_point_pre <= INT_MAX)) (PreH4 : (zero_point_pre >= INT_MIN)) (PreH5 : (cvt_neon_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L )) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= 2305843009213693951)) (PreH8 : ((Zlength (X)) = (batch_pre + 7 ))) (PreH9 : ((-128) <= zero_point_pre)) (PreH10 : (zero_point_pre <= 127)) (PreH11 : (input_pre <> 0)) (PreH12 : (out_neon_pre <> 0)) (PreH13 : (out_avx_pre <> 0)) ,
  (CharArray.full input_pre (batch_pre + 7 ) X )
  **  (FloatArray.full out_neon_pre batch_pre L )
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "zero_point")) # Int  |-> zero_point_pre)
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "scale")) # Float  |-> scale_pre)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx" ) )) # Ptr  |-> out_avx_pre)
  **  ((( &( "zero_point" ) )) # Int  |-> zero_point_pre)
  **  ((( &( "scale" ) )) # Float  |-> scale_pre)
  **  (FloatArray.undef_full out_avx_pre batch_pre )
|--
  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ”
).

Definition equivalent_partial_solve_wit_2_pure_split_goal_1 := 
forall (scale_pre: fp32) (zero_point_pre: Z) (out_avx_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (X: (@list Z)) (L: (@list fp32)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (zero_point_pre <= INT_MAX)) (PreH4 : (zero_point_pre >= INT_MIN)) (PreH5 : (cvt_neon_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L )) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= 2305843009213693951)) (PreH8 : ((Zlength (X)) = (batch_pre + 7 ))) (PreH9 : ((-128) <= zero_point_pre)) (PreH10 : (zero_point_pre <= 127)) (PreH11 : (input_pre <> 0)) (PreH12 : (out_neon_pre <> 0)) (PreH13 : (out_avx_pre <> 0)) ,
  (CharArray.full input_pre (batch_pre + 7 ) X )
  **  (FloatArray.full out_neon_pre batch_pre L )
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "zero_point")) # Int  |-> zero_point_pre)
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "scale")) # Float  |-> scale_pre)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx" ) )) # Ptr  |-> out_avx_pre)
  **  ((( &( "zero_point" ) )) # Int  |-> zero_point_pre)
  **  ((( &( "scale" ) )) # Float  |-> scale_pre)
  **  (FloatArray.undef_full out_avx_pre batch_pre )
|--
  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ”
.

Definition equivalent_partial_solve_wit_2_aux := 
forall (scale_pre: fp32) (zero_point_pre: Z) (out_avx_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (X: (@list Z)) (L: (@list fp32)) (PreH1 : (cvt_neon_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L )) (PreH2 : (0 < batch_pre)) (PreH3 : (batch_pre <= 2305843009213693951)) (PreH4 : ((Zlength (X)) = (batch_pre + 7 ))) (PreH5 : ((-128) <= zero_point_pre)) (PreH6 : (zero_point_pre <= 127)) (PreH7 : (input_pre <> 0)) (PreH8 : (out_neon_pre <> 0)) (PreH9 : (out_avx_pre <> 0)) ,
  (CharArray.full input_pre (batch_pre + 7 ) X )
  **  (FloatArray.full out_neon_pre batch_pre L )
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "zero_point")) # Int  |-> zero_point_pre)
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "scale")) # Float  |-> scale_pre)
  **  (FloatArray.undef_full out_avx_pre batch_pre )
|--
  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_avx_pre <> 0) ” 
  &&  “ ((Zlength (X)) = (batch_pre + 7 )) ” 
  &&  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ” 
  &&  “ (cvt_neon_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L ) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= 2305843009213693951) ” 
  &&  “ ((Zlength (X)) = (batch_pre + 7 )) ” 
  &&  “ ((-128) <= zero_point_pre) ” 
  &&  “ (zero_point_pre <= 127) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_avx_pre <> 0) ”
  &&  (CharArray.full input_pre (batch_pre + 7 ) X )
  **  (FloatArray.undef_full out_avx_pre batch_pre )
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "zero_point")) # Int  |-> zero_point_pre)
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "scale")) # Float  |-> scale_pre)
  **  (FloatArray.full out_neon_pre batch_pre L )
.

Definition equivalent_partial_solve_wit_2 := equivalent_partial_solve_wit_2_pure -> equivalent_partial_solve_wit_2_aux.

Definition equivalent_partial_solve_wit_3_pure := 
(
forall (scale_pre: fp32) (zero_point_pre: Z) (out_avx_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (X: (@list Z)) (L: (@list fp32)) (L_2: (@list fp32)) (PreH1 : (cvt_avx_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L_2 )) (PreH2 : (cvt_neon_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L )) (PreH3 : (0 < batch_pre)) (PreH4 : (batch_pre <= 2305843009213693951)) (PreH5 : ((Zlength (X)) = (batch_pre + 7 ))) (PreH6 : ((-128) <= zero_point_pre)) (PreH7 : (zero_point_pre <= 127)) (PreH8 : (input_pre <> 0)) (PreH9 : (out_neon_pre <> 0)) (PreH10 : (out_avx_pre <> 0)) ,
  (CharArray.full input_pre (batch_pre + 7 ) X )
  **  (FloatArray.full out_avx_pre batch_pre L_2 )
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "zero_point")) # Int  |-> zero_point_pre)
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "scale")) # Float  |-> scale_pre)
  **  (FloatArray.full out_neon_pre batch_pre L )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx" ) )) # Ptr  |-> out_avx_pre)
  **  ((( &( "zero_point" ) )) # Int  |-> zero_point_pre)
  **  ((( &( "scale" ) )) # Float  |-> scale_pre)
|--
  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= 4611686018427387903) ” 
  &&  “ (outputs_related L L_2 ) ”
) \/
(
forall (scale_pre: fp32) (zero_point_pre: Z) (out_avx_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (X: (@list Z)) (L: (@list fp32)) (L_2: (@list fp32)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (zero_point_pre <= INT_MAX)) (PreH4 : (zero_point_pre >= INT_MIN)) (PreH5 : (cvt_avx_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L_2 )) (PreH6 : (cvt_neon_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L )) (PreH7 : (0 < batch_pre)) (PreH8 : (batch_pre <= 2305843009213693951)) (PreH9 : ((Zlength (X)) = (batch_pre + 7 ))) (PreH10 : ((-128) <= zero_point_pre)) (PreH11 : (zero_point_pre <= 127)) (PreH12 : (input_pre <> 0)) (PreH13 : (out_neon_pre <> 0)) (PreH14 : (out_avx_pre <> 0)) ,
  (CharArray.full input_pre (batch_pre + 7 ) X )
  **  (FloatArray.full out_avx_pre batch_pre L_2 )
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "zero_point")) # Int  |-> zero_point_pre)
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "scale")) # Float  |-> scale_pre)
  **  (FloatArray.full out_neon_pre batch_pre L )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx" ) )) # Ptr  |-> out_avx_pre)
  **  ((( &( "zero_point" ) )) # Int  |-> zero_point_pre)
  **  ((( &( "scale" ) )) # Float  |-> scale_pre)
|--
  “ (outputs_related L L_2 ) ”
).

Definition equivalent_partial_solve_wit_3_pure_split_goal_1 := 
forall (scale_pre: fp32) (zero_point_pre: Z) (out_avx_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (X: (@list Z)) (L: (@list fp32)) (L_2: (@list fp32)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (zero_point_pre <= INT_MAX)) (PreH4 : (zero_point_pre >= INT_MIN)) (PreH5 : (cvt_avx_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L_2 )) (PreH6 : (cvt_neon_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L )) (PreH7 : (0 < batch_pre)) (PreH8 : (batch_pre <= 2305843009213693951)) (PreH9 : ((Zlength (X)) = (batch_pre + 7 ))) (PreH10 : ((-128) <= zero_point_pre)) (PreH11 : (zero_point_pre <= 127)) (PreH12 : (input_pre <> 0)) (PreH13 : (out_neon_pre <> 0)) (PreH14 : (out_avx_pre <> 0)) ,
  (CharArray.full input_pre (batch_pre + 7 ) X )
  **  (FloatArray.full out_avx_pre batch_pre L_2 )
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "zero_point")) # Int  |-> zero_point_pre)
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "scale")) # Float  |-> scale_pre)
  **  (FloatArray.full out_neon_pre batch_pre L )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx" ) )) # Ptr  |-> out_avx_pre)
  **  ((( &( "zero_point" ) )) # Int  |-> zero_point_pre)
  **  ((( &( "scale" ) )) # Float  |-> scale_pre)
|--
  “ (outputs_related L L_2 ) ”
.

Definition equivalent_partial_solve_wit_3_aux := 
forall (scale_pre: fp32) (zero_point_pre: Z) (out_avx_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (X: (@list Z)) (L: (@list fp32)) (L_2: (@list fp32)) (PreH1 : (cvt_avx_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L_2 )) (PreH2 : (cvt_neon_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L )) (PreH3 : (0 < batch_pre)) (PreH4 : (batch_pre <= 2305843009213693951)) (PreH5 : ((Zlength (X)) = (batch_pre + 7 ))) (PreH6 : ((-128) <= zero_point_pre)) (PreH7 : (zero_point_pre <= 127)) (PreH8 : (input_pre <> 0)) (PreH9 : (out_neon_pre <> 0)) (PreH10 : (out_avx_pre <> 0)) ,
  (CharArray.full input_pre (batch_pre + 7 ) X )
  **  (FloatArray.full out_avx_pre batch_pre L_2 )
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "zero_point")) # Int  |-> zero_point_pre)
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "scale")) # Float  |-> scale_pre)
  **  (FloatArray.full out_neon_pre batch_pre L )
|--
  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= 4611686018427387903) ” 
  &&  “ (outputs_related L L_2 ) ” 
  &&  “ (cvt_avx_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L_2 ) ” 
  &&  “ (cvt_neon_rel zero_point_pre scale_pre (sublist (0) (batch_pre) (X)) L ) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= 2305843009213693951) ” 
  &&  “ ((Zlength (X)) = (batch_pre + 7 )) ” 
  &&  “ ((-128) <= zero_point_pre) ” 
  &&  “ (zero_point_pre <= 127) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_avx_pre <> 0) ”
  &&  (FloatArray.full out_neon_pre batch_pre L )
  **  (FloatArray.full out_avx_pre batch_pre L_2 )
  **  (CharArray.full input_pre (batch_pre + 7 ) X )
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "zero_point")) # Int  |-> zero_point_pre)
  **  ((&(( &( "params" ) )->ₛ "scalar" .ₛ "scale")) # Float  |-> scale_pre)
.

Definition equivalent_partial_solve_wit_3 := equivalent_partial_solve_wit_3_pure -> equivalent_partial_solve_wit_3_aux.

Module Type VC_Correct.


Axiom proof_of_equivalent_return_wit_1 : equivalent_return_wit_1.
Axiom proof_of_equivalent_partial_solve_wit_1_pure : equivalent_partial_solve_wit_1_pure.
Axiom proof_of_equivalent_partial_solve_wit_1 : equivalent_partial_solve_wit_1.
Axiom proof_of_equivalent_partial_solve_wit_2_pure : equivalent_partial_solve_wit_2_pure.
Axiom proof_of_equivalent_partial_solve_wit_2 : equivalent_partial_solve_wit_2.
Axiom proof_of_equivalent_partial_solve_wit_3_pure : equivalent_partial_solve_wit_3_pure.
Axiom proof_of_equivalent_partial_solve_wit_3 : equivalent_partial_solve_wit_3.

End VC_Correct.
