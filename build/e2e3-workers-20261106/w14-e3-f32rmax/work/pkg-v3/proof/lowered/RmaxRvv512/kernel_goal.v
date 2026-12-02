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
Require Import RvvLib.RvvLanes.
Require Import RmaxRvv512.Model.
Require Import RmaxRvv.Lanes.
Local Open Scope sac.
From RmaxRvv Require Import rmax_array_strategy_goal.
From RmaxRvv Require Import rmax_array_strategy_proof.

(*----- Function xnn_f32_rmax_ukernel__rvv_u8v -----*)

Definition xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_1 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : (0 < batch_pre)) (PreH2 : ((batch_pre % ( 4 ) ) = 0)) (PreH3 : (input_pre <> 0)) (PreH4 : (output_pre <> 0)) (PreH5 : (vsl_ok 128 vf )) (PreH6 : (no_nan Init )) (PreH7 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH8 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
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

Definition xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_2 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : (batch_pre = 0)) (PreH2 : (0 < batch_pre)) (PreH3 : ((batch_pre % ( 4 ) ) = 0)) (PreH4 : (input_pre <> 0)) (PreH5 : (output_pre <> 0)) (PreH6 : (vsl_ok 128 vf )) (PreH7 : (no_nan Init )) (PreH8 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH9 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ False ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_3 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : (0 <= (Z.shiftr batch_pre 2))) (PreH2 : (batch_pre <> 0)) (PreH3 : (0 < batch_pre)) (PreH4 : ((batch_pre % ( 4 ) ) = 0)) (PreH5 : (input_pre <> 0)) (PreH6 : (output_pre <> 0)) (PreH7 : (vsl_ok 128 vf )) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (sizeof(FLOAT) <> 0) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_4 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : (0 <= (Z.shiftr batch_pre 2))) (PreH2 : (batch_pre <> 0)) (PreH3 : (0 < batch_pre)) (PreH4 : ((batch_pre % ( 4 ) ) = 0)) (PreH5 : (input_pre <> 0)) (PreH6 : (output_pre <> 0)) (PreH7 : (vsl_ok 128 vf )) (PreH8 : (no_nan Init )) (PreH9 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH10 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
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

Definition xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_5 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : ((batch_pre % ( sizeof(FLOAT) ) ) <> 0)) (PreH2 : (0 <= (Z.shiftr batch_pre 2))) (PreH3 : (batch_pre <> 0)) (PreH4 : (0 < batch_pre)) (PreH5 : ((batch_pre % ( 4 ) ) = 0)) (PreH6 : (input_pre <> 0)) (PreH7 : (output_pre <> 0)) (PreH8 : (vsl_ok 128 vf )) (PreH9 : (no_nan Init )) (PreH10 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH11 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ False ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_6 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH2 : (0 <= (Z.shiftr batch_pre 2))) (PreH3 : (batch_pre <> 0)) (PreH4 : (0 < batch_pre)) (PreH5 : ((batch_pre % ( 4 ) ) = 0)) (PreH6 : (input_pre <> 0)) (PreH7 : (output_pre <> 0)) (PreH8 : (vsl_ok 128 vf )) (PreH9 : (no_nan Init )) (PreH10 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH11 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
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

Definition xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_7 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : (input_pre = 0)) (PreH2 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH3 : (0 <= (Z.shiftr batch_pre 2))) (PreH4 : (batch_pre <> 0)) (PreH5 : (0 < batch_pre)) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_pre <> 0)) (PreH8 : (output_pre <> 0)) (PreH9 : (vsl_ok 128 vf )) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ False ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_8 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : (input_pre <> 0)) (PreH2 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH3 : (0 <= (Z.shiftr batch_pre 2))) (PreH4 : (batch_pre <> 0)) (PreH5 : (0 < batch_pre)) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_pre <> 0)) (PreH8 : (output_pre <> 0)) (PreH9 : (vsl_ok 128 vf )) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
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

Definition xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_9 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre = 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (vsl_ok 128 vf )) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ False ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_10 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (vsl_ok 128 vf )) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "N" ) )) # UInt64  |->_)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (2 <= 63) ” 
  &&  “ (0 <= 2) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_11 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (vsl_ok 128 vf )) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "N" ) )) # UInt64  |->_)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_12 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (PreH1 : (0 < N)) (PreH2 : (N = (Z.shiftr batch_pre 2))) (PreH3 : ((Zlength (V)) = 128)) (PreH4 : ((Zlength (X)) = N)) (PreH5 : (0 <= avl)) (PreH6 : (avl < N)) (PreH7 : (1 <= vl)) (PreH8 : (vl <= 128)) (PreH9 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH10 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH11 : (vsl_ok 128 vf )) (PreH12 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH13 : (no_nan Init )) (PreH14 : (no_nan_list X N )) (PreH15 : ((Zlength (T)) = (128 - retval ))) (PreH16 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH17 : (vsl_ok 128 vf )) (PreH18 : (1 <= retval)) (PreH19 : (retval <= (Z.shiftr batch_pre 2))) (PreH20 : (retval <= 128)) (PreH21 : (output_pre <> 0)) (PreH22 : (input_pre <> 0)) (PreH23 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH24 : (0 <= (Z.shiftr batch_pre 2))) (PreH25 : (batch_pre <> 0)) (PreH26 : (0 < batch_pre)) (PreH27 : ((batch_pre % ( 4 ) ) = 0)) (PreH28 : (input_pre <> 0)) (PreH29 : (output_pre <> 0)) (PreH30 : (vsl_ok 128 vf )) (PreH31 : (no_nan Init )) (PreH32 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH33 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "N" ) )) # UInt64  |-> N)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "avl" ) )) # UInt64  |-> avl)
  **  ((( &( "vl" ) )) # UInt64  |-> vl)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  (FloatArray.full input avl (sublist ((N - avl )) (N) (X)) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_13 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (PreH1 : (avl = 0)) (PreH2 : (0 < N)) (PreH3 : (N = (Z.shiftr batch_pre 2))) (PreH4 : ((Zlength (V)) = 128)) (PreH5 : ((Zlength (X)) = N)) (PreH6 : (0 <= avl)) (PreH7 : (avl < N)) (PreH8 : (1 <= vl)) (PreH9 : (vl <= 128)) (PreH10 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH11 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH12 : (vsl_ok 128 vf )) (PreH13 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH14 : (no_nan Init )) (PreH15 : (no_nan_list X N )) (PreH16 : ((Zlength (T)) = (128 - retval ))) (PreH17 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH18 : (vsl_ok 128 vf )) (PreH19 : (1 <= retval)) (PreH20 : (retval <= (Z.shiftr batch_pre 2))) (PreH21 : (retval <= 128)) (PreH22 : (output_pre <> 0)) (PreH23 : (input_pre <> 0)) (PreH24 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH25 : (0 <= (Z.shiftr batch_pre 2))) (PreH26 : (batch_pre <> 0)) (PreH27 : (0 < batch_pre)) (PreH28 : ((batch_pre % ( 4 ) ) = 0)) (PreH29 : (input_pre <> 0)) (PreH30 : (output_pre <> 0)) (PreH31 : (vsl_ok 128 vf )) (PreH32 : (no_nan Init )) (PreH33 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH34 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPredvfloat32m1_t ( &( "fmax" ) ) )
  **  ((( &( "N" ) )) # UInt64  |-> N)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "avl" ) )) # UInt64  |-> avl)
  **  ((( &( "vl" ) )) # UInt64  |-> vl)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  (FloatArray.full input avl (sublist ((N - avl )) (N) (X)) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_14 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (PreH1 : (avl = 0)) (PreH2 : (0 < N)) (PreH3 : (N = (Z.shiftr batch_pre 2))) (PreH4 : ((Zlength (V)) = 128)) (PreH5 : ((Zlength (X)) = N)) (PreH6 : (0 <= avl)) (PreH7 : (avl < N)) (PreH8 : (1 <= vl)) (PreH9 : (vl <= 128)) (PreH10 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH11 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH12 : (vsl_ok 128 vf )) (PreH13 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH14 : (no_nan Init )) (PreH15 : (no_nan_list X N )) (PreH16 : ((Zlength (T)) = (128 - retval ))) (PreH17 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH18 : (vsl_ok 128 vf )) (PreH19 : (1 <= retval)) (PreH20 : (retval <= (Z.shiftr batch_pre 2))) (PreH21 : (retval <= 128)) (PreH22 : (output_pre <> 0)) (PreH23 : (input_pre <> 0)) (PreH24 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH25 : (0 <= (Z.shiftr batch_pre 2))) (PreH26 : (batch_pre <> 0)) (PreH27 : (0 < batch_pre)) (PreH28 : ((batch_pre % ( 4 ) ) = 0)) (PreH29 : (input_pre <> 0)) (PreH30 : (output_pre <> 0)) (PreH31 : (vsl_ok 128 vf )) (PreH32 : (no_nan Init )) (PreH33 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH34 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPredvfloat32m1_t ( &( "fmax" ) ) )
  **  ((( &( "N" ) )) # UInt64  |-> N)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "avl" ) )) # UInt64  |-> avl)
  **  ((( &( "vl" ) )) # UInt64  |-> vl)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  (FloatArray.full input avl (sublist ((N - avl )) (N) (X)) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_15 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (T_2: (@list Z)) (T_3: (@list Z)) (PreH1 : ((Zlength (T_3)) = (16 - 1 ))) (PreH2 : ((Zlength (T_2)) = (16 - 1 ))) (PreH3 : (0 <= (N - avl ))) (PreH4 : (avl = 0)) (PreH5 : (0 < N)) (PreH6 : (N = (Z.shiftr batch_pre 2))) (PreH7 : ((Zlength (V)) = 128)) (PreH8 : ((Zlength (X)) = N)) (PreH9 : (0 <= avl)) (PreH10 : (avl < N)) (PreH11 : (1 <= vl)) (PreH12 : (vl <= 128)) (PreH13 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH14 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH15 : (vsl_ok 128 vf )) (PreH16 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH17 : (no_nan Init )) (PreH18 : (no_nan_list X N )) (PreH19 : ((Zlength (T)) = (128 - retval ))) (PreH20 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH21 : (vsl_ok 128 vf )) (PreH22 : (1 <= retval)) (PreH23 : (retval <= (Z.shiftr batch_pre 2))) (PreH24 : (retval <= 128)) (PreH25 : (output_pre <> 0)) (PreH26 : (input_pre <> 0)) (PreH27 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH28 : (0 <= (Z.shiftr batch_pre 2))) (PreH29 : (batch_pre <> 0)) (PreH30 : (0 < batch_pre)) (PreH31 : ((batch_pre % ( 4 ) ) = 0)) (PreH32 : (input_pre <> 0)) (PreH33 : (output_pre <> 0)) (PreH34 : (vsl_ok 128 vf )) (PreH35 : (no_nan Init )) (PreH36 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH37 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
  **  (UIntArray.full &(( &( "fmax" ) )->ₛ "s") 16 (cons ((bits32 (Init))) (T_2)) )
  **  (UIntArray.full &(( &( "qcpv_t2" ) )->ₛ "s") 16 (cons ((vredmax_val ((vsl_app (vf) (N))) (V) ((Znth (0) ((cons ((bits32 (Init))) (T_2))) (0))))) (T_3)) )
  **  (((output_pre + (0 * sizeof(FLOAT)))) # Float  |-> Init)
  **  ((( &( "N" ) )) # UInt64  |-> N)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "avl" ) )) # UInt64  |-> avl)
  **  ((( &( "vl" ) )) # UInt64  |-> vl)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_entail_wit_1 := 
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (128 - retval ))) (PreH2 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH3 : (vsl_ok 128 vf )) (PreH4 : (1 <= retval)) (PreH5 : (retval <= (Z.shiftr batch_pre 2))) (PreH6 : (retval <= 128)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH10 : (0 <= (Z.shiftr batch_pre 2))) (PreH11 : (batch_pre <> 0)) (PreH12 : (0 < batch_pre)) (PreH13 : ((batch_pre % ( 4 ) ) = 0)) (PreH14 : (input_pre <> 0)) (PreH15 : (output_pre <> 0)) (PreH16 : (vsl_ok 128 vf )) (PreH17 : (no_nan Init )) (PreH18 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH19 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 (app ((vle32_list (retval) (X))) (T)) )
  **  ((output_pre) # Float  |-> Init)
|--
  EX (V: (@list Z)) ,
  “ (0 < (Z.shiftr batch_pre 2)) ” 
  &&  “ ((Z.shiftr batch_pre 2) = (Z.shiftr batch_pre 2)) ” 
  &&  “ ((Zlength (V)) = 128) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ” 
  &&  “ (0 <= ((Z.shiftr batch_pre 2) - retval )) ” 
  &&  “ (((Z.shiftr batch_pre 2) - retval ) < (Z.shiftr batch_pre 2)) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= 128) ” 
  &&  “ ((input_pre + (retval * sizeof(FLOAT))) = (input_pre + (((Z.shiftr batch_pre 2) - ((Z.shiftr batch_pre 2) - retval ) ) * sizeof(FLOAT)))) ” 
  &&  “ (vl_room 128 ((Z.shiftr batch_pre 2) - retval ) (vsl_app (vf) ((Z.shiftr batch_pre 2))) ) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (mx_inv (sublist (0) (((Z.shiftr batch_pre 2) - ((Z.shiftr batch_pre 2) - retval ) )) ((bitsl (X)))) (vsl_app (vf) ((Z.shiftr batch_pre 2))) V ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (T)) = (128 - retval )) ” 
  &&  “ (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2)))) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (retval <= 128) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre ((Z.shiftr batch_pre 2) - ((Z.shiftr batch_pre 2) - retval ) ) (sublist (0) (((Z.shiftr batch_pre 2) - ((Z.shiftr batch_pre 2) - retval ) )) (X)) )
  **  (FloatArray.full (input_pre + (retval * sizeof(FLOAT))) ((Z.shiftr batch_pre 2) - retval ) (sublist (((Z.shiftr batch_pre 2) - ((Z.shiftr batch_pre 2) - retval ) )) ((Z.shiftr batch_pre 2)) (X)) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
) \/
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (128 - retval ))) (PreH2 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH3 : (vsl_ok 128 vf )) (PreH4 : (1 <= retval)) (PreH5 : (retval <= (Z.shiftr batch_pre 2))) (PreH6 : (retval <= 128)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH10 : (0 <= (Z.shiftr batch_pre 2))) (PreH11 : (batch_pre <> 0)) (PreH12 : (0 < batch_pre)) (PreH13 : ((batch_pre % ( 4 ) ) = 0)) (PreH14 : (input_pre <> 0)) (PreH15 : (output_pre <> 0)) (PreH16 : (vsl_ok 128 vf )) (PreH17 : (no_nan Init )) (PreH18 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH19 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  TT && emp 
|--
  “ (mx_inv (sublist (0) (((Z.shiftr batch_pre 2) - ((Z.shiftr batch_pre 2) - retval ) )) ((bitsl (X)))) retval (app ((vle32_list (retval) (X))) (T)) ) ” 
  &&  “ (vl_room 128 ((Z.shiftr batch_pre 2) - retval ) retval ) ” 
  &&  “ ((Zlength ((app ((vle32_list (retval) (X))) (T)))) = 128) ”
  &&  emp
).

Definition xnn_f32_rmax_ukernel__rvv_u8v_entail_wit_1_split_goal_1 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (128 - retval ))) (PreH2 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH3 : (vsl_ok 128 vf )) (PreH4 : (1 <= retval)) (PreH5 : (retval <= (Z.shiftr batch_pre 2))) (PreH6 : (retval <= 128)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH10 : (0 <= (Z.shiftr batch_pre 2))) (PreH11 : (batch_pre <> 0)) (PreH12 : (0 < batch_pre)) (PreH13 : ((batch_pre % ( 4 ) ) = 0)) (PreH14 : (input_pre <> 0)) (PreH15 : (output_pre <> 0)) (PreH16 : (vsl_ok 128 vf )) (PreH17 : (no_nan Init )) (PreH18 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH19 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (mx_inv (sublist (0) (((Z.shiftr batch_pre 2) - ((Z.shiftr batch_pre 2) - retval ) )) ((bitsl (X)))) retval (app ((vle32_list (retval) (X))) (T)) )
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_entail_wit_1_split_goal_2 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (128 - retval ))) (PreH2 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH3 : (vsl_ok 128 vf )) (PreH4 : (1 <= retval)) (PreH5 : (retval <= (Z.shiftr batch_pre 2))) (PreH6 : (retval <= 128)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH10 : (0 <= (Z.shiftr batch_pre 2))) (PreH11 : (batch_pre <> 0)) (PreH12 : (0 < batch_pre)) (PreH13 : ((batch_pre % ( 4 ) ) = 0)) (PreH14 : (input_pre <> 0)) (PreH15 : (output_pre <> 0)) (PreH16 : (vsl_ok 128 vf )) (PreH17 : (no_nan Init )) (PreH18 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH19 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (vl_room 128 ((Z.shiftr batch_pre 2) - retval ) retval )
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_entail_wit_1_split_goal_3 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (128 - retval ))) (PreH2 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH3 : (vsl_ok 128 vf )) (PreH4 : (1 <= retval)) (PreH5 : (retval <= (Z.shiftr batch_pre 2))) (PreH6 : (retval <= 128)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH10 : (0 <= (Z.shiftr batch_pre 2))) (PreH11 : (batch_pre <> 0)) (PreH12 : (0 < batch_pre)) (PreH13 : ((batch_pre % ( 4 ) ) = 0)) (PreH14 : (input_pre <> 0)) (PreH15 : (output_pre <> 0)) (PreH16 : (vsl_ok 128 vf )) (PreH17 : (no_nan Init )) (PreH18 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH19 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((Zlength ((app ((vle32_list (retval) (X))) (T)))) = 128)
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_entail_wit_2 := 
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V_2: (@list Z)) (N: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH2 : (retval_2 = (vsl_app (vf) (avl)))) (PreH3 : (vsl_ok 128 vf )) (PreH4 : (1 <= retval_2)) (PreH5 : (retval_2 <= avl)) (PreH6 : (retval_2 <= 128)) (PreH7 : (0 <= (N - avl ))) (PreH8 : (avl <> 0)) (PreH9 : (0 < N)) (PreH10 : (N = (Z.shiftr batch_pre 2))) (PreH11 : ((Zlength (V_2)) = 128)) (PreH12 : ((Zlength (X)) = N)) (PreH13 : (0 <= avl)) (PreH14 : (avl < N)) (PreH15 : (1 <= vl)) (PreH16 : (vl <= 128)) (PreH17 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH18 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH19 : (vsl_ok 128 vf )) (PreH20 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V_2 )) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X N )) (PreH23 : ((Zlength (T)) = (128 - retval ))) (PreH24 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH25 : (vsl_ok 128 vf )) (PreH26 : (1 <= retval)) (PreH27 : (retval <= (Z.shiftr batch_pre 2))) (PreH28 : (retval <= 128)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH32 : (0 <= (Z.shiftr batch_pre 2))) (PreH33 : (batch_pre <> 0)) (PreH34 : (0 < batch_pre)) (PreH35 : ((batch_pre % ( 4 ) ) = 0)) (PreH36 : (input_pre <> 0)) (PreH37 : (output_pre <> 0)) (PreH38 : (vsl_ok 128 vf )) (PreH39 : (no_nan Init )) (PreH40 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH41 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 (vfmax_tu_list (retval_2) (V_2) ((app ((vle32_list (retval_2) ((sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X))))) (T_2)))) )
  **  (FloatArray.full input avl (sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X)) )
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  ((output_pre) # Float  |-> Init)
|--
  EX (V: (@list Z)) ,
  “ (0 < N) ” 
  &&  “ (N = (Z.shiftr batch_pre 2)) ” 
  &&  “ ((Zlength (V)) = 128) ” 
  &&  “ ((Zlength (X)) = N) ” 
  &&  “ (0 <= (avl - retval_2 )) ” 
  &&  “ ((avl - retval_2 ) < N) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 <= 128) ” 
  &&  “ ((input + (retval_2 * sizeof(FLOAT))) = (input_pre + ((N - (avl - retval_2 ) ) * sizeof(FLOAT)))) ” 
  &&  “ (vl_room 128 (avl - retval_2 ) (vsl_app (vf) (N)) ) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (mx_inv (sublist (0) ((N - (avl - retval_2 ) )) ((bitsl (X)))) (vsl_app (vf) (N)) V ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X N ) ” 
  &&  “ ((Zlength (T)) = (128 - retval )) ” 
  &&  “ (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2)))) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (retval <= 128) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (N - (avl - retval_2 ) ) (sublist (0) ((N - (avl - retval_2 ) )) (X)) )
  **  (FloatArray.full (input + (retval_2 * sizeof(FLOAT))) (avl - retval_2 ) (sublist ((N - (avl - retval_2 ) )) (N) (X)) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
) \/
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V_2: (@list Z)) (N: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH2 : (retval_2 = (vsl_app (vf) (avl)))) (PreH3 : (vsl_ok 128 vf )) (PreH4 : (1 <= retval_2)) (PreH5 : (retval_2 <= avl)) (PreH6 : (retval_2 <= 128)) (PreH7 : (0 <= (N - avl ))) (PreH8 : (avl <> 0)) (PreH9 : (0 < N)) (PreH10 : (N = (Z.shiftr batch_pre 2))) (PreH11 : ((Zlength (V_2)) = 128)) (PreH12 : ((Zlength (X)) = N)) (PreH13 : (0 <= avl)) (PreH14 : (avl < N)) (PreH15 : (1 <= vl)) (PreH16 : (vl <= 128)) (PreH17 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH18 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH19 : (vsl_ok 128 vf )) (PreH20 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V_2 )) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X N )) (PreH23 : ((Zlength (T)) = (128 - retval ))) (PreH24 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH25 : (vsl_ok 128 vf )) (PreH26 : (1 <= retval)) (PreH27 : (retval <= (Z.shiftr batch_pre 2))) (PreH28 : (retval <= 128)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH32 : (0 <= (Z.shiftr batch_pre 2))) (PreH33 : (batch_pre <> 0)) (PreH34 : (0 < batch_pre)) (PreH35 : ((batch_pre % ( 4 ) ) = 0)) (PreH36 : (input_pre <> 0)) (PreH37 : (output_pre <> 0)) (PreH38 : (vsl_ok 128 vf )) (PreH39 : (no_nan Init )) (PreH40 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH41 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input avl (sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X)) )
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
|--
  “ (mx_inv (sublist (0) (((Z.shiftr batch_pre 2) - (avl - retval_2 ) )) ((bitsl (X)))) retval (vfmax_tu_list (retval_2) (V_2) ((app ((vle32_list (retval_2) ((sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X))))) (T_2)))) ) ” 
  &&  “ (vl_room 128 (avl - retval_2 ) retval ) ” 
  &&  “ ((Zlength ((vfmax_tu_list (retval_2) (V_2) ((app ((vle32_list (retval_2) ((sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X))))) (T_2)))))) = 128) ”
  &&  (FloatArray.full input_pre (N - (avl - retval_2 ) ) (sublist (0) ((N - (avl - retval_2 ) )) (X)) )
  **  (FloatArray.full (input + (retval_2 * sizeof(FLOAT))) (avl - retval_2 ) (sublist ((N - (avl - retval_2 ) )) (N) (X)) )
).

Definition xnn_f32_rmax_ukernel__rvv_u8v_entail_wit_2_split_goal_1 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V_2: (@list Z)) (N: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH2 : (retval_2 = (vsl_app (vf) (avl)))) (PreH3 : (vsl_ok 128 vf )) (PreH4 : (1 <= retval_2)) (PreH5 : (retval_2 <= avl)) (PreH6 : (retval_2 <= 128)) (PreH7 : (0 <= (N - avl ))) (PreH8 : (avl <> 0)) (PreH9 : (0 < N)) (PreH10 : (N = (Z.shiftr batch_pre 2))) (PreH11 : ((Zlength (V_2)) = 128)) (PreH12 : ((Zlength (X)) = N)) (PreH13 : (0 <= avl)) (PreH14 : (avl < N)) (PreH15 : (1 <= vl)) (PreH16 : (vl <= 128)) (PreH17 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH18 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH19 : (vsl_ok 128 vf )) (PreH20 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V_2 )) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X N )) (PreH23 : ((Zlength (T)) = (128 - retval ))) (PreH24 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH25 : (vsl_ok 128 vf )) (PreH26 : (1 <= retval)) (PreH27 : (retval <= (Z.shiftr batch_pre 2))) (PreH28 : (retval <= 128)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH32 : (0 <= (Z.shiftr batch_pre 2))) (PreH33 : (batch_pre <> 0)) (PreH34 : (0 < batch_pre)) (PreH35 : ((batch_pre % ( 4 ) ) = 0)) (PreH36 : (input_pre <> 0)) (PreH37 : (output_pre <> 0)) (PreH38 : (vsl_ok 128 vf )) (PreH39 : (no_nan Init )) (PreH40 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH41 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input avl (sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X)) )
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
|--
  “ (mx_inv (sublist (0) (((Z.shiftr batch_pre 2) - (avl - retval_2 ) )) ((bitsl (X)))) retval (vfmax_tu_list (retval_2) (V_2) ((app ((vle32_list (retval_2) ((sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X))))) (T_2)))) ) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_entail_wit_2_split_goal_2 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V_2: (@list Z)) (N: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH2 : (retval_2 = (vsl_app (vf) (avl)))) (PreH3 : (vsl_ok 128 vf )) (PreH4 : (1 <= retval_2)) (PreH5 : (retval_2 <= avl)) (PreH6 : (retval_2 <= 128)) (PreH7 : (0 <= (N - avl ))) (PreH8 : (avl <> 0)) (PreH9 : (0 < N)) (PreH10 : (N = (Z.shiftr batch_pre 2))) (PreH11 : ((Zlength (V_2)) = 128)) (PreH12 : ((Zlength (X)) = N)) (PreH13 : (0 <= avl)) (PreH14 : (avl < N)) (PreH15 : (1 <= vl)) (PreH16 : (vl <= 128)) (PreH17 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH18 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH19 : (vsl_ok 128 vf )) (PreH20 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V_2 )) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X N )) (PreH23 : ((Zlength (T)) = (128 - retval ))) (PreH24 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH25 : (vsl_ok 128 vf )) (PreH26 : (1 <= retval)) (PreH27 : (retval <= (Z.shiftr batch_pre 2))) (PreH28 : (retval <= 128)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH32 : (0 <= (Z.shiftr batch_pre 2))) (PreH33 : (batch_pre <> 0)) (PreH34 : (0 < batch_pre)) (PreH35 : ((batch_pre % ( 4 ) ) = 0)) (PreH36 : (input_pre <> 0)) (PreH37 : (output_pre <> 0)) (PreH38 : (vsl_ok 128 vf )) (PreH39 : (no_nan Init )) (PreH40 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH41 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input avl (sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X)) )
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
|--
  “ (vl_room 128 (avl - retval_2 ) retval ) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_entail_wit_2_split_goal_3 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V_2: (@list Z)) (N: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH2 : (retval_2 = (vsl_app (vf) (avl)))) (PreH3 : (vsl_ok 128 vf )) (PreH4 : (1 <= retval_2)) (PreH5 : (retval_2 <= avl)) (PreH6 : (retval_2 <= 128)) (PreH7 : (0 <= (N - avl ))) (PreH8 : (avl <> 0)) (PreH9 : (0 < N)) (PreH10 : (N = (Z.shiftr batch_pre 2))) (PreH11 : ((Zlength (V_2)) = 128)) (PreH12 : ((Zlength (X)) = N)) (PreH13 : (0 <= avl)) (PreH14 : (avl < N)) (PreH15 : (1 <= vl)) (PreH16 : (vl <= 128)) (PreH17 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH18 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH19 : (vsl_ok 128 vf )) (PreH20 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V_2 )) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X N )) (PreH23 : ((Zlength (T)) = (128 - retval ))) (PreH24 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH25 : (vsl_ok 128 vf )) (PreH26 : (1 <= retval)) (PreH27 : (retval <= (Z.shiftr batch_pre 2))) (PreH28 : (retval <= 128)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH32 : (0 <= (Z.shiftr batch_pre 2))) (PreH33 : (batch_pre <> 0)) (PreH34 : (0 < batch_pre)) (PreH35 : ((batch_pre % ( 4 ) ) = 0)) (PreH36 : (input_pre <> 0)) (PreH37 : (output_pre <> 0)) (PreH38 : (vsl_ok 128 vf )) (PreH39 : (no_nan Init )) (PreH40 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH41 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input avl (sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X)) )
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
|--
  “ ((Zlength ((vfmax_tu_list (retval_2) (V_2) ((app ((vle32_list (retval_2) ((sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X))))) (T_2)))))) = 128) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_entail_wit_2_split_goal_spatial := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V_2: (@list Z)) (N: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH2 : (retval_2 = (vsl_app (vf) (avl)))) (PreH3 : (vsl_ok 128 vf )) (PreH4 : (1 <= retval_2)) (PreH5 : (retval_2 <= avl)) (PreH6 : (retval_2 <= 128)) (PreH7 : (0 <= (N - avl ))) (PreH8 : (avl <> 0)) (PreH9 : (0 < N)) (PreH10 : (N = (Z.shiftr batch_pre 2))) (PreH11 : ((Zlength (V_2)) = 128)) (PreH12 : ((Zlength (X)) = N)) (PreH13 : (0 <= avl)) (PreH14 : (avl < N)) (PreH15 : (1 <= vl)) (PreH16 : (vl <= 128)) (PreH17 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH18 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH19 : (vsl_ok 128 vf )) (PreH20 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V_2 )) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X N )) (PreH23 : ((Zlength (T)) = (128 - retval ))) (PreH24 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH25 : (vsl_ok 128 vf )) (PreH26 : (1 <= retval)) (PreH27 : (retval <= (Z.shiftr batch_pre 2))) (PreH28 : (retval <= 128)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH32 : (0 <= (Z.shiftr batch_pre 2))) (PreH33 : (batch_pre <> 0)) (PreH34 : (0 < batch_pre)) (PreH35 : ((batch_pre % ( 4 ) ) = 0)) (PreH36 : (input_pre <> 0)) (PreH37 : (output_pre <> 0)) (PreH38 : (vsl_ok 128 vf )) (PreH39 : (no_nan Init )) (PreH40 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH41 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input avl (sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X)) )
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
|--
  (FloatArray.full input_pre (N - (avl - retval_2 ) ) (sublist (0) ((N - (avl - retval_2 ) )) (X)) )
  **  (FloatArray.full (input + (retval_2 * sizeof(FLOAT))) (avl - retval_2 ) (sublist ((N - (avl - retval_2 ) )) (N) (X)) )
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_return_wit_1 := 
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (T_2: (@list Z)) (T_3: (@list Z)) (retval_2: fp32) (PreH1 : ((bits32 (retval_2)) = (Znth (0) ((cons ((vredmax_val ((vsl_app (vf) (N))) (V) ((Znth (0) ((cons ((bits32 (Init))) (T_2))) (0))))) (T_3))) (0)))) (PreH2 : ((Zlength (T_3)) = (16 - 1 ))) (PreH3 : ((Zlength (T_2)) = (16 - 1 ))) (PreH4 : (0 <= (N - avl ))) (PreH5 : (avl = 0)) (PreH6 : (0 < N)) (PreH7 : (N = (Z.shiftr batch_pre 2))) (PreH8 : ((Zlength (V)) = 128)) (PreH9 : ((Zlength (X)) = N)) (PreH10 : (0 <= avl)) (PreH11 : (avl < N)) (PreH12 : (1 <= vl)) (PreH13 : (vl <= 128)) (PreH14 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH15 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH16 : (vsl_ok 128 vf )) (PreH17 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH18 : (no_nan Init )) (PreH19 : (no_nan_list X N )) (PreH20 : ((Zlength (T)) = (128 - retval ))) (PreH21 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH22 : (vsl_ok 128 vf )) (PreH23 : (1 <= retval)) (PreH24 : (retval <= (Z.shiftr batch_pre 2))) (PreH25 : (retval <= 128)) (PreH26 : (output_pre <> 0)) (PreH27 : (input_pre <> 0)) (PreH28 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH29 : (0 <= (Z.shiftr batch_pre 2))) (PreH30 : (batch_pre <> 0)) (PreH31 : (0 < batch_pre)) (PreH32 : ((batch_pre % ( 4 ) ) = 0)) (PreH33 : (input_pre <> 0)) (PreH34 : (output_pre <> 0)) (PreH35 : (vsl_ok 128 vf )) (PreH36 : (no_nan Init )) (PreH37 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH38 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (((output_pre + (0 * sizeof(FLOAT)))) # Float  |-> retval_2)
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
|--
  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X)))
) \/
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (T_2: (@list Z)) (T_3: (@list Z)) (retval_2: fp32) (PreH1 : (0 <= ((N - avl ) - (Z.shiftr batch_pre 2) ))) (PreH2 : ((bits32 (retval_2)) = (Znth (0) ((cons ((vredmax_val ((vsl_app (vf) (N))) (V) ((Znth (0) ((cons ((bits32 (Init))) (T_2))) (0))))) (T_3))) (0)))) (PreH3 : ((Zlength (T_3)) = (16 - 1 ))) (PreH4 : ((Zlength (T_2)) = (16 - 1 ))) (PreH5 : (0 <= (N - avl ))) (PreH6 : (avl = 0)) (PreH7 : (0 < N)) (PreH8 : (N = (Z.shiftr batch_pre 2))) (PreH9 : ((Zlength (V)) = 128)) (PreH10 : ((Zlength (X)) = N)) (PreH11 : (0 <= avl)) (PreH12 : (avl < N)) (PreH13 : (1 <= vl)) (PreH14 : (vl <= 128)) (PreH15 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH16 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH17 : (vsl_ok 128 vf )) (PreH18 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH19 : (no_nan Init )) (PreH20 : (no_nan_list X N )) (PreH21 : ((Zlength (T)) = (128 - retval ))) (PreH22 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH23 : (vsl_ok 128 vf )) (PreH24 : (1 <= retval)) (PreH25 : (retval <= (Z.shiftr batch_pre 2))) (PreH26 : (retval <= 128)) (PreH27 : (output_pre <> 0)) (PreH28 : (input_pre <> 0)) (PreH29 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH30 : (0 <= (Z.shiftr batch_pre 2))) (PreH31 : (batch_pre <> 0)) (PreH32 : (0 < batch_pre)) (PreH33 : ((batch_pre % ( 4 ) ) = 0)) (PreH34 : (input_pre <> 0)) (PreH35 : (output_pre <> 0)) (PreH36 : (vsl_ok 128 vf )) (PreH37 : (no_nan Init )) (PreH38 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH39 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full (input_pre + ((Z.shiftr batch_pre 2) * sizeof(FLOAT))) ((N - avl ) - (Z.shiftr batch_pre 2) ) (sublist ((Z.shiftr batch_pre 2)) ((N - avl )) ((sublist (0) ((N - avl )) (X)))) )
|--
  “ (fp32_eq retval_2 (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X))) ” 
  &&  “ ((sublist (0) ((Z.shiftr batch_pre 2)) ((sublist (0) (((Z.shiftr batch_pre 2) - 0 )) (X)))) = X) ”
  &&  emp
).

Definition xnn_f32_rmax_ukernel__rvv_u8v_return_wit_1_split_goal_1 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (T_2: (@list Z)) (T_3: (@list Z)) (retval_2: fp32) (PreH1 : (0 <= ((N - avl ) - (Z.shiftr batch_pre 2) ))) (PreH2 : ((bits32 (retval_2)) = (Znth (0) ((cons ((vredmax_val ((vsl_app (vf) (N))) (V) ((Znth (0) ((cons ((bits32 (Init))) (T_2))) (0))))) (T_3))) (0)))) (PreH3 : ((Zlength (T_3)) = (16 - 1 ))) (PreH4 : ((Zlength (T_2)) = (16 - 1 ))) (PreH5 : (0 <= (N - avl ))) (PreH6 : (avl = 0)) (PreH7 : (0 < N)) (PreH8 : (N = (Z.shiftr batch_pre 2))) (PreH9 : ((Zlength (V)) = 128)) (PreH10 : ((Zlength (X)) = N)) (PreH11 : (0 <= avl)) (PreH12 : (avl < N)) (PreH13 : (1 <= vl)) (PreH14 : (vl <= 128)) (PreH15 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH16 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH17 : (vsl_ok 128 vf )) (PreH18 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH19 : (no_nan Init )) (PreH20 : (no_nan_list X N )) (PreH21 : ((Zlength (T)) = (128 - retval ))) (PreH22 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH23 : (vsl_ok 128 vf )) (PreH24 : (1 <= retval)) (PreH25 : (retval <= (Z.shiftr batch_pre 2))) (PreH26 : (retval <= 128)) (PreH27 : (output_pre <> 0)) (PreH28 : (input_pre <> 0)) (PreH29 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH30 : (0 <= (Z.shiftr batch_pre 2))) (PreH31 : (batch_pre <> 0)) (PreH32 : (0 < batch_pre)) (PreH33 : ((batch_pre % ( 4 ) ) = 0)) (PreH34 : (input_pre <> 0)) (PreH35 : (output_pre <> 0)) (PreH36 : (vsl_ok 128 vf )) (PreH37 : (no_nan Init )) (PreH38 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH39 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full (input_pre + ((Z.shiftr batch_pre 2) * sizeof(FLOAT))) ((N - avl ) - (Z.shiftr batch_pre 2) ) (sublist ((Z.shiftr batch_pre 2)) ((N - avl )) ((sublist (0) ((N - avl )) (X)))) )
|--
  “ (fp32_eq retval_2 (rmax_values (Init) ((Z.shiftr batch_pre 2)) (X))) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_return_wit_1_split_goal_2 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (T_2: (@list Z)) (T_3: (@list Z)) (retval_2: fp32) (PreH1 : (0 <= ((N - avl ) - (Z.shiftr batch_pre 2) ))) (PreH2 : ((bits32 (retval_2)) = (Znth (0) ((cons ((vredmax_val ((vsl_app (vf) (N))) (V) ((Znth (0) ((cons ((bits32 (Init))) (T_2))) (0))))) (T_3))) (0)))) (PreH3 : ((Zlength (T_3)) = (16 - 1 ))) (PreH4 : ((Zlength (T_2)) = (16 - 1 ))) (PreH5 : (0 <= (N - avl ))) (PreH6 : (avl = 0)) (PreH7 : (0 < N)) (PreH8 : (N = (Z.shiftr batch_pre 2))) (PreH9 : ((Zlength (V)) = 128)) (PreH10 : ((Zlength (X)) = N)) (PreH11 : (0 <= avl)) (PreH12 : (avl < N)) (PreH13 : (1 <= vl)) (PreH14 : (vl <= 128)) (PreH15 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH16 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH17 : (vsl_ok 128 vf )) (PreH18 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH19 : (no_nan Init )) (PreH20 : (no_nan_list X N )) (PreH21 : ((Zlength (T)) = (128 - retval ))) (PreH22 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH23 : (vsl_ok 128 vf )) (PreH24 : (1 <= retval)) (PreH25 : (retval <= (Z.shiftr batch_pre 2))) (PreH26 : (retval <= 128)) (PreH27 : (output_pre <> 0)) (PreH28 : (input_pre <> 0)) (PreH29 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH30 : (0 <= (Z.shiftr batch_pre 2))) (PreH31 : (batch_pre <> 0)) (PreH32 : (0 < batch_pre)) (PreH33 : ((batch_pre % ( 4 ) ) = 0)) (PreH34 : (input_pre <> 0)) (PreH35 : (output_pre <> 0)) (PreH36 : (vsl_ok 128 vf )) (PreH37 : (no_nan Init )) (PreH38 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH39 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full (input_pre + ((Z.shiftr batch_pre 2) * sizeof(FLOAT))) ((N - avl ) - (Z.shiftr batch_pre 2) ) (sublist ((Z.shiftr batch_pre 2)) ((N - avl )) ((sublist (0) ((N - avl )) (X)))) )
|--
  “ ((sublist (0) ((Z.shiftr batch_pre 2)) ((sublist (0) (((Z.shiftr batch_pre 2) - 0 )) (X)))) = X) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_return_wit_1_split_goal_spatial := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (T_2: (@list Z)) (T_3: (@list Z)) (retval_2: fp32) (PreH1 : (0 <= ((N - avl ) - (Z.shiftr batch_pre 2) ))) (PreH2 : ((bits32 (retval_2)) = (Znth (0) ((cons ((vredmax_val ((vsl_app (vf) (N))) (V) ((Znth (0) ((cons ((bits32 (Init))) (T_2))) (0))))) (T_3))) (0)))) (PreH3 : ((Zlength (T_3)) = (16 - 1 ))) (PreH4 : ((Zlength (T_2)) = (16 - 1 ))) (PreH5 : (0 <= (N - avl ))) (PreH6 : (avl = 0)) (PreH7 : (0 < N)) (PreH8 : (N = (Z.shiftr batch_pre 2))) (PreH9 : ((Zlength (V)) = 128)) (PreH10 : ((Zlength (X)) = N)) (PreH11 : (0 <= avl)) (PreH12 : (avl < N)) (PreH13 : (1 <= vl)) (PreH14 : (vl <= 128)) (PreH15 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH16 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH17 : (vsl_ok 128 vf )) (PreH18 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH19 : (no_nan Init )) (PreH20 : (no_nan_list X N )) (PreH21 : ((Zlength (T)) = (128 - retval ))) (PreH22 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH23 : (vsl_ok 128 vf )) (PreH24 : (1 <= retval)) (PreH25 : (retval <= (Z.shiftr batch_pre 2))) (PreH26 : (retval <= 128)) (PreH27 : (output_pre <> 0)) (PreH28 : (input_pre <> 0)) (PreH29 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH30 : (0 <= (Z.shiftr batch_pre 2))) (PreH31 : (batch_pre <> 0)) (PreH32 : (0 < batch_pre)) (PreH33 : ((batch_pre % ( 4 ) ) = 0)) (PreH34 : (input_pre <> 0)) (PreH35 : (output_pre <> 0)) (PreH36 : (vsl_ok 128 vf )) (PreH37 : (no_nan Init )) (PreH38 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH39 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full (input_pre + ((Z.shiftr batch_pre 2) * sizeof(FLOAT))) ((N - avl ) - (Z.shiftr batch_pre 2) ) (sublist ((Z.shiftr batch_pre 2)) ((N - avl )) ((sublist (0) ((N - avl )) (X)))) )
|--
  TT && emp 
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_1_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : (batch_pre <> 0)) (PreH2 : (0 < batch_pre)) (PreH3 : ((batch_pre % ( 4 ) ) = 0)) (PreH4 : (input_pre <> 0)) (PreH5 : (output_pre <> 0)) (PreH6 : (vsl_ok 128 vf )) (PreH7 : (no_nan Init )) (PreH8 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH9 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (1 <> 0) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_1_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : (batch_pre <> 0)) (PreH2 : (0 < batch_pre)) (PreH3 : ((batch_pre % ( 4 ) ) = 0)) (PreH4 : (input_pre <> 0)) (PreH5 : (output_pre <> 0)) (PreH6 : (vsl_ok 128 vf )) (PreH7 : (no_nan Init )) (PreH8 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH9 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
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
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_1 := xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_1_pure -> xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_1_aux.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_2_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH2 : (0 <= (Z.shiftr batch_pre 2))) (PreH3 : (batch_pre <> 0)) (PreH4 : (0 < batch_pre)) (PreH5 : ((batch_pre % ( 4 ) ) = 0)) (PreH6 : (input_pre <> 0)) (PreH7 : (output_pre <> 0)) (PreH8 : (vsl_ok 128 vf )) (PreH9 : (no_nan Init )) (PreH10 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH11 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (1 <> 0) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_2_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH2 : (0 <= (Z.shiftr batch_pre 2))) (PreH3 : (batch_pre <> 0)) (PreH4 : (0 < batch_pre)) (PreH5 : ((batch_pre % ( 4 ) ) = 0)) (PreH6 : (input_pre <> 0)) (PreH7 : (output_pre <> 0)) (PreH8 : (vsl_ok 128 vf )) (PreH9 : (no_nan Init )) (PreH10 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH11 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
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
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_2 := xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_2_pure -> xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_2_aux.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_3_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : (input_pre <> 0)) (PreH2 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH3 : (0 <= (Z.shiftr batch_pre 2))) (PreH4 : (batch_pre <> 0)) (PreH5 : (0 < batch_pre)) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_pre <> 0)) (PreH8 : (output_pre <> 0)) (PreH9 : (vsl_ok 128 vf )) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (1 <> 0) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_3_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : (input_pre <> 0)) (PreH2 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH3 : (0 <= (Z.shiftr batch_pre 2))) (PreH4 : (batch_pre <> 0)) (PreH5 : (0 < batch_pre)) (PreH6 : ((batch_pre % ( 4 ) ) = 0)) (PreH7 : (input_pre <> 0)) (PreH8 : (output_pre <> 0)) (PreH9 : (vsl_ok 128 vf )) (PreH10 : (no_nan Init )) (PreH11 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH12 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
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
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_3 := xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_3_pure -> xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_3_aux.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_4_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (vsl_ok 128 vf )) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (1 <> 0) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_4_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (vsl_ok 128 vf )) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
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
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_4 := xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_4_pure -> xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_4_aux.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_5_pure := 
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (vsl_ok 128 vf )) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "vl" ) )) # UInt64  |->_)
  **  ((( &( "avl" ) )) # UInt64  |->_)
  **  ((( &( "N" ) )) # UInt64  |-> (Z.shiftr batch_pre 2))
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (vsl_ok 128 vf ) ” 
  &&  “ (0 < (Z.shiftr batch_pre 2)) ”
) \/
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : ((Z.shiftr batch_pre 2) <= UINT64_MAX)) (PreH3 : (batch_pre >= 0)) (PreH4 : ((Z.shiftr batch_pre 2) >= 0)) (PreH5 : (output_pre <> 0)) (PreH6 : (input_pre <> 0)) (PreH7 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH8 : (0 <= (Z.shiftr batch_pre 2))) (PreH9 : (batch_pre <> 0)) (PreH10 : (0 < batch_pre)) (PreH11 : ((batch_pre % ( 4 ) ) = 0)) (PreH12 : (input_pre <> 0)) (PreH13 : (output_pre <> 0)) (PreH14 : (vsl_ok 128 vf )) (PreH15 : (no_nan Init )) (PreH16 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH17 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "vl" ) )) # UInt64  |->_)
  **  ((( &( "avl" ) )) # UInt64  |->_)
  **  ((( &( "N" ) )) # UInt64  |-> (Z.shiftr batch_pre 2))
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (0 < (Z.shiftr batch_pre 2)) ”
).

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_5_pure_split_goal_1 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : ((Z.shiftr batch_pre 2) <= UINT64_MAX)) (PreH3 : (batch_pre >= 0)) (PreH4 : ((Z.shiftr batch_pre 2) >= 0)) (PreH5 : (output_pre <> 0)) (PreH6 : (input_pre <> 0)) (PreH7 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH8 : (0 <= (Z.shiftr batch_pre 2))) (PreH9 : (batch_pre <> 0)) (PreH10 : (0 < batch_pre)) (PreH11 : ((batch_pre % ( 4 ) ) = 0)) (PreH12 : (input_pre <> 0)) (PreH13 : (output_pre <> 0)) (PreH14 : (vsl_ok 128 vf )) (PreH15 : (no_nan Init )) (PreH16 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH17 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "vl" ) )) # UInt64  |->_)
  **  ((( &( "avl" ) )) # UInt64  |->_)
  **  ((( &( "N" ) )) # UInt64  |-> (Z.shiftr batch_pre 2))
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (0 < (Z.shiftr batch_pre 2)) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_5_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH4 : (0 <= (Z.shiftr batch_pre 2))) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : ((batch_pre % ( 4 ) ) = 0)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : (vsl_ok 128 vf )) (PreH11 : (no_nan Init )) (PreH12 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH13 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (vsl_ok 128 vf ) ” 
  &&  “ (0 < (Z.shiftr batch_pre 2)) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_5 := xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_5_pure -> xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_5_aux.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_6_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (PreH1 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH2 : (vsl_ok 128 vf )) (PreH3 : (1 <= retval)) (PreH4 : (retval <= (Z.shiftr batch_pre 2))) (PreH5 : (retval <= 128)) (PreH6 : (output_pre <> 0)) (PreH7 : (input_pre <> 0)) (PreH8 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH9 : (0 <= (Z.shiftr batch_pre 2))) (PreH10 : (batch_pre <> 0)) (PreH11 : (0 < batch_pre)) (PreH12 : ((batch_pre % ( 4 ) ) = 0)) (PreH13 : (input_pre <> 0)) (PreH14 : (output_pre <> 0)) (PreH15 : (vsl_ok 128 vf )) (PreH16 : (no_nan Init )) (PreH17 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH18 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPredvfloat32m8_t ( &( "t0" ) ) )
  **  ((( &( "vl" ) )) # UInt64  |-> retval)
  **  ((( &( "avl" ) )) # UInt64  |->_)
  **  ((( &( "N" ) )) # UInt64  |-> (Z.shiftr batch_pre 2))
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (retval <= 128) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_6_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (PreH1 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH2 : (vsl_ok 128 vf )) (PreH3 : (1 <= retval)) (PreH4 : (retval <= (Z.shiftr batch_pre 2))) (PreH5 : (retval <= 128)) (PreH6 : (output_pre <> 0)) (PreH7 : (input_pre <> 0)) (PreH8 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH9 : (0 <= (Z.shiftr batch_pre 2))) (PreH10 : (batch_pre <> 0)) (PreH11 : (0 < batch_pre)) (PreH12 : ((batch_pre % ( 4 ) ) = 0)) (PreH13 : (input_pre <> 0)) (PreH14 : (output_pre <> 0)) (PreH15 : (vsl_ok 128 vf )) (PreH16 : (no_nan Init )) (PreH17 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH18 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPredvfloat32m8_t ( &( "t0" ) ) )
  **  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  ((output_pre) # Float  |-> Init)
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (retval <= 128) ” 
  &&  “ (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2)))) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (retval <= 128) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (Z.shiftr batch_pre 2) X )
  **  (UIntArray.undef_full &(( &( "t0" ) )->ₛ "s") 128 )
  **  ((output_pre) # Float  |-> Init)
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_6 := xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_6_pure -> xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_6_aux.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_7_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (PreH1 : (avl <> 0)) (PreH2 : (0 < N)) (PreH3 : (N = (Z.shiftr batch_pre 2))) (PreH4 : ((Zlength (V)) = 128)) (PreH5 : ((Zlength (X)) = N)) (PreH6 : (0 <= avl)) (PreH7 : (avl < N)) (PreH8 : (1 <= vl)) (PreH9 : (vl <= 128)) (PreH10 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH11 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH12 : (vsl_ok 128 vf )) (PreH13 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH14 : (no_nan Init )) (PreH15 : (no_nan_list X N )) (PreH16 : ((Zlength (T)) = (128 - retval ))) (PreH17 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH18 : (vsl_ok 128 vf )) (PreH19 : (1 <= retval)) (PreH20 : (retval <= (Z.shiftr batch_pre 2))) (PreH21 : (retval <= 128)) (PreH22 : (output_pre <> 0)) (PreH23 : (input_pre <> 0)) (PreH24 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH25 : (0 <= (Z.shiftr batch_pre 2))) (PreH26 : (batch_pre <> 0)) (PreH27 : (0 < batch_pre)) (PreH28 : ((batch_pre % ( 4 ) ) = 0)) (PreH29 : (input_pre <> 0)) (PreH30 : (output_pre <> 0)) (PreH31 : (vsl_ok 128 vf )) (PreH32 : (no_nan Init )) (PreH33 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH34 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  ((( &( "N" ) )) # UInt64  |-> N)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "avl" ) )) # UInt64  |-> avl)
  **  ((( &( "vl" ) )) # UInt64  |-> vl)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  (FloatArray.full input avl (sublist ((N - avl )) (N) (X)) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 < avl) ” 
  &&  “ (vsl_ok 128 vf ) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_7_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (PreH1 : (avl <> 0)) (PreH2 : (0 < N)) (PreH3 : (N = (Z.shiftr batch_pre 2))) (PreH4 : ((Zlength (V)) = 128)) (PreH5 : ((Zlength (X)) = N)) (PreH6 : (0 <= avl)) (PreH7 : (avl < N)) (PreH8 : (1 <= vl)) (PreH9 : (vl <= 128)) (PreH10 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH11 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH12 : (vsl_ok 128 vf )) (PreH13 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH14 : (no_nan Init )) (PreH15 : (no_nan_list X N )) (PreH16 : ((Zlength (T)) = (128 - retval ))) (PreH17 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH18 : (vsl_ok 128 vf )) (PreH19 : (1 <= retval)) (PreH20 : (retval <= (Z.shiftr batch_pre 2))) (PreH21 : (retval <= 128)) (PreH22 : (output_pre <> 0)) (PreH23 : (input_pre <> 0)) (PreH24 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH25 : (0 <= (Z.shiftr batch_pre 2))) (PreH26 : (batch_pre <> 0)) (PreH27 : (0 < batch_pre)) (PreH28 : ((batch_pre % ( 4 ) ) = 0)) (PreH29 : (input_pre <> 0)) (PreH30 : (output_pre <> 0)) (PreH31 : (vsl_ok 128 vf )) (PreH32 : (no_nan Init )) (PreH33 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH34 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  (FloatArray.full input avl (sublist ((N - avl )) (N) (X)) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
|--
  “ (0 < avl) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (0 <= (N - avl )) ” 
  &&  “ (avl <> 0) ” 
  &&  “ (0 < N) ” 
  &&  “ (N = (Z.shiftr batch_pre 2)) ” 
  &&  “ ((Zlength (V)) = 128) ” 
  &&  “ ((Zlength (X)) = N) ” 
  &&  “ (0 <= avl) ” 
  &&  “ (avl < N) ” 
  &&  “ (1 <= vl) ” 
  &&  “ (vl <= 128) ” 
  &&  “ (input = (input_pre + ((N - avl ) * sizeof(FLOAT)))) ” 
  &&  “ (vl_room 128 avl (vsl_app (vf) (N)) ) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X N ) ” 
  &&  “ ((Zlength (T)) = (128 - retval )) ” 
  &&  “ (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2)))) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (retval <= 128) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  (FloatArray.full input avl (sublist ((N - avl )) (N) (X)) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_7 := xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_7_pure -> xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_7_aux.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_8_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval_2: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (retval: Z) (PreH1 : (retval = (vsl_app (vf) (avl)))) (PreH2 : (vsl_ok 128 vf )) (PreH3 : (1 <= retval)) (PreH4 : (retval <= avl)) (PreH5 : (retval <= 128)) (PreH6 : (0 <= (N - avl ))) (PreH7 : (avl <> 0)) (PreH8 : (0 < N)) (PreH9 : (N = (Z.shiftr batch_pre 2))) (PreH10 : ((Zlength (V)) = 128)) (PreH11 : ((Zlength (X)) = N)) (PreH12 : (0 <= avl)) (PreH13 : (avl < N)) (PreH14 : (1 <= vl)) (PreH15 : (vl <= 128)) (PreH16 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH17 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH18 : (vsl_ok 128 vf )) (PreH19 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH20 : (no_nan Init )) (PreH21 : (no_nan_list X N )) (PreH22 : ((Zlength (T)) = (128 - retval_2 ))) (PreH23 : (retval_2 = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH24 : (vsl_ok 128 vf )) (PreH25 : (1 <= retval_2)) (PreH26 : (retval_2 <= (Z.shiftr batch_pre 2))) (PreH27 : (retval_2 <= 128)) (PreH28 : (output_pre <> 0)) (PreH29 : (input_pre <> 0)) (PreH30 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH31 : (0 <= (Z.shiftr batch_pre 2))) (PreH32 : (batch_pre <> 0)) (PreH33 : (0 < batch_pre)) (PreH34 : ((batch_pre % ( 4 ) ) = 0)) (PreH35 : (input_pre <> 0)) (PreH36 : (output_pre <> 0)) (PreH37 : (vsl_ok 128 vf )) (PreH38 : (no_nan Init )) (PreH39 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH40 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPredvfloat32m8_t ( &( "vec" ) ) )
  **  ((( &( "N" ) )) # UInt64  |-> N)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "avl" ) )) # UInt64  |-> avl)
  **  ((( &( "vl" ) )) # UInt64  |-> retval)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  (FloatArray.full input avl (sublist ((N - avl )) (N) (X)) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= avl) ” 
  &&  “ (retval <= 128) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_8_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval_2: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (retval: Z) (PreH1 : (retval = (vsl_app (vf) (avl)))) (PreH2 : (vsl_ok 128 vf )) (PreH3 : (1 <= retval)) (PreH4 : (retval <= avl)) (PreH5 : (retval <= 128)) (PreH6 : (0 <= (N - avl ))) (PreH7 : (avl <> 0)) (PreH8 : (0 < N)) (PreH9 : (N = (Z.shiftr batch_pre 2))) (PreH10 : ((Zlength (V)) = 128)) (PreH11 : ((Zlength (X)) = N)) (PreH12 : (0 <= avl)) (PreH13 : (avl < N)) (PreH14 : (1 <= vl)) (PreH15 : (vl <= 128)) (PreH16 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH17 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH18 : (vsl_ok 128 vf )) (PreH19 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH20 : (no_nan Init )) (PreH21 : (no_nan_list X N )) (PreH22 : ((Zlength (T)) = (128 - retval_2 ))) (PreH23 : (retval_2 = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH24 : (vsl_ok 128 vf )) (PreH25 : (1 <= retval_2)) (PreH26 : (retval_2 <= (Z.shiftr batch_pre 2))) (PreH27 : (retval_2 <= 128)) (PreH28 : (output_pre <> 0)) (PreH29 : (input_pre <> 0)) (PreH30 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH31 : (0 <= (Z.shiftr batch_pre 2))) (PreH32 : (batch_pre <> 0)) (PreH33 : (0 < batch_pre)) (PreH34 : ((batch_pre % ( 4 ) ) = 0)) (PreH35 : (input_pre <> 0)) (PreH36 : (output_pre <> 0)) (PreH37 : (vsl_ok 128 vf )) (PreH38 : (no_nan Init )) (PreH39 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH40 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPredvfloat32m8_t ( &( "vec" ) ) )
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  (FloatArray.full input avl (sublist ((N - avl )) (N) (X)) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= avl) ” 
  &&  “ (retval <= 128) ” 
  &&  “ (retval = (vsl_app (vf) (avl))) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= avl) ” 
  &&  “ (retval <= 128) ” 
  &&  “ (0 <= (N - avl )) ” 
  &&  “ (avl <> 0) ” 
  &&  “ (0 < N) ” 
  &&  “ (N = (Z.shiftr batch_pre 2)) ” 
  &&  “ ((Zlength (V)) = 128) ” 
  &&  “ ((Zlength (X)) = N) ” 
  &&  “ (0 <= avl) ” 
  &&  “ (avl < N) ” 
  &&  “ (1 <= vl) ” 
  &&  “ (vl <= 128) ” 
  &&  “ (input = (input_pre + ((N - avl ) * sizeof(FLOAT)))) ” 
  &&  “ (vl_room 128 avl (vsl_app (vf) (N)) ) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X N ) ” 
  &&  “ ((Zlength (T)) = (128 - retval_2 )) ” 
  &&  “ (retval_2 = (vsl_app (vf) ((Z.shiftr batch_pre 2)))) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (retval_2 <= 128) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (FloatArray.full input avl (sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X)) )
  **  (UIntArray.undef_full &(( &( "vec" ) )->ₛ "s") 128 )
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_8 := xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_8_pure -> xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_8_aux.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_9_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval_2: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (retval: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (128 - retval ))) (PreH2 : (retval = (vsl_app (vf) (avl)))) (PreH3 : (vsl_ok 128 vf )) (PreH4 : (1 <= retval)) (PreH5 : (retval <= avl)) (PreH6 : (retval <= 128)) (PreH7 : (0 <= (N - avl ))) (PreH8 : (avl <> 0)) (PreH9 : (0 < N)) (PreH10 : (N = (Z.shiftr batch_pre 2))) (PreH11 : ((Zlength (V)) = 128)) (PreH12 : ((Zlength (X)) = N)) (PreH13 : (0 <= avl)) (PreH14 : (avl < N)) (PreH15 : (1 <= vl)) (PreH16 : (vl <= 128)) (PreH17 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH18 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH19 : (vsl_ok 128 vf )) (PreH20 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X N )) (PreH23 : ((Zlength (T)) = (128 - retval_2 ))) (PreH24 : (retval_2 = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH25 : (vsl_ok 128 vf )) (PreH26 : (1 <= retval_2)) (PreH27 : (retval_2 <= (Z.shiftr batch_pre 2))) (PreH28 : (retval_2 <= 128)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH32 : (0 <= (Z.shiftr batch_pre 2))) (PreH33 : (batch_pre <> 0)) (PreH34 : (0 < batch_pre)) (PreH35 : ((batch_pre % ( 4 ) ) = 0)) (PreH36 : (input_pre <> 0)) (PreH37 : (output_pre <> 0)) (PreH38 : (vsl_ok 128 vf )) (PreH39 : (no_nan Init )) (PreH40 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH41 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPredvfloat32m8_t ( &( "qcpv_t1" ) ) )
  **  (FloatArray.full input avl (sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X)) )
  **  (UIntArray.full &(( &( "vec" ) )->ₛ "s") 128 (app ((vle32_list (retval) ((sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X))))) (T_2)) )
  **  ((( &( "N" ) )) # UInt64  |-> N)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "avl" ) )) # UInt64  |-> avl)
  **  ((( &( "vl" ) )) # UInt64  |-> retval)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (( &( "t0" ) ) = ( &( "t0" ) )) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= 128) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_9_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval_2: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (retval: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (128 - retval ))) (PreH2 : (retval = (vsl_app (vf) (avl)))) (PreH3 : (vsl_ok 128 vf )) (PreH4 : (1 <= retval)) (PreH5 : (retval <= avl)) (PreH6 : (retval <= 128)) (PreH7 : (0 <= (N - avl ))) (PreH8 : (avl <> 0)) (PreH9 : (0 < N)) (PreH10 : (N = (Z.shiftr batch_pre 2))) (PreH11 : ((Zlength (V)) = 128)) (PreH12 : ((Zlength (X)) = N)) (PreH13 : (0 <= avl)) (PreH14 : (avl < N)) (PreH15 : (1 <= vl)) (PreH16 : (vl <= 128)) (PreH17 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH18 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH19 : (vsl_ok 128 vf )) (PreH20 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X N )) (PreH23 : ((Zlength (T)) = (128 - retval_2 ))) (PreH24 : (retval_2 = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH25 : (vsl_ok 128 vf )) (PreH26 : (1 <= retval_2)) (PreH27 : (retval_2 <= (Z.shiftr batch_pre 2))) (PreH28 : (retval_2 <= 128)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH32 : (0 <= (Z.shiftr batch_pre 2))) (PreH33 : (batch_pre <> 0)) (PreH34 : (0 < batch_pre)) (PreH35 : ((batch_pre % ( 4 ) ) = 0)) (PreH36 : (input_pre <> 0)) (PreH37 : (output_pre <> 0)) (PreH38 : (vsl_ok 128 vf )) (PreH39 : (no_nan Init )) (PreH40 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH41 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPredvfloat32m8_t ( &( "qcpv_t1" ) ) )
  **  (FloatArray.full input avl (sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X)) )
  **  (UIntArray.full &(( &( "vec" ) )->ₛ "s") 128 (app ((vle32_list (retval) ((sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X))))) (T_2)) )
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
|--
  “ (( &( "t0" ) ) = ( &( "t0" ) )) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= 128) ” 
  &&  “ ((Zlength (T_2)) = (128 - retval )) ” 
  &&  “ (retval = (vsl_app (vf) (avl))) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= avl) ” 
  &&  “ (retval <= 128) ” 
  &&  “ (0 <= (N - avl )) ” 
  &&  “ (avl <> 0) ” 
  &&  “ (0 < N) ” 
  &&  “ (N = (Z.shiftr batch_pre 2)) ” 
  &&  “ ((Zlength (V)) = 128) ” 
  &&  “ ((Zlength (X)) = N) ” 
  &&  “ (0 <= avl) ” 
  &&  “ (avl < N) ” 
  &&  “ (1 <= vl) ” 
  &&  “ (vl <= 128) ” 
  &&  “ (input = (input_pre + ((N - avl ) * sizeof(FLOAT)))) ” 
  &&  “ (vl_room 128 avl (vsl_app (vf) (N)) ) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X N ) ” 
  &&  “ ((Zlength (T)) = (128 - retval_2 )) ” 
  &&  “ (retval_2 = (vsl_app (vf) ((Z.shiftr batch_pre 2)))) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (retval_2 <= 128) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.undef_full &(( &( "qcpv_t1" ) )->ₛ "s") 128 )
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
  **  (UIntArray.full &(( &( "vec" ) )->ₛ "s") 128 (app ((vle32_list (retval) ((sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X))))) (T_2)) )
  **  (FloatArray.full input avl (sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X)) )
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  ((output_pre) # Float  |-> Init)
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_9 := xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_9_pure -> xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_9_aux.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_10 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH2 : (retval_2 = (vsl_app (vf) (avl)))) (PreH3 : (vsl_ok 128 vf )) (PreH4 : (1 <= retval_2)) (PreH5 : (retval_2 <= avl)) (PreH6 : (retval_2 <= 128)) (PreH7 : (0 <= (N - avl ))) (PreH8 : (avl <> 0)) (PreH9 : (0 < N)) (PreH10 : (N = (Z.shiftr batch_pre 2))) (PreH11 : ((Zlength (V)) = 128)) (PreH12 : ((Zlength (X)) = N)) (PreH13 : (0 <= avl)) (PreH14 : (avl < N)) (PreH15 : (1 <= vl)) (PreH16 : (vl <= 128)) (PreH17 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH18 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH19 : (vsl_ok 128 vf )) (PreH20 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH21 : (no_nan Init )) (PreH22 : (no_nan_list X N )) (PreH23 : ((Zlength (T)) = (128 - retval ))) (PreH24 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH25 : (vsl_ok 128 vf )) (PreH26 : (1 <= retval)) (PreH27 : (retval <= (Z.shiftr batch_pre 2))) (PreH28 : (retval <= 128)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH32 : (0 <= (Z.shiftr batch_pre 2))) (PreH33 : (batch_pre <> 0)) (PreH34 : (0 < batch_pre)) (PreH35 : ((batch_pre % ( 4 ) ) = 0)) (PreH36 : (input_pre <> 0)) (PreH37 : (output_pre <> 0)) (PreH38 : (vsl_ok 128 vf )) (PreH39 : (no_nan Init )) (PreH40 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH41 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
  **  (UIntArray.full &(( &( "vec" ) )->ₛ "s") 128 (app ((vle32_list (retval_2) ((sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X))))) (T_2)) )
  **  (UIntArray.full &(( &( "qcpv_t1" ) )->ₛ "s") 128 (vfmax_tu_list (retval_2) (V) ((app ((vle32_list (retval_2) ((sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X))))) (T_2)))) )
  **  (FloatArray.full input avl (sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X)) )
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  ((output_pre) # Float  |-> Init)
|--
  “ ((Zlength (T_2)) = (128 - retval_2 )) ” 
  &&  “ (retval_2 = (vsl_app (vf) (avl))) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 <= avl) ” 
  &&  “ (retval_2 <= 128) ” 
  &&  “ (0 <= (N - avl )) ” 
  &&  “ (avl <> 0) ” 
  &&  “ (0 < N) ” 
  &&  “ (N = (Z.shiftr batch_pre 2)) ” 
  &&  “ ((Zlength (V)) = 128) ” 
  &&  “ ((Zlength (X)) = N) ” 
  &&  “ (0 <= avl) ” 
  &&  “ (avl < N) ” 
  &&  “ (1 <= vl) ” 
  &&  “ (vl <= 128) ” 
  &&  “ (input = (input_pre + ((N - avl ) * sizeof(FLOAT)))) ” 
  &&  “ (vl_room 128 avl (vsl_app (vf) (N)) ) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X N ) ” 
  &&  “ ((Zlength (T)) = (128 - retval )) ” 
  &&  “ (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2)))) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (retval <= 128) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.undef_full &(( &( "t0" ) )->ₛ "s") 128 )
  **  (UIntArray.full &(( &( "qcpv_t1" ) )->ₛ "s") 128 (vfmax_tu_list (retval_2) (V) ((app ((vle32_list (retval_2) ((sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X))))) (T_2)))) )
  **  (UIntArray.full &(( &( "vec" ) )->ₛ "s") 128 (app ((vle32_list (retval_2) ((sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X))))) (T_2)) )
  **  (FloatArray.full input avl (sublist (((Z.shiftr batch_pre 2) - avl )) ((Z.shiftr batch_pre 2)) (X)) )
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  ((output_pre) # Float  |-> Init)
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_11_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (PreH1 : (avl = 0)) (PreH2 : (0 < N)) (PreH3 : (N = (Z.shiftr batch_pre 2))) (PreH4 : ((Zlength (V)) = 128)) (PreH5 : ((Zlength (X)) = N)) (PreH6 : (0 <= avl)) (PreH7 : (avl < N)) (PreH8 : (1 <= vl)) (PreH9 : (vl <= 128)) (PreH10 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH11 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH12 : (vsl_ok 128 vf )) (PreH13 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH14 : (no_nan Init )) (PreH15 : (no_nan_list X N )) (PreH16 : ((Zlength (T)) = (128 - retval ))) (PreH17 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH18 : (vsl_ok 128 vf )) (PreH19 : (1 <= retval)) (PreH20 : (retval <= (Z.shiftr batch_pre 2))) (PreH21 : (retval <= 128)) (PreH22 : (output_pre <> 0)) (PreH23 : (input_pre <> 0)) (PreH24 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH25 : (0 <= (Z.shiftr batch_pre 2))) (PreH26 : (batch_pre <> 0)) (PreH27 : (0 < batch_pre)) (PreH28 : ((batch_pre % ( 4 ) ) = 0)) (PreH29 : (input_pre <> 0)) (PreH30 : (output_pre <> 0)) (PreH31 : (vsl_ok 128 vf )) (PreH32 : (no_nan Init )) (PreH33 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH34 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPredvfloat32m1_t ( &( "fmax" ) ) )
  **  ((( &( "N" ) )) # UInt64  |-> N)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "avl" ) )) # UInt64  |-> avl)
  **  ((( &( "vl" ) )) # UInt64  |-> vl)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  (FloatArray.full input avl (sublist ((N - avl )) (N) (X)) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (1 = 1) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_11_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (PreH1 : (avl = 0)) (PreH2 : (0 < N)) (PreH3 : (N = (Z.shiftr batch_pre 2))) (PreH4 : ((Zlength (V)) = 128)) (PreH5 : ((Zlength (X)) = N)) (PreH6 : (0 <= avl)) (PreH7 : (avl < N)) (PreH8 : (1 <= vl)) (PreH9 : (vl <= 128)) (PreH10 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH11 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH12 : (vsl_ok 128 vf )) (PreH13 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH14 : (no_nan Init )) (PreH15 : (no_nan_list X N )) (PreH16 : ((Zlength (T)) = (128 - retval ))) (PreH17 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH18 : (vsl_ok 128 vf )) (PreH19 : (1 <= retval)) (PreH20 : (retval <= (Z.shiftr batch_pre 2))) (PreH21 : (retval <= 128)) (PreH22 : (output_pre <> 0)) (PreH23 : (input_pre <> 0)) (PreH24 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH25 : (0 <= (Z.shiftr batch_pre 2))) (PreH26 : (batch_pre <> 0)) (PreH27 : (0 < batch_pre)) (PreH28 : ((batch_pre % ( 4 ) ) = 0)) (PreH29 : (input_pre <> 0)) (PreH30 : (output_pre <> 0)) (PreH31 : (vsl_ok 128 vf )) (PreH32 : (no_nan Init )) (PreH33 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH34 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPredvfloat32m1_t ( &( "fmax" ) ) )
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  (FloatArray.full input avl (sublist ((N - avl )) (N) (X)) )
  **  ((output_pre) # Float  |-> Init)
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
|--
  “ (1 = 1) ” 
  &&  “ (0 <= (N - avl )) ” 
  &&  “ (avl = 0) ” 
  &&  “ (0 < N) ” 
  &&  “ (N = (Z.shiftr batch_pre 2)) ” 
  &&  “ ((Zlength (V)) = 128) ” 
  &&  “ ((Zlength (X)) = N) ” 
  &&  “ (0 <= avl) ” 
  &&  “ (avl < N) ” 
  &&  “ (1 <= vl) ” 
  &&  “ (vl <= 128) ” 
  &&  “ (input = (input_pre + ((N - avl ) * sizeof(FLOAT)))) ” 
  &&  “ (vl_room 128 avl (vsl_app (vf) (N)) ) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X N ) ” 
  &&  “ ((Zlength (T)) = (128 - retval )) ” 
  &&  “ (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2)))) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (retval <= 128) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (((output_pre + (0 * sizeof(FLOAT)))) # Float  |-> Init)
  **  (UIntArray.undef_full &(( &( "fmax" ) )->ₛ "s") 16 )
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  (FloatArray.full input avl (sublist ((N - avl )) (N) (X)) )
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_11 := xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_11_pure -> xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_11_aux.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_12_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (16 - 1 ))) (PreH2 : (0 <= (N - avl ))) (PreH3 : (avl = 0)) (PreH4 : (0 < N)) (PreH5 : (N = (Z.shiftr batch_pre 2))) (PreH6 : ((Zlength (V)) = 128)) (PreH7 : ((Zlength (X)) = N)) (PreH8 : (0 <= avl)) (PreH9 : (avl < N)) (PreH10 : (1 <= vl)) (PreH11 : (vl <= 128)) (PreH12 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH13 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH14 : (vsl_ok 128 vf )) (PreH15 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH16 : (no_nan Init )) (PreH17 : (no_nan_list X N )) (PreH18 : ((Zlength (T)) = (128 - retval ))) (PreH19 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH20 : (vsl_ok 128 vf )) (PreH21 : (1 <= retval)) (PreH22 : (retval <= (Z.shiftr batch_pre 2))) (PreH23 : (retval <= 128)) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (vsl_ok 128 vf )) (PreH34 : (no_nan Init )) (PreH35 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH36 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPredvfloat32m1_t ( &( "qcpv_t2" ) ) )
  **  (((output_pre + (0 * sizeof(FLOAT)))) # Float  |-> Init)
  **  (UIntArray.full &(( &( "fmax" ) )->ₛ "s") 16 (cons ((bits32 (Init))) (T_2)) )
  **  ((( &( "N" ) )) # UInt64  |-> N)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "avl" ) )) # UInt64  |-> avl)
  **  ((( &( "vl" ) )) # UInt64  |-> vl)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 < N) ” 
  &&  “ (vsl_ok 128 vf ) ”
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_12_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (16 - 1 ))) (PreH2 : (0 <= (N - avl ))) (PreH3 : (avl = 0)) (PreH4 : (0 < N)) (PreH5 : (N = (Z.shiftr batch_pre 2))) (PreH6 : ((Zlength (V)) = 128)) (PreH7 : ((Zlength (X)) = N)) (PreH8 : (0 <= avl)) (PreH9 : (avl < N)) (PreH10 : (1 <= vl)) (PreH11 : (vl <= 128)) (PreH12 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH13 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH14 : (vsl_ok 128 vf )) (PreH15 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH16 : (no_nan Init )) (PreH17 : (no_nan_list X N )) (PreH18 : ((Zlength (T)) = (128 - retval ))) (PreH19 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH20 : (vsl_ok 128 vf )) (PreH21 : (1 <= retval)) (PreH22 : (retval <= (Z.shiftr batch_pre 2))) (PreH23 : (retval <= 128)) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH27 : (0 <= (Z.shiftr batch_pre 2))) (PreH28 : (batch_pre <> 0)) (PreH29 : (0 < batch_pre)) (PreH30 : ((batch_pre % ( 4 ) ) = 0)) (PreH31 : (input_pre <> 0)) (PreH32 : (output_pre <> 0)) (PreH33 : (vsl_ok 128 vf )) (PreH34 : (no_nan Init )) (PreH35 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH36 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UndefStructPredvfloat32m1_t ( &( "qcpv_t2" ) ) )
  **  (((output_pre + (0 * sizeof(FLOAT)))) # Float  |-> Init)
  **  (UIntArray.full &(( &( "fmax" ) )->ₛ "s") 16 (cons ((bits32 (Init))) (T_2)) )
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
|--
  “ (0 < N) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ ((Zlength (T_2)) = (16 - 1 )) ” 
  &&  “ (0 <= (N - avl )) ” 
  &&  “ (avl = 0) ” 
  &&  “ (0 < N) ” 
  &&  “ (N = (Z.shiftr batch_pre 2)) ” 
  &&  “ ((Zlength (V)) = 128) ” 
  &&  “ ((Zlength (X)) = N) ” 
  &&  “ (0 <= avl) ” 
  &&  “ (avl < N) ” 
  &&  “ (1 <= vl) ” 
  &&  “ (vl <= 128) ” 
  &&  “ (input = (input_pre + ((N - avl ) * sizeof(FLOAT)))) ” 
  &&  “ (vl_room 128 avl (vsl_app (vf) (N)) ) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X N ) ” 
  &&  “ ((Zlength (T)) = (128 - retval )) ” 
  &&  “ (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2)))) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (retval <= 128) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.undef_full &(( &( "qcpv_t2" ) )->ₛ "s") 16 )
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
  **  (UIntArray.full &(( &( "fmax" ) )->ₛ "s") 16 (cons ((bits32 (Init))) (T_2)) )
  **  (((output_pre + (0 * sizeof(FLOAT)))) # Float  |-> Init)
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_12 := xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_12_pure -> xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_12_aux.

Definition xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_13 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (vf: (Z -> Z)) (Init: fp32) (X: (@list fp32)) (retval: Z) (T: (@list Z)) (input: Z) (vl: Z) (avl: Z) (V: (@list Z)) (N: Z) (T_2: (@list Z)) (T_3: (@list Z)) (PreH1 : ((Zlength (T_3)) = (16 - 1 ))) (PreH2 : ((Zlength (T_2)) = (16 - 1 ))) (PreH3 : (0 <= (N - avl ))) (PreH4 : (avl = 0)) (PreH5 : (0 < N)) (PreH6 : (N = (Z.shiftr batch_pre 2))) (PreH7 : ((Zlength (V)) = 128)) (PreH8 : ((Zlength (X)) = N)) (PreH9 : (0 <= avl)) (PreH10 : (avl < N)) (PreH11 : (1 <= vl)) (PreH12 : (vl <= 128)) (PreH13 : (input = (input_pre + ((N - avl ) * sizeof(FLOAT))))) (PreH14 : (vl_room 128 avl (vsl_app (vf) (N)) )) (PreH15 : (vsl_ok 128 vf )) (PreH16 : (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V )) (PreH17 : (no_nan Init )) (PreH18 : (no_nan_list X N )) (PreH19 : ((Zlength (T)) = (128 - retval ))) (PreH20 : (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2))))) (PreH21 : (vsl_ok 128 vf )) (PreH22 : (1 <= retval)) (PreH23 : (retval <= (Z.shiftr batch_pre 2))) (PreH24 : (retval <= 128)) (PreH25 : (output_pre <> 0)) (PreH26 : (input_pre <> 0)) (PreH27 : ((batch_pre % ( sizeof(FLOAT) ) ) = 0)) (PreH28 : (0 <= (Z.shiftr batch_pre 2))) (PreH29 : (batch_pre <> 0)) (PreH30 : (0 < batch_pre)) (PreH31 : ((batch_pre % ( 4 ) ) = 0)) (PreH32 : (input_pre <> 0)) (PreH33 : (output_pre <> 0)) (PreH34 : (vsl_ok 128 vf )) (PreH35 : (no_nan Init )) (PreH36 : (no_nan_list X (Z.shiftr batch_pre 2) )) (PreH37 : ((Zlength (X)) = (Z.shiftr batch_pre 2))) ,
  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
  **  (UIntArray.full &(( &( "fmax" ) )->ₛ "s") 16 (cons ((bits32 (Init))) (T_2)) )
  **  (UIntArray.full &(( &( "qcpv_t2" ) )->ₛ "s") 16 (cons ((vredmax_val ((vsl_app (vf) (N))) (V) ((Znth (0) ((cons ((bits32 (Init))) (T_2))) (0))))) (T_3)) )
  **  (((output_pre + (0 * sizeof(FLOAT)))) # Float  |-> Init)
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
|--
  “ ((Zlength (T_3)) = (16 - 1 )) ” 
  &&  “ ((Zlength (T_2)) = (16 - 1 )) ” 
  &&  “ (0 <= (N - avl )) ” 
  &&  “ (avl = 0) ” 
  &&  “ (0 < N) ” 
  &&  “ (N = (Z.shiftr batch_pre 2)) ” 
  &&  “ ((Zlength (V)) = 128) ” 
  &&  “ ((Zlength (X)) = N) ” 
  &&  “ (0 <= avl) ” 
  &&  “ (avl < N) ” 
  &&  “ (1 <= vl) ” 
  &&  “ (vl <= 128) ” 
  &&  “ (input = (input_pre + ((N - avl ) * sizeof(FLOAT)))) ” 
  &&  “ (vl_room 128 avl (vsl_app (vf) (N)) ) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (mx_inv (sublist (0) ((N - avl )) ((bitsl (X)))) (vsl_app (vf) (N)) V ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X N ) ” 
  &&  “ ((Zlength (T)) = (128 - retval )) ” 
  &&  “ (retval = (vsl_app (vf) ((Z.shiftr batch_pre 2)))) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (retval <= 128) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(FLOAT) ) ) = 0) ” 
  &&  “ (0 <= (Z.shiftr batch_pre 2)) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre % ( 4 ) ) = 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (no_nan Init ) ” 
  &&  “ (no_nan_list X (Z.shiftr batch_pre 2) ) ” 
  &&  “ ((Zlength (X)) = (Z.shiftr batch_pre 2)) ”
  &&  (UIntArray.full &(( &( "qcpv_t2" ) )->ₛ "s") 16 (cons ((vredmax_val ((vsl_app (vf) (N))) (V) ((Znth (0) ((cons ((bits32 (Init))) (T_2))) (0))))) (T_3)) )
  **  (UIntArray.full &(( &( "t0" ) )->ₛ "s") 128 V )
  **  (UIntArray.full &(( &( "fmax" ) )->ₛ "s") 16 (cons ((bits32 (Init))) (T_2)) )
  **  (((output_pre + (0 * sizeof(FLOAT)))) # Float  |-> Init)
  **  (FloatArray.full input_pre (N - avl ) (sublist (0) ((N - avl )) (X)) )
.

Module Type VC_Correct.

Include rmax_array_Strategy_Correct.

Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_1 : xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_1.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_2 : xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_2.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_3 : xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_3.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_4 : xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_4.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_5 : xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_5.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_6 : xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_6.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_7 : xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_7.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_8 : xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_8.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_9 : xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_9.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_10 : xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_10.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_11 : xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_11.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_12 : xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_12.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_13 : xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_13.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_14 : xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_14.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_15 : xnn_f32_rmax_ukernel__rvv_u8v_safety_wit_15.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_entail_wit_1 : xnn_f32_rmax_ukernel__rvv_u8v_entail_wit_1.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_entail_wit_2 : xnn_f32_rmax_ukernel__rvv_u8v_entail_wit_2.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_return_wit_1 : xnn_f32_rmax_ukernel__rvv_u8v_return_wit_1.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_1_pure : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_1_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_1 : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_1.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_2_pure : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_2_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_2 : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_2.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_3_pure : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_3_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_3 : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_3.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_4_pure : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_4_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_4 : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_4.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_5_pure : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_5_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_5 : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_5.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_6_pure : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_6_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_6 : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_6.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_7_pure : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_7_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_7 : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_7.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_8_pure : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_8_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_8 : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_8.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_9_pure : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_9_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_9 : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_9.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_10 : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_10.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_11_pure : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_11_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_11 : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_11.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_12_pure : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_12_pure.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_12 : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_12.
Axiom proof_of_xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_13 : xnn_f32_rmax_ukernel__rvv_u8v_partial_solve_wit_13.

End VC_Correct.
