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
Require Import VekLib.RvvLanes.
Require Import VekRvv128.Model.
Local Open Scope sac.
From VekRvv Require Import rvv_char_strategy_goal.
From VekRvv Require Import rvv_char_strategy_proof.
From VekRvv Require Import mod1_strategy_goal.
From VekRvv Require Import mod1_strategy_proof.

(*----- Function xnn_s8_rmin_ukernel__rvv_u8v -----*)

Definition xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_1 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (0 < batch_pre)) (PreH2 : (batch_pre <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (output_pre <> 0)) (PreH5 : ((-128) <= Init)) (PreH6 : (Init <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_2 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (batch_pre = 0)) (PreH2 : (0 < batch_pre)) (PreH3 : (batch_pre <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (output_pre <> 0)) (PreH6 : ((-128) <= Init)) (PreH7 : (Init <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ False ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_3 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : ((batch_pre % ( 1 ) ) = 0)) (PreH2 : (0 <= batch_pre)) (PreH3 : (batch_pre <> 0)) (PreH4 : (0 < batch_pre)) (PreH5 : (batch_pre <= INT64_MAX)) (PreH6 : (input_pre <> 0)) (PreH7 : (output_pre <> 0)) (PreH8 : ((-128) <= Init)) (PreH9 : (Init <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ (sizeof(CHAR) <> 0) ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_4 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : ((batch_pre % ( 1 ) ) = 0)) (PreH2 : (0 <= batch_pre)) (PreH3 : (batch_pre <> 0)) (PreH4 : (0 < batch_pre)) (PreH5 : (batch_pre <= INT64_MAX)) (PreH6 : (input_pre <> 0)) (PreH7 : (output_pre <> 0)) (PreH8 : ((-128) <= Init)) (PreH9 : (Init <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_5 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : ((batch_pre % ( sizeof(CHAR) ) ) <> 0)) (PreH2 : ((batch_pre % ( 1 ) ) = 0)) (PreH3 : (0 <= batch_pre)) (PreH4 : (batch_pre <> 0)) (PreH5 : (0 < batch_pre)) (PreH6 : (batch_pre <= INT64_MAX)) (PreH7 : (input_pre <> 0)) (PreH8 : (output_pre <> 0)) (PreH9 : ((-128) <= Init)) (PreH10 : (Init <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ False ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_6 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH2 : ((batch_pre % ( 1 ) ) = 0)) (PreH3 : (0 <= batch_pre)) (PreH4 : (batch_pre <> 0)) (PreH5 : (0 < batch_pre)) (PreH6 : (batch_pre <= INT64_MAX)) (PreH7 : (input_pre <> 0)) (PreH8 : (output_pre <> 0)) (PreH9 : ((-128) <= Init)) (PreH10 : (Init <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_7 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (input_pre = 0)) (PreH2 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH3 : ((batch_pre % ( 1 ) ) = 0)) (PreH4 : (0 <= batch_pre)) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= INT64_MAX)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : ((-128) <= Init)) (PreH11 : (Init <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ False ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_8 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (input_pre <> 0)) (PreH2 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH3 : ((batch_pre % ( 1 ) ) = 0)) (PreH4 : (0 <= batch_pre)) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= INT64_MAX)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : ((-128) <= Init)) (PreH11 : (Init <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_9 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (output_pre = 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= batch_pre)) (PreH6 : (batch_pre <> 0)) (PreH7 : (0 < batch_pre)) (PreH8 : (batch_pre <= INT64_MAX)) (PreH9 : (input_pre <> 0)) (PreH10 : (output_pre <> 0)) (PreH11 : ((-128) <= Init)) (PreH12 : (Init <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ False ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_10 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (PreH1 : (k = (batch_pre - batch ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH5 : (1 <= vlmax)) (PreH6 : (vlmax <= 128)) (PreH7 : (vlmax <= k)) (PreH8 : (vl_room 128 batch vlmax )) (PreH9 : ((Zlength (A)) = batch_pre)) (PreH10 : ((Zlength (V)) = 128)) (PreH11 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH12 : ((Zlength (T)) = (128 - retval ))) (PreH13 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH14 : ((retval % ( 1 ) ) = 0)) (PreH15 : (vsetvl_rel 128 batch_pre retval )) (PreH16 : (1 <= retval)) (PreH17 : (retval <= batch_pre)) (PreH18 : (output_pre <> 0)) (PreH19 : (input_pre <> 0)) (PreH20 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH21 : ((batch_pre % ( 1 ) ) = 0)) (PreH22 : (0 <= batch_pre)) (PreH23 : (batch_pre <> 0)) (PreH24 : (0 < batch_pre)) (PreH25 : (batch_pre <= INT64_MAX)) (PreH26 : (input_pre <> 0)) (PreH27 : (output_pre <> 0)) (PreH28 : ((-128) <= Init)) (PreH29 : (Init <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_11 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (PreH1 : (batch <= 0)) (PreH2 : (k = (batch_pre - batch ))) (PreH3 : (0 <= batch)) (PreH4 : (batch <= batch_pre)) (PreH5 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH6 : (1 <= vlmax)) (PreH7 : (vlmax <= 128)) (PreH8 : (vlmax <= k)) (PreH9 : (vl_room 128 batch vlmax )) (PreH10 : ((Zlength (A)) = batch_pre)) (PreH11 : ((Zlength (V)) = 128)) (PreH12 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH13 : ((Zlength (T)) = (128 - retval ))) (PreH14 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH15 : ((retval % ( 1 ) ) = 0)) (PreH16 : (vsetvl_rel 128 batch_pre retval )) (PreH17 : (1 <= retval)) (PreH18 : (retval <= batch_pre)) (PreH19 : (output_pre <> 0)) (PreH20 : (input_pre <> 0)) (PreH21 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH22 : ((batch_pre % ( 1 ) ) = 0)) (PreH23 : (0 <= batch_pre)) (PreH24 : (batch_pre <> 0)) (PreH25 : (0 < batch_pre)) (PreH26 : (batch_pre <= INT64_MAX)) (PreH27 : (input_pre <> 0)) (PreH28 : (output_pre <> 0)) (PreH29 : ((-128) <= Init)) (PreH30 : (Init <= 127)) ,
  (UndefStructPredvint8m1_t ( &( "min" ) ) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_12 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (PreH1 : ((Zlength (T_3)) = (16 - 1 ))) (PreH2 : ((Zlength (T_2)) = (16 - 1 ))) (PreH3 : ((vlmax % ( 1 ) ) = 0)) (PreH4 : ((batch % ( 1 ) ) = 0)) (PreH5 : (0 <= 128)) (PreH6 : (0 <= k)) (PreH7 : (batch <= 0)) (PreH8 : (k = (batch_pre - batch ))) (PreH9 : (0 <= batch)) (PreH10 : (batch <= batch_pre)) (PreH11 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH12 : (1 <= vlmax)) (PreH13 : (vlmax <= 128)) (PreH14 : (vlmax <= k)) (PreH15 : (vl_room 128 batch vlmax )) (PreH16 : ((Zlength (A)) = batch_pre)) (PreH17 : ((Zlength (V)) = 128)) (PreH18 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH19 : ((Zlength (T)) = (128 - retval ))) (PreH20 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH21 : ((retval % ( 1 ) ) = 0)) (PreH22 : (vsetvl_rel 128 batch_pre retval )) (PreH23 : (1 <= retval)) (PreH24 : (retval <= batch_pre)) (PreH25 : (output_pre <> 0)) (PreH26 : (input_pre <> 0)) (PreH27 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH28 : ((batch_pre % ( 1 ) ) = 0)) (PreH29 : (0 <= batch_pre)) (PreH30 : (batch_pre <> 0)) (PreH31 : (0 < batch_pre)) (PreH32 : (batch_pre <= INT64_MAX)) (PreH33 : (input_pre <> 0)) (PreH34 : (output_pre <> 0)) (PreH35 : ((-128) <= Init)) (PreH36 : (Init <= 127)) ,
  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 16 (cons (Init) (T_2)) )
  **  (CharArray.full &(( &( "qcpv_t2" ) )->ₛ "s") 16 (cons ((rmin_fold ((Znth (0) ((cons (Init) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_3)) )
  **  ((output_pre) # Char  |-> Init)
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_entail_wit_1 := 
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (128 - retval ))) (PreH2 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 128 batch_pre retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch_pre)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH10 : ((batch_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= batch_pre)) (PreH12 : (batch_pre <> 0)) (PreH13 : (0 < batch_pre)) (PreH14 : (batch_pre <= INT64_MAX)) (PreH15 : (input_pre <> 0)) (PreH16 : (output_pre <> 0)) (PreH17 : ((-128) <= Init)) (PreH18 : (Init <= 127)) ,
  (CharArray.full input_pre batch_pre A )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 (app ((sublist (0) (retval) (A))) (T)) )
  **  ((output_pre) # Char  |-> Init)
|--
  EX (V: (@list Z))  (k: Z) ,
  “ (k = (batch_pre - (batch_pre - retval ) )) ” 
  &&  “ (0 <= (batch_pre - retval )) ” 
  &&  “ ((batch_pre - retval ) <= batch_pre) ” 
  &&  “ ((input_pre + (retval * sizeof(CHAR))) = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= 128) ” 
  &&  “ (retval <= k) ” 
  &&  “ (vl_room 128 (batch_pre - retval ) retval ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 128) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) retval V ) ” 
  &&  “ ((Zlength (T)) = (128 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch_pre retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ ((-128) <= Init) ” 
  &&  “ (Init <= 127) ”
  &&  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full (input_pre + (retval * sizeof(CHAR))) (batch_pre - retval ) (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
) \/
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (128 - retval ))) (PreH2 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 128 batch_pre retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch_pre)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH10 : ((batch_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= batch_pre)) (PreH12 : (batch_pre <> 0)) (PreH13 : (0 < batch_pre)) (PreH14 : (batch_pre <= INT64_MAX)) (PreH15 : (input_pre <> 0)) (PreH16 : (output_pre <> 0)) (PreH17 : ((-128) <= Init)) (PreH18 : (Init <= 127)) ,
  TT && emp 
|--
  “ (mn_inv (sublist (0) ((batch_pre - (batch_pre - retval ) )) (A)) retval (app ((sublist (0) (retval) (A))) (T)) ) ” 
  &&  “ ((Zlength ((app ((sublist (0) (retval) (A))) (T)))) = 128) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ (vl_room 128 (batch_pre - retval ) retval ) ” 
  &&  “ (retval <= 128) ”
  &&  emp
).

Definition xnn_s8_rmin_ukernel__rvv_u8v_entail_wit_1_split_goal_1 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (128 - retval ))) (PreH2 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 128 batch_pre retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch_pre)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH10 : ((batch_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= batch_pre)) (PreH12 : (batch_pre <> 0)) (PreH13 : (0 < batch_pre)) (PreH14 : (batch_pre <= INT64_MAX)) (PreH15 : (input_pre <> 0)) (PreH16 : (output_pre <> 0)) (PreH17 : ((-128) <= Init)) (PreH18 : (Init <= 127)) ,
  (mn_inv (sublist (0) ((batch_pre - (batch_pre - retval ) )) (A)) retval (app ((sublist (0) (retval) (A))) (T)) )
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_entail_wit_1_split_goal_2 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (128 - retval ))) (PreH2 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 128 batch_pre retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch_pre)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH10 : ((batch_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= batch_pre)) (PreH12 : (batch_pre <> 0)) (PreH13 : (0 < batch_pre)) (PreH14 : (batch_pre <= INT64_MAX)) (PreH15 : (input_pre <> 0)) (PreH16 : (output_pre <> 0)) (PreH17 : ((-128) <= Init)) (PreH18 : (Init <= 127)) ,
  ((Zlength ((app ((sublist (0) (retval) (A))) (T)))) = 128)
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_entail_wit_1_split_goal_3 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (128 - retval ))) (PreH2 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 128 batch_pre retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch_pre)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH10 : ((batch_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= batch_pre)) (PreH12 : (batch_pre <> 0)) (PreH13 : (0 < batch_pre)) (PreH14 : (batch_pre <= INT64_MAX)) (PreH15 : (input_pre <> 0)) (PreH16 : (output_pre <> 0)) (PreH17 : ((-128) <= Init)) (PreH18 : (Init <= 127)) ,
  ((Zlength (A)) = batch_pre)
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_entail_wit_1_split_goal_4 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (128 - retval ))) (PreH2 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 128 batch_pre retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch_pre)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH10 : ((batch_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= batch_pre)) (PreH12 : (batch_pre <> 0)) (PreH13 : (0 < batch_pre)) (PreH14 : (batch_pre <= INT64_MAX)) (PreH15 : (input_pre <> 0)) (PreH16 : (output_pre <> 0)) (PreH17 : ((-128) <= Init)) (PreH18 : (Init <= 127)) ,
  (vl_room 128 (batch_pre - retval ) retval )
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_entail_wit_1_split_goal_5 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (128 - retval ))) (PreH2 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 128 batch_pre retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch_pre)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH10 : ((batch_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= batch_pre)) (PreH12 : (batch_pre <> 0)) (PreH13 : (0 < batch_pre)) (PreH14 : (batch_pre <= INT64_MAX)) (PreH15 : (input_pre <> 0)) (PreH16 : (output_pre <> 0)) (PreH17 : ((-128) <= Init)) (PreH18 : (Init <= 127)) ,
  (retval <= 128)
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_entail_wit_2 := 
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V_2: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH2 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH3 : ((retval_2 % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 128 batch retval_2 )) (PreH5 : (1 <= retval_2)) (PreH6 : (retval_2 <= batch)) (PreH7 : ((vlmax % ( 1 ) ) = 0)) (PreH8 : ((batch % ( 1 ) ) = 0)) (PreH9 : (0 <= 128)) (PreH10 : (0 <= k_2)) (PreH11 : (batch > 0)) (PreH12 : (k_2 = (batch_pre - batch ))) (PreH13 : (0 <= batch)) (PreH14 : (batch <= batch_pre)) (PreH15 : (input = (input_pre + (k_2 * sizeof(CHAR))))) (PreH16 : (1 <= vlmax)) (PreH17 : (vlmax <= 128)) (PreH18 : (vlmax <= k_2)) (PreH19 : (vl_room 128 batch vlmax )) (PreH20 : ((Zlength (A)) = batch_pre)) (PreH21 : ((Zlength (V_2)) = 128)) (PreH22 : (mn_inv (sublist (0) (k_2) (A)) vlmax V_2 )) (PreH23 : ((Zlength (T)) = (128 - retval ))) (PreH24 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH25 : ((retval % ( 1 ) ) = 0)) (PreH26 : (vsetvl_rel 128 batch_pre retval )) (PreH27 : (1 <= retval)) (PreH28 : (retval <= batch_pre)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH32 : ((batch_pre % ( 1 ) ) = 0)) (PreH33 : (0 <= batch_pre)) (PreH34 : (batch_pre <> 0)) (PreH35 : (0 < batch_pre)) (PreH36 : (batch_pre <= INT64_MAX)) (PreH37 : (input_pre <> 0)) (PreH38 : (output_pre <> 0)) (PreH39 : ((-128) <= Init)) (PreH40 : (Init <= 127)) ,
  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 (vmin_tu_list (retval_2) (V_2) ((app ((sublist (0) (retval_2) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.full input_pre k_2 (sublist (0) (k_2) (A)) )
  **  ((output_pre) # Char  |-> Init)
|--
  EX (V: (@list Z))  (k: Z) ,
  “ (k = (batch_pre - (batch - retval_2 ) )) ” 
  &&  “ (0 <= (batch - retval_2 )) ” 
  &&  “ ((batch - retval_2 ) <= batch_pre) ” 
  &&  “ ((input + (retval_2 * sizeof(CHAR))) = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 128) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 128 (batch - retval_2 ) vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 128) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ ((Zlength (T)) = (128 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch_pre retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ ((-128) <= Init) ” 
  &&  “ (Init <= 127) ”
  &&  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full (input + (retval_2 * sizeof(CHAR))) (batch - retval_2 ) (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
) \/
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V_2: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : (0 <= (batch - (batch - retval_2 ) ))) (PreH2 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH3 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH4 : ((retval_2 % ( 1 ) ) = 0)) (PreH5 : (vsetvl_rel 128 batch retval_2 )) (PreH6 : (1 <= retval_2)) (PreH7 : (retval_2 <= batch)) (PreH8 : ((vlmax % ( 1 ) ) = 0)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= 128)) (PreH11 : (0 <= k_2)) (PreH12 : (batch > 0)) (PreH13 : (k_2 = (batch_pre - batch ))) (PreH14 : (0 <= batch)) (PreH15 : (batch <= batch_pre)) (PreH16 : (input = (input_pre + (k_2 * sizeof(CHAR))))) (PreH17 : (1 <= vlmax)) (PreH18 : (vlmax <= 128)) (PreH19 : (vlmax <= k_2)) (PreH20 : (vl_room 128 batch vlmax )) (PreH21 : ((Zlength (A)) = batch_pre)) (PreH22 : ((Zlength (V_2)) = 128)) (PreH23 : (mn_inv (sublist (0) (k_2) (A)) vlmax V_2 )) (PreH24 : ((Zlength (T)) = (128 - retval ))) (PreH25 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH26 : ((retval % ( 1 ) ) = 0)) (PreH27 : (vsetvl_rel 128 batch_pre retval )) (PreH28 : (1 <= retval)) (PreH29 : (retval <= batch_pre)) (PreH30 : (output_pre <> 0)) (PreH31 : (input_pre <> 0)) (PreH32 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH33 : ((batch_pre % ( 1 ) ) = 0)) (PreH34 : (0 <= batch_pre)) (PreH35 : (batch_pre <> 0)) (PreH36 : (0 < batch_pre)) (PreH37 : (batch_pre <= INT64_MAX)) (PreH38 : (input_pre <> 0)) (PreH39 : (output_pre <> 0)) (PreH40 : ((-128) <= Init)) (PreH41 : (Init <= 127)) ,
  TT && emp 
|--
  “ (mn_inv (sublist (0) ((batch_pre - (batch - retval_2 ) )) (A)) vlmax (vmin_tu_list (retval_2) (V_2) ((app ((sublist (0) (retval_2) ((sublist ((batch_pre - batch )) (batch_pre) (A))))) (T_2)))) ) ” 
  &&  “ ((Zlength ((vmin_tu_list (retval_2) (V_2) ((app ((sublist (0) (retval_2) ((sublist ((batch_pre - batch )) (batch_pre) (A))))) (T_2)))))) = 128) ” 
  &&  “ (vl_room 128 (batch - retval_2 ) vlmax ) ” 
  &&  “ ((sublist ((batch - (batch - retval_2 ) )) (batch) ((sublist ((batch_pre - batch )) (batch_pre) (A)))) = (sublist ((batch_pre - (batch - retval_2 ) )) (batch_pre) (A))) ” 
  &&  “ ((app ((sublist (0) ((batch_pre - batch )) (A))) ((sublist (0) ((batch - (batch - retval_2 ) )) ((sublist ((batch_pre - batch )) (batch_pre) (A)))))) = (sublist (0) ((batch_pre - (batch - retval_2 ) )) (A))) ”
  &&  emp
).

Definition xnn_s8_rmin_ukernel__rvv_u8v_entail_wit_2_split_goal_1 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V_2: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : (0 <= (batch - (batch - retval_2 ) ))) (PreH2 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH3 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH4 : ((retval_2 % ( 1 ) ) = 0)) (PreH5 : (vsetvl_rel 128 batch retval_2 )) (PreH6 : (1 <= retval_2)) (PreH7 : (retval_2 <= batch)) (PreH8 : ((vlmax % ( 1 ) ) = 0)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= 128)) (PreH11 : (0 <= k_2)) (PreH12 : (batch > 0)) (PreH13 : (k_2 = (batch_pre - batch ))) (PreH14 : (0 <= batch)) (PreH15 : (batch <= batch_pre)) (PreH16 : (input = (input_pre + (k_2 * sizeof(CHAR))))) (PreH17 : (1 <= vlmax)) (PreH18 : (vlmax <= 128)) (PreH19 : (vlmax <= k_2)) (PreH20 : (vl_room 128 batch vlmax )) (PreH21 : ((Zlength (A)) = batch_pre)) (PreH22 : ((Zlength (V_2)) = 128)) (PreH23 : (mn_inv (sublist (0) (k_2) (A)) vlmax V_2 )) (PreH24 : ((Zlength (T)) = (128 - retval ))) (PreH25 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH26 : ((retval % ( 1 ) ) = 0)) (PreH27 : (vsetvl_rel 128 batch_pre retval )) (PreH28 : (1 <= retval)) (PreH29 : (retval <= batch_pre)) (PreH30 : (output_pre <> 0)) (PreH31 : (input_pre <> 0)) (PreH32 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH33 : ((batch_pre % ( 1 ) ) = 0)) (PreH34 : (0 <= batch_pre)) (PreH35 : (batch_pre <> 0)) (PreH36 : (0 < batch_pre)) (PreH37 : (batch_pre <= INT64_MAX)) (PreH38 : (input_pre <> 0)) (PreH39 : (output_pre <> 0)) (PreH40 : ((-128) <= Init)) (PreH41 : (Init <= 127)) ,
  (mn_inv (sublist (0) ((batch_pre - (batch - retval_2 ) )) (A)) vlmax (vmin_tu_list (retval_2) (V_2) ((app ((sublist (0) (retval_2) ((sublist ((batch_pre - batch )) (batch_pre) (A))))) (T_2)))) )
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_entail_wit_2_split_goal_2 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V_2: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : (0 <= (batch - (batch - retval_2 ) ))) (PreH2 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH3 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH4 : ((retval_2 % ( 1 ) ) = 0)) (PreH5 : (vsetvl_rel 128 batch retval_2 )) (PreH6 : (1 <= retval_2)) (PreH7 : (retval_2 <= batch)) (PreH8 : ((vlmax % ( 1 ) ) = 0)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= 128)) (PreH11 : (0 <= k_2)) (PreH12 : (batch > 0)) (PreH13 : (k_2 = (batch_pre - batch ))) (PreH14 : (0 <= batch)) (PreH15 : (batch <= batch_pre)) (PreH16 : (input = (input_pre + (k_2 * sizeof(CHAR))))) (PreH17 : (1 <= vlmax)) (PreH18 : (vlmax <= 128)) (PreH19 : (vlmax <= k_2)) (PreH20 : (vl_room 128 batch vlmax )) (PreH21 : ((Zlength (A)) = batch_pre)) (PreH22 : ((Zlength (V_2)) = 128)) (PreH23 : (mn_inv (sublist (0) (k_2) (A)) vlmax V_2 )) (PreH24 : ((Zlength (T)) = (128 - retval ))) (PreH25 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH26 : ((retval % ( 1 ) ) = 0)) (PreH27 : (vsetvl_rel 128 batch_pre retval )) (PreH28 : (1 <= retval)) (PreH29 : (retval <= batch_pre)) (PreH30 : (output_pre <> 0)) (PreH31 : (input_pre <> 0)) (PreH32 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH33 : ((batch_pre % ( 1 ) ) = 0)) (PreH34 : (0 <= batch_pre)) (PreH35 : (batch_pre <> 0)) (PreH36 : (0 < batch_pre)) (PreH37 : (batch_pre <= INT64_MAX)) (PreH38 : (input_pre <> 0)) (PreH39 : (output_pre <> 0)) (PreH40 : ((-128) <= Init)) (PreH41 : (Init <= 127)) ,
  ((Zlength ((vmin_tu_list (retval_2) (V_2) ((app ((sublist (0) (retval_2) ((sublist ((batch_pre - batch )) (batch_pre) (A))))) (T_2)))))) = 128)
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_entail_wit_2_split_goal_3 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V_2: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : (0 <= (batch - (batch - retval_2 ) ))) (PreH2 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH3 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH4 : ((retval_2 % ( 1 ) ) = 0)) (PreH5 : (vsetvl_rel 128 batch retval_2 )) (PreH6 : (1 <= retval_2)) (PreH7 : (retval_2 <= batch)) (PreH8 : ((vlmax % ( 1 ) ) = 0)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= 128)) (PreH11 : (0 <= k_2)) (PreH12 : (batch > 0)) (PreH13 : (k_2 = (batch_pre - batch ))) (PreH14 : (0 <= batch)) (PreH15 : (batch <= batch_pre)) (PreH16 : (input = (input_pre + (k_2 * sizeof(CHAR))))) (PreH17 : (1 <= vlmax)) (PreH18 : (vlmax <= 128)) (PreH19 : (vlmax <= k_2)) (PreH20 : (vl_room 128 batch vlmax )) (PreH21 : ((Zlength (A)) = batch_pre)) (PreH22 : ((Zlength (V_2)) = 128)) (PreH23 : (mn_inv (sublist (0) (k_2) (A)) vlmax V_2 )) (PreH24 : ((Zlength (T)) = (128 - retval ))) (PreH25 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH26 : ((retval % ( 1 ) ) = 0)) (PreH27 : (vsetvl_rel 128 batch_pre retval )) (PreH28 : (1 <= retval)) (PreH29 : (retval <= batch_pre)) (PreH30 : (output_pre <> 0)) (PreH31 : (input_pre <> 0)) (PreH32 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH33 : ((batch_pre % ( 1 ) ) = 0)) (PreH34 : (0 <= batch_pre)) (PreH35 : (batch_pre <> 0)) (PreH36 : (0 < batch_pre)) (PreH37 : (batch_pre <= INT64_MAX)) (PreH38 : (input_pre <> 0)) (PreH39 : (output_pre <> 0)) (PreH40 : ((-128) <= Init)) (PreH41 : (Init <= 127)) ,
  (vl_room 128 (batch - retval_2 ) vlmax )
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_entail_wit_2_split_goal_4 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V_2: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : (0 <= (batch - (batch - retval_2 ) ))) (PreH2 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH3 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH4 : ((retval_2 % ( 1 ) ) = 0)) (PreH5 : (vsetvl_rel 128 batch retval_2 )) (PreH6 : (1 <= retval_2)) (PreH7 : (retval_2 <= batch)) (PreH8 : ((vlmax % ( 1 ) ) = 0)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= 128)) (PreH11 : (0 <= k_2)) (PreH12 : (batch > 0)) (PreH13 : (k_2 = (batch_pre - batch ))) (PreH14 : (0 <= batch)) (PreH15 : (batch <= batch_pre)) (PreH16 : (input = (input_pre + (k_2 * sizeof(CHAR))))) (PreH17 : (1 <= vlmax)) (PreH18 : (vlmax <= 128)) (PreH19 : (vlmax <= k_2)) (PreH20 : (vl_room 128 batch vlmax )) (PreH21 : ((Zlength (A)) = batch_pre)) (PreH22 : ((Zlength (V_2)) = 128)) (PreH23 : (mn_inv (sublist (0) (k_2) (A)) vlmax V_2 )) (PreH24 : ((Zlength (T)) = (128 - retval ))) (PreH25 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH26 : ((retval % ( 1 ) ) = 0)) (PreH27 : (vsetvl_rel 128 batch_pre retval )) (PreH28 : (1 <= retval)) (PreH29 : (retval <= batch_pre)) (PreH30 : (output_pre <> 0)) (PreH31 : (input_pre <> 0)) (PreH32 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH33 : ((batch_pre % ( 1 ) ) = 0)) (PreH34 : (0 <= batch_pre)) (PreH35 : (batch_pre <> 0)) (PreH36 : (0 < batch_pre)) (PreH37 : (batch_pre <= INT64_MAX)) (PreH38 : (input_pre <> 0)) (PreH39 : (output_pre <> 0)) (PreH40 : ((-128) <= Init)) (PreH41 : (Init <= 127)) ,
  ((sublist ((batch - (batch - retval_2 ) )) (batch) ((sublist ((batch_pre - batch )) (batch_pre) (A)))) = (sublist ((batch_pre - (batch - retval_2 ) )) (batch_pre) (A)))
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_entail_wit_2_split_goal_5 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V_2: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : (0 <= (batch - (batch - retval_2 ) ))) (PreH2 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH3 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH4 : ((retval_2 % ( 1 ) ) = 0)) (PreH5 : (vsetvl_rel 128 batch retval_2 )) (PreH6 : (1 <= retval_2)) (PreH7 : (retval_2 <= batch)) (PreH8 : ((vlmax % ( 1 ) ) = 0)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= 128)) (PreH11 : (0 <= k_2)) (PreH12 : (batch > 0)) (PreH13 : (k_2 = (batch_pre - batch ))) (PreH14 : (0 <= batch)) (PreH15 : (batch <= batch_pre)) (PreH16 : (input = (input_pre + (k_2 * sizeof(CHAR))))) (PreH17 : (1 <= vlmax)) (PreH18 : (vlmax <= 128)) (PreH19 : (vlmax <= k_2)) (PreH20 : (vl_room 128 batch vlmax )) (PreH21 : ((Zlength (A)) = batch_pre)) (PreH22 : ((Zlength (V_2)) = 128)) (PreH23 : (mn_inv (sublist (0) (k_2) (A)) vlmax V_2 )) (PreH24 : ((Zlength (T)) = (128 - retval ))) (PreH25 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH26 : ((retval % ( 1 ) ) = 0)) (PreH27 : (vsetvl_rel 128 batch_pre retval )) (PreH28 : (1 <= retval)) (PreH29 : (retval <= batch_pre)) (PreH30 : (output_pre <> 0)) (PreH31 : (input_pre <> 0)) (PreH32 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH33 : ((batch_pre % ( 1 ) ) = 0)) (PreH34 : (0 <= batch_pre)) (PreH35 : (batch_pre <> 0)) (PreH36 : (0 < batch_pre)) (PreH37 : (batch_pre <= INT64_MAX)) (PreH38 : (input_pre <> 0)) (PreH39 : (output_pre <> 0)) (PreH40 : ((-128) <= Init)) (PreH41 : (Init <= 127)) ,
  ((app ((sublist (0) ((batch_pre - batch )) (A))) ((sublist (0) ((batch - (batch - retval_2 ) )) ((sublist ((batch_pre - batch )) (batch_pre) (A)))))) = (sublist (0) ((batch_pre - (batch - retval_2 ) )) (A)))
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_return_wit_1 := 
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (retval_2: Z) (PreH1 : (retval_2 = (Znth (0) ((cons ((rmin_fold ((Znth (0) ((cons (Init) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_3))) (0)))) (PreH2 : (0 <= 16)) (PreH3 : ((Zlength (T_3)) = (16 - 1 ))) (PreH4 : ((Zlength (T_2)) = (16 - 1 ))) (PreH5 : ((vlmax % ( 1 ) ) = 0)) (PreH6 : ((batch % ( 1 ) ) = 0)) (PreH7 : (0 <= 128)) (PreH8 : (0 <= k)) (PreH9 : (batch <= 0)) (PreH10 : (k = (batch_pre - batch ))) (PreH11 : (0 <= batch)) (PreH12 : (batch <= batch_pre)) (PreH13 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH14 : (1 <= vlmax)) (PreH15 : (vlmax <= 128)) (PreH16 : (vlmax <= k)) (PreH17 : (vl_room 128 batch vlmax )) (PreH18 : ((Zlength (A)) = batch_pre)) (PreH19 : ((Zlength (V)) = 128)) (PreH20 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH21 : ((Zlength (T)) = (128 - retval ))) (PreH22 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH23 : ((retval % ( 1 ) ) = 0)) (PreH24 : (vsetvl_rel 128 batch_pre retval )) (PreH25 : (1 <= retval)) (PreH26 : (retval <= batch_pre)) (PreH27 : (output_pre <> 0)) (PreH28 : (input_pre <> 0)) (PreH29 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH30 : ((batch_pre % ( 1 ) ) = 0)) (PreH31 : (0 <= batch_pre)) (PreH32 : (batch_pre <> 0)) (PreH33 : (0 < batch_pre)) (PreH34 : (batch_pre <= INT64_MAX)) (PreH35 : (input_pre <> 0)) (PreH36 : (output_pre <> 0)) (PreH37 : ((-128) <= Init)) (PreH38 : (Init <= 127)) ,
  (((output_pre + (0 * sizeof(CHAR)))) # Char  |-> retval_2)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
|--
  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> (rmin_values (Init) (batch_pre) (A)))
) \/
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (retval_2: Z) (PreH1 : (retval_2 = (Znth (0) ((cons ((rmin_fold ((Znth (0) ((cons (Init) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_3))) (0)))) (PreH2 : (0 <= 16)) (PreH3 : ((Zlength (T_3)) = (16 - 1 ))) (PreH4 : ((Zlength (T_2)) = (16 - 1 ))) (PreH5 : ((vlmax % ( 1 ) ) = 0)) (PreH6 : ((batch % ( 1 ) ) = 0)) (PreH7 : (0 <= 128)) (PreH8 : (0 <= k)) (PreH9 : (batch <= 0)) (PreH10 : (k = (batch_pre - batch ))) (PreH11 : (0 <= batch)) (PreH12 : (batch <= batch_pre)) (PreH13 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH14 : (1 <= vlmax)) (PreH15 : (vlmax <= 128)) (PreH16 : (vlmax <= k)) (PreH17 : (vl_room 128 batch vlmax )) (PreH18 : ((Zlength (A)) = batch_pre)) (PreH19 : ((Zlength (V)) = 128)) (PreH20 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH21 : ((Zlength (T)) = (128 - retval ))) (PreH22 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH23 : ((retval % ( 1 ) ) = 0)) (PreH24 : (vsetvl_rel 128 batch_pre retval )) (PreH25 : (1 <= retval)) (PreH26 : (retval <= batch_pre)) (PreH27 : (output_pre <> 0)) (PreH28 : (input_pre <> 0)) (PreH29 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH30 : ((batch_pre % ( 1 ) ) = 0)) (PreH31 : (0 <= batch_pre)) (PreH32 : (batch_pre <> 0)) (PreH33 : (0 < batch_pre)) (PreH34 : (batch_pre <= INT64_MAX)) (PreH35 : (input_pre <> 0)) (PreH36 : (output_pre <> 0)) (PreH37 : ((-128) <= Init)) (PreH38 : (Init <= 127)) ,
  (((output_pre + (0 * sizeof(CHAR)))) # Char  |-> retval_2)
|--
  “ ((app ((sublist (0) ((batch_pre - batch )) (A))) ((sublist ((batch_pre - batch )) (batch_pre) (A)))) = A) ”
  &&  ((output_pre) # Char  |-> (rmin_values (Init) (batch_pre) (A)))
).

Definition xnn_s8_rmin_ukernel__rvv_u8v_return_wit_1_split_goal_1 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (retval_2: Z) (PreH1 : (retval_2 = (Znth (0) ((cons ((rmin_fold ((Znth (0) ((cons (Init) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_3))) (0)))) (PreH2 : (0 <= 16)) (PreH3 : ((Zlength (T_3)) = (16 - 1 ))) (PreH4 : ((Zlength (T_2)) = (16 - 1 ))) (PreH5 : ((vlmax % ( 1 ) ) = 0)) (PreH6 : ((batch % ( 1 ) ) = 0)) (PreH7 : (0 <= 128)) (PreH8 : (0 <= k)) (PreH9 : (batch <= 0)) (PreH10 : (k = (batch_pre - batch ))) (PreH11 : (0 <= batch)) (PreH12 : (batch <= batch_pre)) (PreH13 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH14 : (1 <= vlmax)) (PreH15 : (vlmax <= 128)) (PreH16 : (vlmax <= k)) (PreH17 : (vl_room 128 batch vlmax )) (PreH18 : ((Zlength (A)) = batch_pre)) (PreH19 : ((Zlength (V)) = 128)) (PreH20 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH21 : ((Zlength (T)) = (128 - retval ))) (PreH22 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH23 : ((retval % ( 1 ) ) = 0)) (PreH24 : (vsetvl_rel 128 batch_pre retval )) (PreH25 : (1 <= retval)) (PreH26 : (retval <= batch_pre)) (PreH27 : (output_pre <> 0)) (PreH28 : (input_pre <> 0)) (PreH29 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH30 : ((batch_pre % ( 1 ) ) = 0)) (PreH31 : (0 <= batch_pre)) (PreH32 : (batch_pre <> 0)) (PreH33 : (0 < batch_pre)) (PreH34 : (batch_pre <= INT64_MAX)) (PreH35 : (input_pre <> 0)) (PreH36 : (output_pre <> 0)) (PreH37 : ((-128) <= Init)) (PreH38 : (Init <= 127)) ,
  (((output_pre + (0 * sizeof(CHAR)))) # Char  |-> retval_2)
|--
  “ ((app ((sublist (0) ((batch_pre - batch )) (A))) ((sublist ((batch_pre - batch )) (batch_pre) (A)))) = A) ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_return_wit_1_split_goal_spatial := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (retval_2: Z) (PreH1 : (retval_2 = (Znth (0) ((cons ((rmin_fold ((Znth (0) ((cons (Init) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_3))) (0)))) (PreH2 : (0 <= 16)) (PreH3 : ((Zlength (T_3)) = (16 - 1 ))) (PreH4 : ((Zlength (T_2)) = (16 - 1 ))) (PreH5 : ((vlmax % ( 1 ) ) = 0)) (PreH6 : ((batch % ( 1 ) ) = 0)) (PreH7 : (0 <= 128)) (PreH8 : (0 <= k)) (PreH9 : (batch <= 0)) (PreH10 : (k = (batch_pre - batch ))) (PreH11 : (0 <= batch)) (PreH12 : (batch <= batch_pre)) (PreH13 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH14 : (1 <= vlmax)) (PreH15 : (vlmax <= 128)) (PreH16 : (vlmax <= k)) (PreH17 : (vl_room 128 batch vlmax )) (PreH18 : ((Zlength (A)) = batch_pre)) (PreH19 : ((Zlength (V)) = 128)) (PreH20 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH21 : ((Zlength (T)) = (128 - retval ))) (PreH22 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH23 : ((retval % ( 1 ) ) = 0)) (PreH24 : (vsetvl_rel 128 batch_pre retval )) (PreH25 : (1 <= retval)) (PreH26 : (retval <= batch_pre)) (PreH27 : (output_pre <> 0)) (PreH28 : (input_pre <> 0)) (PreH29 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH30 : ((batch_pre % ( 1 ) ) = 0)) (PreH31 : (0 <= batch_pre)) (PreH32 : (batch_pre <> 0)) (PreH33 : (0 < batch_pre)) (PreH34 : (batch_pre <= INT64_MAX)) (PreH35 : (input_pre <> 0)) (PreH36 : (output_pre <> 0)) (PreH37 : ((-128) <= Init)) (PreH38 : (Init <= 127)) ,
  (((output_pre + (0 * sizeof(CHAR)))) # Char  |-> retval_2)
|--
  ((output_pre) # Char  |-> (rmin_values (Init) (batch_pre) (A)))
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_1_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (batch_pre <> 0)) (PreH2 : (0 < batch_pre)) (PreH3 : (batch_pre <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (output_pre <> 0)) (PreH6 : ((-128) <= Init)) (PreH7 : (Init <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ (1 <> 0) ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_1_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (batch_pre <> 0)) (PreH2 : (0 < batch_pre)) (PreH3 : (batch_pre <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (output_pre <> 0)) (PreH6 : ((-128) <= Init)) (PreH7 : (Init <= 127)) ,
  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ (1 <> 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ ((-128) <= Init) ” 
  &&  “ (Init <= 127) ”
  &&  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_1 := xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_1_pure -> xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_1_aux.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_2_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH2 : ((batch_pre % ( 1 ) ) = 0)) (PreH3 : (0 <= batch_pre)) (PreH4 : (batch_pre <> 0)) (PreH5 : (0 < batch_pre)) (PreH6 : (batch_pre <= INT64_MAX)) (PreH7 : (input_pre <> 0)) (PreH8 : (output_pre <> 0)) (PreH9 : ((-128) <= Init)) (PreH10 : (Init <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ (1 <> 0) ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_2_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH2 : ((batch_pre % ( 1 ) ) = 0)) (PreH3 : (0 <= batch_pre)) (PreH4 : (batch_pre <> 0)) (PreH5 : (0 < batch_pre)) (PreH6 : (batch_pre <= INT64_MAX)) (PreH7 : (input_pre <> 0)) (PreH8 : (output_pre <> 0)) (PreH9 : ((-128) <= Init)) (PreH10 : (Init <= 127)) ,
  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ (1 <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ ((-128) <= Init) ” 
  &&  “ (Init <= 127) ”
  &&  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_2 := xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_2_pure -> xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_2_aux.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_3_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (input_pre <> 0)) (PreH2 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH3 : ((batch_pre % ( 1 ) ) = 0)) (PreH4 : (0 <= batch_pre)) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= INT64_MAX)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : ((-128) <= Init)) (PreH11 : (Init <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ (1 <> 0) ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_3_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (input_pre <> 0)) (PreH2 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH3 : ((batch_pre % ( 1 ) ) = 0)) (PreH4 : (0 <= batch_pre)) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= INT64_MAX)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : ((-128) <= Init)) (PreH11 : (Init <= 127)) ,
  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ (1 <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ ((-128) <= Init) ” 
  &&  “ (Init <= 127) ”
  &&  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_3 := xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_3_pure -> xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_3_aux.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_4_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= batch_pre)) (PreH6 : (batch_pre <> 0)) (PreH7 : (0 < batch_pre)) (PreH8 : (batch_pre <= INT64_MAX)) (PreH9 : (input_pre <> 0)) (PreH10 : (output_pre <> 0)) (PreH11 : ((-128) <= Init)) (PreH12 : (Init <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ (1 <> 0) ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_4_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= batch_pre)) (PreH6 : (batch_pre <> 0)) (PreH7 : (0 < batch_pre)) (PreH8 : (batch_pre <= INT64_MAX)) (PreH9 : (input_pre <> 0)) (PreH10 : (output_pre <> 0)) (PreH11 : ((-128) <= Init)) (PreH12 : (Init <= 127)) ,
  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ (1 <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ ((-128) <= Init) ” 
  &&  “ (Init <= 127) ”
  &&  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_4 := xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_4_pure -> xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_4_aux.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_5_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= batch_pre)) (PreH6 : (batch_pre <> 0)) (PreH7 : (0 < batch_pre)) (PreH8 : (batch_pre <= INT64_MAX)) (PreH9 : (input_pre <> 0)) (PreH10 : (output_pre <> 0)) (PreH11 : ((-128) <= Init)) (PreH12 : (Init <= 127)) ,
  ((( &( "vlmax" ) )) # UInt64  |->_)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_5_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= batch_pre)) (PreH6 : (batch_pre <> 0)) (PreH7 : (0 < batch_pre)) (PreH8 : (batch_pre <= INT64_MAX)) (PreH9 : (input_pre <> 0)) (PreH10 : (output_pre <> 0)) (PreH11 : ((-128) <= Init)) (PreH12 : (Init <= 127)) ,
  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ ((-128) <= Init) ” 
  &&  “ (Init <= 127) ”
  &&  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_5 := xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_5_pure -> xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_5_aux.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_6_pure := 
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (PreH1 : (vsetvl_rel 128 batch_pre retval )) (PreH2 : (1 <= retval)) (PreH3 : (retval <= batch_pre)) (PreH4 : (output_pre <> 0)) (PreH5 : (input_pre <> 0)) (PreH6 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH7 : ((batch_pre % ( 1 ) ) = 0)) (PreH8 : (0 <= batch_pre)) (PreH9 : (batch_pre <> 0)) (PreH10 : (0 < batch_pre)) (PreH11 : (batch_pre <= INT64_MAX)) (PreH12 : (input_pre <> 0)) (PreH13 : (output_pre <> 0)) (PreH14 : ((-128) <= Init)) (PreH15 : (Init <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "vmin" ) ) )
  **  ((( &( "vlmax" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch_pre - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (retval <= 128) ”
) \/
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (PreH1 : ((batch_pre - retval ) <= UINT64_MAX)) (PreH2 : (retval <= UINT64_MAX)) (PreH3 : ((batch_pre - retval ) >= 0)) (PreH4 : (retval >= 0)) (PreH5 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH6 : ((retval % ( 1 ) ) = 0)) (PreH7 : (vsetvl_rel 128 batch_pre retval )) (PreH8 : (1 <= retval)) (PreH9 : (retval <= batch_pre)) (PreH10 : (output_pre <> 0)) (PreH11 : (input_pre <> 0)) (PreH12 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH13 : ((batch_pre % ( 1 ) ) = 0)) (PreH14 : (0 <= batch_pre)) (PreH15 : (batch_pre <> 0)) (PreH16 : (0 < batch_pre)) (PreH17 : (batch_pre <= INT64_MAX)) (PreH18 : (input_pre <> 0)) (PreH19 : (output_pre <> 0)) (PreH20 : ((-128) <= Init)) (PreH21 : (Init <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "vmin" ) ) )
  **  ((( &( "vlmax" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch_pre - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ (retval <= 128) ”
).

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_6_pure_split_goal_1 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (PreH1 : ((batch_pre - retval ) <= UINT64_MAX)) (PreH2 : (retval <= UINT64_MAX)) (PreH3 : ((batch_pre - retval ) >= 0)) (PreH4 : (retval >= 0)) (PreH5 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH6 : ((retval % ( 1 ) ) = 0)) (PreH7 : (vsetvl_rel 128 batch_pre retval )) (PreH8 : (1 <= retval)) (PreH9 : (retval <= batch_pre)) (PreH10 : (output_pre <> 0)) (PreH11 : (input_pre <> 0)) (PreH12 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH13 : ((batch_pre % ( 1 ) ) = 0)) (PreH14 : (0 <= batch_pre)) (PreH15 : (batch_pre <> 0)) (PreH16 : (0 < batch_pre)) (PreH17 : (batch_pre <= INT64_MAX)) (PreH18 : (input_pre <> 0)) (PreH19 : (output_pre <> 0)) (PreH20 : ((-128) <= Init)) (PreH21 : (Init <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "vmin" ) ) )
  **  ((( &( "vlmax" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch_pre - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ (retval <= 128) ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_6_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (PreH1 : (vsetvl_rel 128 batch_pre retval )) (PreH2 : (1 <= retval)) (PreH3 : (retval <= batch_pre)) (PreH4 : (output_pre <> 0)) (PreH5 : (input_pre <> 0)) (PreH6 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH7 : ((batch_pre % ( 1 ) ) = 0)) (PreH8 : (0 <= batch_pre)) (PreH9 : (batch_pre <> 0)) (PreH10 : (0 < batch_pre)) (PreH11 : (batch_pre <= INT64_MAX)) (PreH12 : (input_pre <> 0)) (PreH13 : (output_pre <> 0)) (PreH14 : ((-128) <= Init)) (PreH15 : (Init <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "vmin" ) ) )
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Init)
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (retval <= 128) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch_pre retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ ((-128) <= Init) ” 
  &&  “ (Init <= 127) ”
  &&  (CharArray.full input_pre batch_pre A )
  **  (CharArray.undef_full &(( &( "vmin" ) )->ₛ "s") 128 )
  **  ((output_pre) # Char  |-> Init)
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_6 := xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_6_pure -> xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_6_aux.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_7_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (PreH1 : (batch > 0)) (PreH2 : (k = (batch_pre - batch ))) (PreH3 : (0 <= batch)) (PreH4 : (batch <= batch_pre)) (PreH5 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH6 : (1 <= vlmax)) (PreH7 : (vlmax <= 128)) (PreH8 : (vlmax <= k)) (PreH9 : (vl_room 128 batch vlmax )) (PreH10 : ((Zlength (A)) = batch_pre)) (PreH11 : ((Zlength (V)) = 128)) (PreH12 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH13 : ((Zlength (T)) = (128 - retval ))) (PreH14 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH15 : ((retval % ( 1 ) ) = 0)) (PreH16 : (vsetvl_rel 128 batch_pre retval )) (PreH17 : (1 <= retval)) (PreH18 : (retval <= batch_pre)) (PreH19 : (output_pre <> 0)) (PreH20 : (input_pre <> 0)) (PreH21 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH22 : ((batch_pre % ( 1 ) ) = 0)) (PreH23 : (0 <= batch_pre)) (PreH24 : (batch_pre <> 0)) (PreH25 : (0 < batch_pre)) (PreH26 : (batch_pre <= INT64_MAX)) (PreH27 : (input_pre <> 0)) (PreH28 : (output_pre <> 0)) (PreH29 : ((-128) <= Init)) (PreH30 : (Init <= 127)) ,
  ((( &( "vl" ) )) # UInt64  |->_)
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 < batch) ” 
  &&  “ (batch <= INT64_MAX) ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_7_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (PreH1 : (batch > 0)) (PreH2 : (k = (batch_pre - batch ))) (PreH3 : (0 <= batch)) (PreH4 : (batch <= batch_pre)) (PreH5 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH6 : (1 <= vlmax)) (PreH7 : (vlmax <= 128)) (PreH8 : (vlmax <= k)) (PreH9 : (vl_room 128 batch vlmax )) (PreH10 : ((Zlength (A)) = batch_pre)) (PreH11 : ((Zlength (V)) = 128)) (PreH12 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH13 : ((Zlength (T)) = (128 - retval ))) (PreH14 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH15 : ((retval % ( 1 ) ) = 0)) (PreH16 : (vsetvl_rel 128 batch_pre retval )) (PreH17 : (1 <= retval)) (PreH18 : (retval <= batch_pre)) (PreH19 : (output_pre <> 0)) (PreH20 : (input_pre <> 0)) (PreH21 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH22 : ((batch_pre % ( 1 ) ) = 0)) (PreH23 : (0 <= batch_pre)) (PreH24 : (batch_pre <> 0)) (PreH25 : (0 < batch_pre)) (PreH26 : (batch_pre <= INT64_MAX)) (PreH27 : (input_pre <> 0)) (PreH28 : (output_pre <> 0)) (PreH29 : ((-128) <= Init)) (PreH30 : (Init <= 127)) ,
  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
|--
  “ (0 < batch) ” 
  &&  “ (batch <= INT64_MAX) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch > 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 128) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 128 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 128) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ ((Zlength (T)) = (128 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch_pre retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ ((-128) <= Init) ” 
  &&  “ (Init <= 127) ”
  &&  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_7 := xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_7_pure -> xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_7_aux.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_8_pure := 
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (PreH1 : (vsetvl_rel 128 batch retval )) (PreH2 : (1 <= retval)) (PreH3 : (retval <= batch)) (PreH4 : ((vlmax % ( 1 ) ) = 0)) (PreH5 : ((batch % ( 1 ) ) = 0)) (PreH6 : (0 <= 128)) (PreH7 : (0 <= k)) (PreH8 : (batch > 0)) (PreH9 : (k = (batch_pre - batch ))) (PreH10 : (0 <= batch)) (PreH11 : (batch <= batch_pre)) (PreH12 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH13 : (1 <= vlmax)) (PreH14 : (vlmax <= 128)) (PreH15 : (vlmax <= k)) (PreH16 : (vl_room 128 batch vlmax )) (PreH17 : ((Zlength (A)) = batch_pre)) (PreH18 : ((Zlength (V)) = 128)) (PreH19 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH20 : ((Zlength (T)) = (128 - retval_2 ))) (PreH21 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH22 : ((retval_2 % ( 1 ) ) = 0)) (PreH23 : (vsetvl_rel 128 batch_pre retval_2 )) (PreH24 : (1 <= retval_2)) (PreH25 : (retval_2 <= batch_pre)) (PreH26 : (output_pre <> 0)) (PreH27 : (input_pre <> 0)) (PreH28 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH29 : ((batch_pre % ( 1 ) ) = 0)) (PreH30 : (0 <= batch_pre)) (PreH31 : (batch_pre <> 0)) (PreH32 : (0 < batch_pre)) (PreH33 : (batch_pre <= INT64_MAX)) (PreH34 : (input_pre <> 0)) (PreH35 : (output_pre <> 0)) (PreH36 : ((-128) <= Init)) (PreH37 : (Init <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "vinput" ) ) )
  **  ((( &( "vl" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= batch) ” 
  &&  “ (retval <= 128) ”
) \/
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (PreH1 : (vlmax <= UINT64_MAX)) (PreH2 : ((batch - retval ) <= UINT64_MAX)) (PreH3 : (retval <= UINT64_MAX)) (PreH4 : (vlmax >= 0)) (PreH5 : ((batch - retval ) >= 0)) (PreH6 : (retval >= 0)) (PreH7 : (((batch - retval ) % ( 1 ) ) = 0)) (PreH8 : ((retval % ( 1 ) ) = 0)) (PreH9 : (vsetvl_rel 128 batch retval )) (PreH10 : (1 <= retval)) (PreH11 : (retval <= batch)) (PreH12 : ((vlmax % ( 1 ) ) = 0)) (PreH13 : ((batch % ( 1 ) ) = 0)) (PreH14 : (0 <= 128)) (PreH15 : (0 <= k)) (PreH16 : (batch > 0)) (PreH17 : (k = (batch_pre - batch ))) (PreH18 : (0 <= batch)) (PreH19 : (batch <= batch_pre)) (PreH20 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH21 : (1 <= vlmax)) (PreH22 : (vlmax <= 128)) (PreH23 : (vlmax <= k)) (PreH24 : (vl_room 128 batch vlmax )) (PreH25 : ((Zlength (A)) = batch_pre)) (PreH26 : ((Zlength (V)) = 128)) (PreH27 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH28 : ((Zlength (T)) = (128 - retval_2 ))) (PreH29 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH30 : ((retval_2 % ( 1 ) ) = 0)) (PreH31 : (vsetvl_rel 128 batch_pre retval_2 )) (PreH32 : (1 <= retval_2)) (PreH33 : (retval_2 <= batch_pre)) (PreH34 : (output_pre <> 0)) (PreH35 : (input_pre <> 0)) (PreH36 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH37 : ((batch_pre % ( 1 ) ) = 0)) (PreH38 : (0 <= batch_pre)) (PreH39 : (batch_pre <> 0)) (PreH40 : (0 < batch_pre)) (PreH41 : (batch_pre <= INT64_MAX)) (PreH42 : (input_pre <> 0)) (PreH43 : (output_pre <> 0)) (PreH44 : ((-128) <= Init)) (PreH45 : (Init <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "vinput" ) ) )
  **  ((( &( "vl" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (retval <= 128) ”
).

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_8_pure_split_goal_1 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (PreH1 : (vlmax <= UINT64_MAX)) (PreH2 : ((batch - retval ) <= UINT64_MAX)) (PreH3 : (retval <= UINT64_MAX)) (PreH4 : (vlmax >= 0)) (PreH5 : ((batch - retval ) >= 0)) (PreH6 : (retval >= 0)) (PreH7 : (((batch - retval ) % ( 1 ) ) = 0)) (PreH8 : ((retval % ( 1 ) ) = 0)) (PreH9 : (vsetvl_rel 128 batch retval )) (PreH10 : (1 <= retval)) (PreH11 : (retval <= batch)) (PreH12 : ((vlmax % ( 1 ) ) = 0)) (PreH13 : ((batch % ( 1 ) ) = 0)) (PreH14 : (0 <= 128)) (PreH15 : (0 <= k)) (PreH16 : (batch > 0)) (PreH17 : (k = (batch_pre - batch ))) (PreH18 : (0 <= batch)) (PreH19 : (batch <= batch_pre)) (PreH20 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH21 : (1 <= vlmax)) (PreH22 : (vlmax <= 128)) (PreH23 : (vlmax <= k)) (PreH24 : (vl_room 128 batch vlmax )) (PreH25 : ((Zlength (A)) = batch_pre)) (PreH26 : ((Zlength (V)) = 128)) (PreH27 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH28 : ((Zlength (T)) = (128 - retval_2 ))) (PreH29 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH30 : ((retval_2 % ( 1 ) ) = 0)) (PreH31 : (vsetvl_rel 128 batch_pre retval_2 )) (PreH32 : (1 <= retval_2)) (PreH33 : (retval_2 <= batch_pre)) (PreH34 : (output_pre <> 0)) (PreH35 : (input_pre <> 0)) (PreH36 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH37 : ((batch_pre % ( 1 ) ) = 0)) (PreH38 : (0 <= batch_pre)) (PreH39 : (batch_pre <> 0)) (PreH40 : (0 < batch_pre)) (PreH41 : (batch_pre <= INT64_MAX)) (PreH42 : (input_pre <> 0)) (PreH43 : (output_pre <> 0)) (PreH44 : ((-128) <= Init)) (PreH45 : (Init <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "vinput" ) ) )
  **  ((( &( "vl" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (retval <= 128) ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_8_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (PreH1 : (vsetvl_rel 128 batch retval )) (PreH2 : (1 <= retval)) (PreH3 : (retval <= batch)) (PreH4 : ((vlmax % ( 1 ) ) = 0)) (PreH5 : ((batch % ( 1 ) ) = 0)) (PreH6 : (0 <= 128)) (PreH7 : (0 <= k)) (PreH8 : (batch > 0)) (PreH9 : (k = (batch_pre - batch ))) (PreH10 : (0 <= batch)) (PreH11 : (batch <= batch_pre)) (PreH12 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH13 : (1 <= vlmax)) (PreH14 : (vlmax <= 128)) (PreH15 : (vlmax <= k)) (PreH16 : (vl_room 128 batch vlmax )) (PreH17 : ((Zlength (A)) = batch_pre)) (PreH18 : ((Zlength (V)) = 128)) (PreH19 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH20 : ((Zlength (T)) = (128 - retval_2 ))) (PreH21 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH22 : ((retval_2 % ( 1 ) ) = 0)) (PreH23 : (vsetvl_rel 128 batch_pre retval_2 )) (PreH24 : (1 <= retval_2)) (PreH25 : (retval_2 <= batch_pre)) (PreH26 : (output_pre <> 0)) (PreH27 : (input_pre <> 0)) (PreH28 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH29 : ((batch_pre % ( 1 ) ) = 0)) (PreH30 : (0 <= batch_pre)) (PreH31 : (batch_pre <> 0)) (PreH32 : (0 < batch_pre)) (PreH33 : (batch_pre <= INT64_MAX)) (PreH34 : (input_pre <> 0)) (PreH35 : (output_pre <> 0)) (PreH36 : ((-128) <= Init)) (PreH37 : (Init <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "vinput" ) ) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= batch) ” 
  &&  “ (retval <= 128) ” 
  &&  “ (((batch - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch > 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 128) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 128 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 128) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ ((Zlength (T)) = (128 - retval_2 )) ” 
  &&  “ (((batch_pre - retval_2 ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval_2 % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch_pre retval_2 ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 <= batch_pre) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ ((-128) <= Init) ” 
  &&  “ (Init <= 127) ”
  &&  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.undef_full &(( &( "vinput" ) )->ₛ "s") 128 )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_8 := xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_8_pure -> xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_8_aux.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_9_pure := 
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (128 - retval ))) (PreH2 : (((batch - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 128 batch retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch)) (PreH7 : ((vlmax % ( 1 ) ) = 0)) (PreH8 : ((batch % ( 1 ) ) = 0)) (PreH9 : (0 <= 128)) (PreH10 : (0 <= k)) (PreH11 : (batch > 0)) (PreH12 : (k = (batch_pre - batch ))) (PreH13 : (0 <= batch)) (PreH14 : (batch <= batch_pre)) (PreH15 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH16 : (1 <= vlmax)) (PreH17 : (vlmax <= 128)) (PreH18 : (vlmax <= k)) (PreH19 : (vl_room 128 batch vlmax )) (PreH20 : ((Zlength (A)) = batch_pre)) (PreH21 : ((Zlength (V)) = 128)) (PreH22 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH23 : ((Zlength (T)) = (128 - retval_2 ))) (PreH24 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH25 : ((retval_2 % ( 1 ) ) = 0)) (PreH26 : (vsetvl_rel 128 batch_pre retval_2 )) (PreH27 : (1 <= retval_2)) (PreH28 : (retval_2 <= batch_pre)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH32 : ((batch_pre % ( 1 ) ) = 0)) (PreH33 : (0 <= batch_pre)) (PreH34 : (batch_pre <> 0)) (PreH35 : (0 < batch_pre)) (PreH36 : (batch_pre <= INT64_MAX)) (PreH37 : (input_pre <> 0)) (PreH38 : (output_pre <> 0)) (PreH39 : ((-128) <= Init)) (PreH40 : (Init <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "qcpv_t1" ) ) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 128 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  ((( &( "vl" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> (input + (retval * sizeof(CHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (( &( "vmin" ) ) = ( &( "vmin" ) )) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= 128) ”
) \/
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (T_2: (@list Z)) (PreH1 : (vlmax <= UINT64_MAX)) (PreH2 : ((batch - retval ) <= UINT64_MAX)) (PreH3 : (retval <= UINT64_MAX)) (PreH4 : (vlmax >= 0)) (PreH5 : ((batch - retval ) >= 0)) (PreH6 : (retval >= 0)) (PreH7 : ((Zlength (T_2)) = (128 - retval ))) (PreH8 : (((batch - retval ) % ( 1 ) ) = 0)) (PreH9 : ((retval % ( 1 ) ) = 0)) (PreH10 : (vsetvl_rel 128 batch retval )) (PreH11 : (1 <= retval)) (PreH12 : (retval <= batch)) (PreH13 : ((vlmax % ( 1 ) ) = 0)) (PreH14 : ((batch % ( 1 ) ) = 0)) (PreH15 : (0 <= 128)) (PreH16 : (0 <= k)) (PreH17 : (batch > 0)) (PreH18 : (k = (batch_pre - batch ))) (PreH19 : (0 <= batch)) (PreH20 : (batch <= batch_pre)) (PreH21 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH22 : (1 <= vlmax)) (PreH23 : (vlmax <= 128)) (PreH24 : (vlmax <= k)) (PreH25 : (vl_room 128 batch vlmax )) (PreH26 : ((Zlength (A)) = batch_pre)) (PreH27 : ((Zlength (V)) = 128)) (PreH28 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH29 : ((Zlength (T)) = (128 - retval_2 ))) (PreH30 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH31 : ((retval_2 % ( 1 ) ) = 0)) (PreH32 : (vsetvl_rel 128 batch_pre retval_2 )) (PreH33 : (1 <= retval_2)) (PreH34 : (retval_2 <= batch_pre)) (PreH35 : (output_pre <> 0)) (PreH36 : (input_pre <> 0)) (PreH37 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH38 : ((batch_pre % ( 1 ) ) = 0)) (PreH39 : (0 <= batch_pre)) (PreH40 : (batch_pre <> 0)) (PreH41 : (0 < batch_pre)) (PreH42 : (batch_pre <= INT64_MAX)) (PreH43 : (input_pre <> 0)) (PreH44 : (output_pre <> 0)) (PreH45 : ((-128) <= Init)) (PreH46 : (Init <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "qcpv_t1" ) ) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 128 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  ((( &( "vl" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> (input + (retval * sizeof(CHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (retval <= 128) ”
).

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_9_pure_split_goal_1 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (T_2: (@list Z)) (PreH1 : (vlmax <= UINT64_MAX)) (PreH2 : ((batch - retval ) <= UINT64_MAX)) (PreH3 : (retval <= UINT64_MAX)) (PreH4 : (vlmax >= 0)) (PreH5 : ((batch - retval ) >= 0)) (PreH6 : (retval >= 0)) (PreH7 : ((Zlength (T_2)) = (128 - retval ))) (PreH8 : (((batch - retval ) % ( 1 ) ) = 0)) (PreH9 : ((retval % ( 1 ) ) = 0)) (PreH10 : (vsetvl_rel 128 batch retval )) (PreH11 : (1 <= retval)) (PreH12 : (retval <= batch)) (PreH13 : ((vlmax % ( 1 ) ) = 0)) (PreH14 : ((batch % ( 1 ) ) = 0)) (PreH15 : (0 <= 128)) (PreH16 : (0 <= k)) (PreH17 : (batch > 0)) (PreH18 : (k = (batch_pre - batch ))) (PreH19 : (0 <= batch)) (PreH20 : (batch <= batch_pre)) (PreH21 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH22 : (1 <= vlmax)) (PreH23 : (vlmax <= 128)) (PreH24 : (vlmax <= k)) (PreH25 : (vl_room 128 batch vlmax )) (PreH26 : ((Zlength (A)) = batch_pre)) (PreH27 : ((Zlength (V)) = 128)) (PreH28 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH29 : ((Zlength (T)) = (128 - retval_2 ))) (PreH30 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH31 : ((retval_2 % ( 1 ) ) = 0)) (PreH32 : (vsetvl_rel 128 batch_pre retval_2 )) (PreH33 : (1 <= retval_2)) (PreH34 : (retval_2 <= batch_pre)) (PreH35 : (output_pre <> 0)) (PreH36 : (input_pre <> 0)) (PreH37 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH38 : ((batch_pre % ( 1 ) ) = 0)) (PreH39 : (0 <= batch_pre)) (PreH40 : (batch_pre <> 0)) (PreH41 : (0 < batch_pre)) (PreH42 : (batch_pre <= INT64_MAX)) (PreH43 : (input_pre <> 0)) (PreH44 : (output_pre <> 0)) (PreH45 : ((-128) <= Init)) (PreH46 : (Init <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "qcpv_t1" ) ) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 128 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  ((( &( "vl" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> (input + (retval * sizeof(CHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (retval <= 128) ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_9_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (128 - retval ))) (PreH2 : (((batch - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 128 batch retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch)) (PreH7 : ((vlmax % ( 1 ) ) = 0)) (PreH8 : ((batch % ( 1 ) ) = 0)) (PreH9 : (0 <= 128)) (PreH10 : (0 <= k)) (PreH11 : (batch > 0)) (PreH12 : (k = (batch_pre - batch ))) (PreH13 : (0 <= batch)) (PreH14 : (batch <= batch_pre)) (PreH15 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH16 : (1 <= vlmax)) (PreH17 : (vlmax <= 128)) (PreH18 : (vlmax <= k)) (PreH19 : (vl_room 128 batch vlmax )) (PreH20 : ((Zlength (A)) = batch_pre)) (PreH21 : ((Zlength (V)) = 128)) (PreH22 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH23 : ((Zlength (T)) = (128 - retval_2 ))) (PreH24 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH25 : ((retval_2 % ( 1 ) ) = 0)) (PreH26 : (vsetvl_rel 128 batch_pre retval_2 )) (PreH27 : (1 <= retval_2)) (PreH28 : (retval_2 <= batch_pre)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH32 : ((batch_pre % ( 1 ) ) = 0)) (PreH33 : (0 <= batch_pre)) (PreH34 : (batch_pre <> 0)) (PreH35 : (0 < batch_pre)) (PreH36 : (batch_pre <= INT64_MAX)) (PreH37 : (input_pre <> 0)) (PreH38 : (output_pre <> 0)) (PreH39 : ((-128) <= Init)) (PreH40 : (Init <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "qcpv_t1" ) ) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 128 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
|--
  “ (( &( "vmin" ) ) = ( &( "vmin" ) )) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= 128) ” 
  &&  “ ((Zlength (T_2)) = (128 - retval )) ” 
  &&  “ (((batch - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch > 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 128) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 128 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 128) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ ((Zlength (T)) = (128 - retval_2 )) ” 
  &&  “ (((batch_pre - retval_2 ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval_2 % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch_pre retval_2 ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 <= batch_pre) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ ((-128) <= Init) ” 
  &&  “ (Init <= 127) ”
  &&  (CharArray.undef_full &(( &( "qcpv_t1" ) )->ₛ "s") 128 )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 128 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Init)
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_9 := xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_9_pure -> xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_9_aux.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_10 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH2 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH3 : ((retval_2 % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 128 batch retval_2 )) (PreH5 : (1 <= retval_2)) (PreH6 : (retval_2 <= batch)) (PreH7 : ((vlmax % ( 1 ) ) = 0)) (PreH8 : ((batch % ( 1 ) ) = 0)) (PreH9 : (0 <= 128)) (PreH10 : (0 <= k)) (PreH11 : (batch > 0)) (PreH12 : (k = (batch_pre - batch ))) (PreH13 : (0 <= batch)) (PreH14 : (batch <= batch_pre)) (PreH15 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH16 : (1 <= vlmax)) (PreH17 : (vlmax <= 128)) (PreH18 : (vlmax <= k)) (PreH19 : (vl_room 128 batch vlmax )) (PreH20 : ((Zlength (A)) = batch_pre)) (PreH21 : ((Zlength (V)) = 128)) (PreH22 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH23 : ((Zlength (T)) = (128 - retval ))) (PreH24 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH25 : ((retval % ( 1 ) ) = 0)) (PreH26 : (vsetvl_rel 128 batch_pre retval )) (PreH27 : (1 <= retval)) (PreH28 : (retval <= batch_pre)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH32 : ((batch_pre % ( 1 ) ) = 0)) (PreH33 : (0 <= batch_pre)) (PreH34 : (batch_pre <> 0)) (PreH35 : (0 < batch_pre)) (PreH36 : (batch_pre <= INT64_MAX)) (PreH37 : (input_pre <> 0)) (PreH38 : (output_pre <> 0)) (PreH39 : ((-128) <= Init)) (PreH40 : (Init <= 127)) ,
  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 128 (app ((sublist (0) (retval_2) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  (CharArray.full &(( &( "qcpv_t1" ) )->ₛ "s") 128 (vmin_tu_list (retval_2) (V) ((app ((sublist (0) (retval_2) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Init)
|--
  “ ((Zlength (T_2)) = (128 - retval_2 )) ” 
  &&  “ (((batch - retval_2 ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval_2 % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch retval_2 ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 <= batch) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch > 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 128) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 128 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 128) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ ((Zlength (T)) = (128 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch_pre retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ ((-128) <= Init) ” 
  &&  “ (Init <= 127) ”
  &&  (CharArray.full &(( &( "qcpv_t1" ) )->ₛ "s") 128 (vmin_tu_list (retval_2) (V) ((app ((sublist (0) (retval_2) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.undef_full &(( &( "vmin" ) )->ₛ "s") 128 )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 128 (app ((sublist (0) (retval_2) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Init)
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_11_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (PreH1 : (batch <= 0)) (PreH2 : (k = (batch_pre - batch ))) (PreH3 : (0 <= batch)) (PreH4 : (batch <= batch_pre)) (PreH5 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH6 : (1 <= vlmax)) (PreH7 : (vlmax <= 128)) (PreH8 : (vlmax <= k)) (PreH9 : (vl_room 128 batch vlmax )) (PreH10 : ((Zlength (A)) = batch_pre)) (PreH11 : ((Zlength (V)) = 128)) (PreH12 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH13 : ((Zlength (T)) = (128 - retval ))) (PreH14 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH15 : ((retval % ( 1 ) ) = 0)) (PreH16 : (vsetvl_rel 128 batch_pre retval )) (PreH17 : (1 <= retval)) (PreH18 : (retval <= batch_pre)) (PreH19 : (output_pre <> 0)) (PreH20 : (input_pre <> 0)) (PreH21 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH22 : ((batch_pre % ( 1 ) ) = 0)) (PreH23 : (0 <= batch_pre)) (PreH24 : (batch_pre <> 0)) (PreH25 : (0 < batch_pre)) (PreH26 : (batch_pre <= INT64_MAX)) (PreH27 : (input_pre <> 0)) (PreH28 : (output_pre <> 0)) (PreH29 : ((-128) <= Init)) (PreH30 : (Init <= 127)) ,
  (UndefStructPredvint8m1_t ( &( "min" ) ) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (1 = 1) ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_11_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (PreH1 : (batch <= 0)) (PreH2 : (k = (batch_pre - batch ))) (PreH3 : (0 <= batch)) (PreH4 : (batch <= batch_pre)) (PreH5 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH6 : (1 <= vlmax)) (PreH7 : (vlmax <= 128)) (PreH8 : (vlmax <= k)) (PreH9 : (vl_room 128 batch vlmax )) (PreH10 : ((Zlength (A)) = batch_pre)) (PreH11 : ((Zlength (V)) = 128)) (PreH12 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH13 : ((Zlength (T)) = (128 - retval ))) (PreH14 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH15 : ((retval % ( 1 ) ) = 0)) (PreH16 : (vsetvl_rel 128 batch_pre retval )) (PreH17 : (1 <= retval)) (PreH18 : (retval <= batch_pre)) (PreH19 : (output_pre <> 0)) (PreH20 : (input_pre <> 0)) (PreH21 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH22 : ((batch_pre % ( 1 ) ) = 0)) (PreH23 : (0 <= batch_pre)) (PreH24 : (batch_pre <> 0)) (PreH25 : (0 < batch_pre)) (PreH26 : (batch_pre <= INT64_MAX)) (PreH27 : (input_pre <> 0)) (PreH28 : (output_pre <> 0)) (PreH29 : ((-128) <= Init)) (PreH30 : (Init <= 127)) ,
  (UndefStructPredvint8m1_t ( &( "min" ) ) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
|--
  “ (1 = 1) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch <= 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 128) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 128 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 128) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ ((Zlength (T)) = (128 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch_pre retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ ((-128) <= Init) ” 
  &&  “ (Init <= 127) ”
  &&  ((output_pre) # Char  |-> Init)
  **  (CharArray.undef_full &(( &( "min" ) )->ₛ "s") 16 )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_11 := xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_11_pure -> xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_11_aux.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_12_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (16 - 1 ))) (PreH2 : ((vlmax % ( 1 ) ) = 0)) (PreH3 : ((batch % ( 1 ) ) = 0)) (PreH4 : (0 <= 128)) (PreH5 : (0 <= k)) (PreH6 : (batch <= 0)) (PreH7 : (k = (batch_pre - batch ))) (PreH8 : (0 <= batch)) (PreH9 : (batch <= batch_pre)) (PreH10 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH11 : (1 <= vlmax)) (PreH12 : (vlmax <= 128)) (PreH13 : (vlmax <= k)) (PreH14 : (vl_room 128 batch vlmax )) (PreH15 : ((Zlength (A)) = batch_pre)) (PreH16 : ((Zlength (V)) = 128)) (PreH17 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH18 : ((Zlength (T)) = (128 - retval ))) (PreH19 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH20 : ((retval % ( 1 ) ) = 0)) (PreH21 : (vsetvl_rel 128 batch_pre retval )) (PreH22 : (1 <= retval)) (PreH23 : (retval <= batch_pre)) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH27 : ((batch_pre % ( 1 ) ) = 0)) (PreH28 : (0 <= batch_pre)) (PreH29 : (batch_pre <> 0)) (PreH30 : (0 < batch_pre)) (PreH31 : (batch_pre <= INT64_MAX)) (PreH32 : (input_pre <> 0)) (PreH33 : (output_pre <> 0)) (PreH34 : ((-128) <= Init)) (PreH35 : (Init <= 127)) ,
  (UndefStructPredvint8m1_t ( &( "qcpv_t2" ) ) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 16 (cons (Init) (T_2)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 < vlmax) ” 
  &&  “ (vlmax <= 128) ”
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_12_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (16 - 1 ))) (PreH2 : ((vlmax % ( 1 ) ) = 0)) (PreH3 : ((batch % ( 1 ) ) = 0)) (PreH4 : (0 <= 128)) (PreH5 : (0 <= k)) (PreH6 : (batch <= 0)) (PreH7 : (k = (batch_pre - batch ))) (PreH8 : (0 <= batch)) (PreH9 : (batch <= batch_pre)) (PreH10 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH11 : (1 <= vlmax)) (PreH12 : (vlmax <= 128)) (PreH13 : (vlmax <= k)) (PreH14 : (vl_room 128 batch vlmax )) (PreH15 : ((Zlength (A)) = batch_pre)) (PreH16 : ((Zlength (V)) = 128)) (PreH17 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH18 : ((Zlength (T)) = (128 - retval ))) (PreH19 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH20 : ((retval % ( 1 ) ) = 0)) (PreH21 : (vsetvl_rel 128 batch_pre retval )) (PreH22 : (1 <= retval)) (PreH23 : (retval <= batch_pre)) (PreH24 : (output_pre <> 0)) (PreH25 : (input_pre <> 0)) (PreH26 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH27 : ((batch_pre % ( 1 ) ) = 0)) (PreH28 : (0 <= batch_pre)) (PreH29 : (batch_pre <> 0)) (PreH30 : (0 < batch_pre)) (PreH31 : (batch_pre <= INT64_MAX)) (PreH32 : (input_pre <> 0)) (PreH33 : (output_pre <> 0)) (PreH34 : ((-128) <= Init)) (PreH35 : (Init <= 127)) ,
  (UndefStructPredvint8m1_t ( &( "qcpv_t2" ) ) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 16 (cons (Init) (T_2)) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
|--
  “ (0 < vlmax) ” 
  &&  “ (vlmax <= 128) ” 
  &&  “ ((Zlength (T_2)) = (16 - 1 )) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch <= 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 128) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 128 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 128) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ ((Zlength (T)) = (128 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch_pre retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ ((-128) <= Init) ” 
  &&  “ (Init <= 127) ”
  &&  (CharArray.undef_full &(( &( "qcpv_t2" ) )->ₛ "s") 16 )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 16 (cons (Init) (T_2)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_12 := xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_12_pure -> xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_12_aux.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_13 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (PreH1 : ((Zlength (T_3)) = (16 - 1 ))) (PreH2 : ((Zlength (T_2)) = (16 - 1 ))) (PreH3 : ((vlmax % ( 1 ) ) = 0)) (PreH4 : ((batch % ( 1 ) ) = 0)) (PreH5 : (0 <= 128)) (PreH6 : (0 <= k)) (PreH7 : (batch <= 0)) (PreH8 : (k = (batch_pre - batch ))) (PreH9 : (0 <= batch)) (PreH10 : (batch <= batch_pre)) (PreH11 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH12 : (1 <= vlmax)) (PreH13 : (vlmax <= 128)) (PreH14 : (vlmax <= k)) (PreH15 : (vl_room 128 batch vlmax )) (PreH16 : ((Zlength (A)) = batch_pre)) (PreH17 : ((Zlength (V)) = 128)) (PreH18 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH19 : ((Zlength (T)) = (128 - retval ))) (PreH20 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH21 : ((retval % ( 1 ) ) = 0)) (PreH22 : (vsetvl_rel 128 batch_pre retval )) (PreH23 : (1 <= retval)) (PreH24 : (retval <= batch_pre)) (PreH25 : (output_pre <> 0)) (PreH26 : (input_pre <> 0)) (PreH27 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH28 : ((batch_pre % ( 1 ) ) = 0)) (PreH29 : (0 <= batch_pre)) (PreH30 : (batch_pre <> 0)) (PreH31 : (0 < batch_pre)) (PreH32 : (batch_pre <= INT64_MAX)) (PreH33 : (input_pre <> 0)) (PreH34 : (output_pre <> 0)) (PreH35 : ((-128) <= Init)) (PreH36 : (Init <= 127)) ,
  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 16 (cons (Init) (T_2)) )
  **  (CharArray.full &(( &( "qcpv_t2" ) )->ₛ "s") 16 (cons ((rmin_fold ((Znth (0) ((cons (Init) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_3)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
|--
  “ (0 <= 16) ” 
  &&  “ ((Zlength (T_3)) = (16 - 1 )) ” 
  &&  “ ((Zlength (T_2)) = (16 - 1 )) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch <= 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 128) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 128 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 128) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ ((Zlength (T)) = (128 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch_pre retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ ((-128) <= Init) ” 
  &&  “ (Init <= 127) ”
  &&  (CharArray.full &(( &( "qcpv_t2" ) )->ₛ "s") 16 (cons ((rmin_fold ((Znth (0) ((cons (Init) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_3)) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 16 (cons (Init) (T_2)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
.

Definition xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_14 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Init: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (retval_2: Z) (PreH1 : (retval_2 = (Znth (0) ((cons ((rmin_fold ((Znth (0) ((cons (Init) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_3))) (0)))) (PreH2 : (0 <= 16)) (PreH3 : ((Zlength (T_3)) = (16 - 1 ))) (PreH4 : ((Zlength (T_2)) = (16 - 1 ))) (PreH5 : ((vlmax % ( 1 ) ) = 0)) (PreH6 : ((batch % ( 1 ) ) = 0)) (PreH7 : (0 <= 128)) (PreH8 : (0 <= k)) (PreH9 : (batch <= 0)) (PreH10 : (k = (batch_pre - batch ))) (PreH11 : (0 <= batch)) (PreH12 : (batch <= batch_pre)) (PreH13 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH14 : (1 <= vlmax)) (PreH15 : (vlmax <= 128)) (PreH16 : (vlmax <= k)) (PreH17 : (vl_room 128 batch vlmax )) (PreH18 : ((Zlength (A)) = batch_pre)) (PreH19 : ((Zlength (V)) = 128)) (PreH20 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH21 : ((Zlength (T)) = (128 - retval ))) (PreH22 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH23 : ((retval % ( 1 ) ) = 0)) (PreH24 : (vsetvl_rel 128 batch_pre retval )) (PreH25 : (1 <= retval)) (PreH26 : (retval <= batch_pre)) (PreH27 : (output_pre <> 0)) (PreH28 : (input_pre <> 0)) (PreH29 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH30 : ((batch_pre % ( 1 ) ) = 0)) (PreH31 : (0 <= batch_pre)) (PreH32 : (batch_pre <> 0)) (PreH33 : (0 < batch_pre)) (PreH34 : (batch_pre <= INT64_MAX)) (PreH35 : (input_pre <> 0)) (PreH36 : (output_pre <> 0)) (PreH37 : ((-128) <= Init)) (PreH38 : (Init <= 127)) ,
  (CharArray.full &(( &( "qcpv_t2" ) )->ₛ "s") 16 (cons ((rmin_fold ((Znth (0) ((cons (Init) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_3)) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 16 (cons (Init) (T_2)) )
  **  ((output_pre) # Char  |-> Init)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
|--
  “ (retval_2 = (Znth (0) ((cons ((rmin_fold ((Znth (0) ((cons (Init) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_3))) (0))) ” 
  &&  “ (0 <= 16) ” 
  &&  “ ((Zlength (T_3)) = (16 - 1 )) ” 
  &&  “ ((Zlength (T_2)) = (16 - 1 )) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 128) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch <= 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 128) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 128 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 128) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ ((Zlength (T)) = (128 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch_pre retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(CHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ ((-128) <= Init) ” 
  &&  “ (Init <= 127) ”
  &&  (((output_pre + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.full &(( &( "qcpv_t2" ) )->ₛ "s") 16 (cons ((rmin_fold ((Znth (0) ((cons (Init) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_3)) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 128 V )
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 16 (cons (Init) (T_2)) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
.

Module Type VC_Correct.

Include rvv_char_Strategy_Correct.
Include mod1_Strategy_Correct.

Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_1 : xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_1.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_2 : xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_2.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_3 : xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_3.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_4 : xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_4.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_5 : xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_5.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_6 : xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_6.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_7 : xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_7.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_8 : xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_8.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_9 : xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_9.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_10 : xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_10.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_11 : xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_11.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_12 : xnn_s8_rmin_ukernel__rvv_u8v_safety_wit_12.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_entail_wit_1 : xnn_s8_rmin_ukernel__rvv_u8v_entail_wit_1.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_entail_wit_2 : xnn_s8_rmin_ukernel__rvv_u8v_entail_wit_2.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_return_wit_1 : xnn_s8_rmin_ukernel__rvv_u8v_return_wit_1.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_1_pure : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_1_pure.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_1 : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_1.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_2_pure : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_2_pure.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_2 : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_2.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_3_pure : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_3_pure.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_3 : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_3.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_4_pure : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_4_pure.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_4 : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_4.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_5_pure : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_5_pure.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_5 : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_5.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_6_pure : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_6_pure.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_6 : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_6.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_7_pure : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_7_pure.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_7 : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_7.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_8_pure : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_8_pure.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_8 : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_8.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_9_pure : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_9_pure.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_9 : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_9.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_10 : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_10.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_11_pure : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_11_pure.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_11 : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_11.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_12_pure : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_12_pure.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_12 : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_12.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_13 : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_13.
Axiom proof_of_xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_14 : xnn_s8_rmin_ukernel__rvv_u8v_partial_solve_wit_14.

End VC_Correct.
