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
Require Import VekRvv512.Model.
Local Open Scope sac.
From VekRvv Require Import rvv_char_strategy_goal.
From VekRvv Require Import rvv_char_strategy_proof.
From VekRvv Require Import mod1_strategy_goal.
From VekRvv Require Import mod1_strategy_proof.

(*----- Function xnn_s8_rminmax_ukernel__rvv_u8v -----*)

Definition xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_1 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (0 < batch_pre)) (PreH2 : (batch_pre <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (output_pre <> 0)) (PreH5 : ((-128) <= Imin)) (PreH6 : (Imin <= 127)) (PreH7 : ((-128) <= Imax)) (PreH8 : (Imax <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_2 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (batch_pre = 0)) (PreH2 : (0 < batch_pre)) (PreH3 : (batch_pre <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (output_pre <> 0)) (PreH6 : ((-128) <= Imin)) (PreH7 : (Imin <= 127)) (PreH8 : ((-128) <= Imax)) (PreH9 : (Imax <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ False ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_3 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : ((batch_pre % ( 1 ) ) = 0)) (PreH2 : (0 <= batch_pre)) (PreH3 : (batch_pre <> 0)) (PreH4 : (0 < batch_pre)) (PreH5 : (batch_pre <= INT64_MAX)) (PreH6 : (input_pre <> 0)) (PreH7 : (output_pre <> 0)) (PreH8 : ((-128) <= Imin)) (PreH9 : (Imin <= 127)) (PreH10 : ((-128) <= Imax)) (PreH11 : (Imax <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (sizeof(CHAR) <> 0) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_4 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : ((batch_pre % ( 1 ) ) = 0)) (PreH2 : (0 <= batch_pre)) (PreH3 : (batch_pre <> 0)) (PreH4 : (0 < batch_pre)) (PreH5 : (batch_pre <= INT64_MAX)) (PreH6 : (input_pre <> 0)) (PreH7 : (output_pre <> 0)) (PreH8 : ((-128) <= Imin)) (PreH9 : (Imin <= 127)) (PreH10 : ((-128) <= Imax)) (PreH11 : (Imax <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_5 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : ((batch_pre % ( sizeof(CHAR) ) ) <> 0)) (PreH2 : ((batch_pre % ( 1 ) ) = 0)) (PreH3 : (0 <= batch_pre)) (PreH4 : (batch_pre <> 0)) (PreH5 : (0 < batch_pre)) (PreH6 : (batch_pre <= INT64_MAX)) (PreH7 : (input_pre <> 0)) (PreH8 : (output_pre <> 0)) (PreH9 : ((-128) <= Imin)) (PreH10 : (Imin <= 127)) (PreH11 : ((-128) <= Imax)) (PreH12 : (Imax <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ False ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_6 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH2 : ((batch_pre % ( 1 ) ) = 0)) (PreH3 : (0 <= batch_pre)) (PreH4 : (batch_pre <> 0)) (PreH5 : (0 < batch_pre)) (PreH6 : (batch_pre <= INT64_MAX)) (PreH7 : (input_pre <> 0)) (PreH8 : (output_pre <> 0)) (PreH9 : ((-128) <= Imin)) (PreH10 : (Imin <= 127)) (PreH11 : ((-128) <= Imax)) (PreH12 : (Imax <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_7 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (input_pre = 0)) (PreH2 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH3 : ((batch_pre % ( 1 ) ) = 0)) (PreH4 : (0 <= batch_pre)) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= INT64_MAX)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : ((-128) <= Imin)) (PreH11 : (Imin <= 127)) (PreH12 : ((-128) <= Imax)) (PreH13 : (Imax <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ False ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_8 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (input_pre <> 0)) (PreH2 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH3 : ((batch_pre % ( 1 ) ) = 0)) (PreH4 : (0 <= batch_pre)) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= INT64_MAX)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : ((-128) <= Imin)) (PreH11 : (Imin <= 127)) (PreH12 : ((-128) <= Imax)) (PreH13 : (Imax <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_9 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (output_pre = 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= batch_pre)) (PreH6 : (batch_pre <> 0)) (PreH7 : (0 < batch_pre)) (PreH8 : (batch_pre <= INT64_MAX)) (PreH9 : (input_pre <> 0)) (PreH10 : (output_pre <> 0)) (PreH11 : ((-128) <= Imin)) (PreH12 : (Imin <= 127)) (PreH13 : ((-128) <= Imax)) (PreH14 : (Imax <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ False ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_10 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (PreH1 : (k = (batch_pre - batch ))) (PreH2 : (0 <= batch)) (PreH3 : (batch <= batch_pre)) (PreH4 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH5 : (1 <= vlmax)) (PreH6 : (vlmax <= 512)) (PreH7 : (vlmax <= k)) (PreH8 : (vl_room 512 batch vlmax )) (PreH9 : ((Zlength (A)) = batch_pre)) (PreH10 : ((Zlength (V)) = 512)) (PreH11 : ((Zlength (W)) = 512)) (PreH12 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH13 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH14 : ((Zlength (T)) = (512 - retval ))) (PreH15 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH16 : ((retval % ( 1 ) ) = 0)) (PreH17 : (vsetvl_rel 512 batch_pre retval )) (PreH18 : (1 <= retval)) (PreH19 : (retval <= batch_pre)) (PreH20 : (output_pre <> 0)) (PreH21 : (input_pre <> 0)) (PreH22 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH23 : ((batch_pre % ( 1 ) ) = 0)) (PreH24 : (0 <= batch_pre)) (PreH25 : (batch_pre <> 0)) (PreH26 : (0 < batch_pre)) (PreH27 : (batch_pre <= INT64_MAX)) (PreH28 : (input_pre <> 0)) (PreH29 : (output_pre <> 0)) (PreH30 : ((-128) <= Imin)) (PreH31 : (Imin <= 127)) (PreH32 : ((-128) <= Imax)) (PreH33 : (Imax <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_11 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (PreH1 : (batch <= 0)) (PreH2 : (k = (batch_pre - batch ))) (PreH3 : (0 <= batch)) (PreH4 : (batch <= batch_pre)) (PreH5 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH6 : (1 <= vlmax)) (PreH7 : (vlmax <= 512)) (PreH8 : (vlmax <= k)) (PreH9 : (vl_room 512 batch vlmax )) (PreH10 : ((Zlength (A)) = batch_pre)) (PreH11 : ((Zlength (V)) = 512)) (PreH12 : ((Zlength (W)) = 512)) (PreH13 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH14 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH15 : ((Zlength (T)) = (512 - retval ))) (PreH16 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH17 : ((retval % ( 1 ) ) = 0)) (PreH18 : (vsetvl_rel 512 batch_pre retval )) (PreH19 : (1 <= retval)) (PreH20 : (retval <= batch_pre)) (PreH21 : (output_pre <> 0)) (PreH22 : (input_pre <> 0)) (PreH23 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH24 : ((batch_pre % ( 1 ) ) = 0)) (PreH25 : (0 <= batch_pre)) (PreH26 : (batch_pre <> 0)) (PreH27 : (0 < batch_pre)) (PreH28 : (batch_pre <= INT64_MAX)) (PreH29 : (input_pre <> 0)) (PreH30 : (output_pre <> 0)) (PreH31 : ((-128) <= Imin)) (PreH32 : (Imin <= 127)) (PreH33 : ((-128) <= Imax)) (PreH34 : (Imax <= 127)) ,
  (UndefStructPredvint8m1_t ( &( "min" ) ) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_12 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (64 - 1 ))) (PreH2 : ((vlmax % ( 1 ) ) = 0)) (PreH3 : ((batch % ( 1 ) ) = 0)) (PreH4 : (0 <= 512)) (PreH5 : (0 <= k)) (PreH6 : (batch <= 0)) (PreH7 : (k = (batch_pre - batch ))) (PreH8 : (0 <= batch)) (PreH9 : (batch <= batch_pre)) (PreH10 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH11 : (1 <= vlmax)) (PreH12 : (vlmax <= 512)) (PreH13 : (vlmax <= k)) (PreH14 : (vl_room 512 batch vlmax )) (PreH15 : ((Zlength (A)) = batch_pre)) (PreH16 : ((Zlength (V)) = 512)) (PreH17 : ((Zlength (W)) = 512)) (PreH18 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH19 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH20 : ((Zlength (T)) = (512 - retval ))) (PreH21 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH22 : ((retval % ( 1 ) ) = 0)) (PreH23 : (vsetvl_rel 512 batch_pre retval )) (PreH24 : (1 <= retval)) (PreH25 : (retval <= batch_pre)) (PreH26 : (output_pre <> 0)) (PreH27 : (input_pre <> 0)) (PreH28 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH29 : ((batch_pre % ( 1 ) ) = 0)) (PreH30 : (0 <= batch_pre)) (PreH31 : (batch_pre <> 0)) (PreH32 : (0 < batch_pre)) (PreH33 : (batch_pre <= INT64_MAX)) (PreH34 : (input_pre <> 0)) (PreH35 : (output_pre <> 0)) (PreH36 : ((-128) <= Imin)) (PreH37 : (Imin <= 127)) (PreH38 : ((-128) <= Imax)) (PreH39 : (Imax <= 127)) ,
  (UndefStructPredvint8m1_t ( &( "max" ) ) )
  **  ((output_pre) # Char  |-> Imin)
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 64 (cons (Imin) (T_2)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_13 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (64 - 1 ))) (PreH2 : ((vlmax % ( 1 ) ) = 0)) (PreH3 : ((batch % ( 1 ) ) = 0)) (PreH4 : (0 <= 512)) (PreH5 : (0 <= k)) (PreH6 : (batch <= 0)) (PreH7 : (k = (batch_pre - batch ))) (PreH8 : (0 <= batch)) (PreH9 : (batch <= batch_pre)) (PreH10 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH11 : (1 <= vlmax)) (PreH12 : (vlmax <= 512)) (PreH13 : (vlmax <= k)) (PreH14 : (vl_room 512 batch vlmax )) (PreH15 : ((Zlength (A)) = batch_pre)) (PreH16 : ((Zlength (V)) = 512)) (PreH17 : ((Zlength (W)) = 512)) (PreH18 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH19 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH20 : ((Zlength (T)) = (512 - retval ))) (PreH21 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH22 : ((retval % ( 1 ) ) = 0)) (PreH23 : (vsetvl_rel 512 batch_pre retval )) (PreH24 : (1 <= retval)) (PreH25 : (retval <= batch_pre)) (PreH26 : (output_pre <> 0)) (PreH27 : (input_pre <> 0)) (PreH28 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH29 : ((batch_pre % ( 1 ) ) = 0)) (PreH30 : (0 <= batch_pre)) (PreH31 : (batch_pre <> 0)) (PreH32 : (0 < batch_pre)) (PreH33 : (batch_pre <= INT64_MAX)) (PreH34 : (input_pre <> 0)) (PreH35 : (output_pre <> 0)) (PreH36 : ((-128) <= Imin)) (PreH37 : (Imin <= 127)) (PreH38 : ((-128) <= Imax)) (PreH39 : (Imax <= 127)) ,
  (UndefStructPredvint8m1_t ( &( "max" ) ) )
  **  ((output_pre) # Char  |-> Imin)
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 64 (cons (Imin) (T_2)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_14 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (T_4: (@list Z)) (PreH1 : ((Zlength (T_4)) = (64 - 1 ))) (PreH2 : ((Zlength (T_3)) = (64 - 1 ))) (PreH3 : (0 <= 64)) (PreH4 : ((Zlength (T_2)) = (64 - 1 ))) (PreH5 : ((vlmax % ( 1 ) ) = 0)) (PreH6 : ((batch % ( 1 ) ) = 0)) (PreH7 : (0 <= 512)) (PreH8 : (0 <= k)) (PreH9 : (batch <= 0)) (PreH10 : (k = (batch_pre - batch ))) (PreH11 : (0 <= batch)) (PreH12 : (batch <= batch_pre)) (PreH13 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH14 : (1 <= vlmax)) (PreH15 : (vlmax <= 512)) (PreH16 : (vlmax <= k)) (PreH17 : (vl_room 512 batch vlmax )) (PreH18 : ((Zlength (A)) = batch_pre)) (PreH19 : ((Zlength (V)) = 512)) (PreH20 : ((Zlength (W)) = 512)) (PreH21 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH22 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH23 : ((Zlength (T)) = (512 - retval ))) (PreH24 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH25 : ((retval % ( 1 ) ) = 0)) (PreH26 : (vsetvl_rel 512 batch_pre retval )) (PreH27 : (1 <= retval)) (PreH28 : (retval <= batch_pre)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH32 : ((batch_pre % ( 1 ) ) = 0)) (PreH33 : (0 <= batch_pre)) (PreH34 : (batch_pre <> 0)) (PreH35 : (0 < batch_pre)) (PreH36 : (batch_pre <= INT64_MAX)) (PreH37 : (input_pre <> 0)) (PreH38 : (output_pre <> 0)) (PreH39 : ((-128) <= Imin)) (PreH40 : (Imin <= 127)) (PreH41 : ((-128) <= Imax)) (PreH42 : (Imax <= 127)) ,
  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 64 (cons (Imin) (T_2)) )
  **  (CharArray.full &(( &( "qcpv_t3" ) )->ₛ "s") 64 (cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4)) )
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "max" ) )->ₛ "s") 64 (cons (Imax) (T_3)) )
  **  ((output_pre) # Char  |-> Imin)
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_15 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (T_4: (@list Z)) (retval_2: Z) (T_5: (@list Z)) (PreH1 : ((Zlength (T_5)) = (64 - 1 ))) (PreH2 : (retval_2 = (Znth (0) ((cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4))) (0)))) (PreH3 : ((Zlength (T_4)) = (64 - 1 ))) (PreH4 : ((Zlength (T_3)) = (64 - 1 ))) (PreH5 : (0 <= 64)) (PreH6 : ((Zlength (T_2)) = (64 - 1 ))) (PreH7 : ((vlmax % ( 1 ) ) = 0)) (PreH8 : ((batch % ( 1 ) ) = 0)) (PreH9 : (0 <= 512)) (PreH10 : (0 <= k)) (PreH11 : (batch <= 0)) (PreH12 : (k = (batch_pre - batch ))) (PreH13 : (0 <= batch)) (PreH14 : (batch <= batch_pre)) (PreH15 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH16 : (1 <= vlmax)) (PreH17 : (vlmax <= 512)) (PreH18 : (vlmax <= k)) (PreH19 : (vl_room 512 batch vlmax )) (PreH20 : ((Zlength (A)) = batch_pre)) (PreH21 : ((Zlength (V)) = 512)) (PreH22 : ((Zlength (W)) = 512)) (PreH23 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH24 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH25 : ((Zlength (T)) = (512 - retval ))) (PreH26 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH27 : ((retval % ( 1 ) ) = 0)) (PreH28 : (vsetvl_rel 512 batch_pre retval )) (PreH29 : (1 <= retval)) (PreH30 : (retval <= batch_pre)) (PreH31 : (output_pre <> 0)) (PreH32 : (input_pre <> 0)) (PreH33 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH34 : ((batch_pre % ( 1 ) ) = 0)) (PreH35 : (0 <= batch_pre)) (PreH36 : (batch_pre <> 0)) (PreH37 : (0 < batch_pre)) (PreH38 : (batch_pre <= INT64_MAX)) (PreH39 : (input_pre <> 0)) (PreH40 : (output_pre <> 0)) (PreH41 : ((-128) <= Imin)) (PreH42 : (Imin <= 127)) (PreH43 : ((-128) <= Imax)) (PreH44 : (Imax <= 127)) ,
  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  (CharArray.full &(( &( "max" ) )->ₛ "s") 64 (cons (Imax) (T_3)) )
  **  (CharArray.full &(( &( "qcpv_t4" ) )->ₛ "s") 64 (cons ((rmax_fold ((Znth (0) ((cons (Imax) (T_3))) (0))) ((sublist (0) (vlmax) (W))))) (T_5)) )
  **  (((output_pre + (0 * sizeof(CHAR)))) # Char  |-> retval_2)
  **  (CharArray.full &(( &( "qcpv_t3" ) )->ₛ "s") 64 (cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4)) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 64 (cons (Imin) (T_2)) )
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_entail_wit_1 := 
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (512 - retval ))) (PreH2 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 512 batch_pre retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch_pre)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH10 : ((batch_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= batch_pre)) (PreH12 : (batch_pre <> 0)) (PreH13 : (0 < batch_pre)) (PreH14 : (batch_pre <= INT64_MAX)) (PreH15 : (input_pre <> 0)) (PreH16 : (output_pre <> 0)) (PreH17 : ((-128) <= Imin)) (PreH18 : (Imin <= 127)) (PreH19 : ((-128) <= Imax)) (PreH20 : (Imax <= 127)) ,
  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 (app ((sublist (0) (retval) (A))) (T)) )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 (app ((sublist (0) (retval) (A))) (T)) )
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  EX (W: (@list Z))  (V: (@list Z))  (k: Z) ,
  “ (k = (batch_pre - (batch_pre - retval ) )) ” 
  &&  “ (0 <= (batch_pre - retval )) ” 
  &&  “ ((batch_pre - retval ) <= batch_pre) ” 
  &&  “ ((input_pre + (retval * sizeof(CHAR))) = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= 512) ” 
  &&  “ (retval <= k) ” 
  &&  “ (vl_room 512 (batch_pre - retval ) retval ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 512) ” 
  &&  “ ((Zlength (W)) = 512) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) retval V ) ” 
  &&  “ (mx_inv (sublist (0) (k) (A)) retval W ) ” 
  &&  “ ((Zlength (T)) = (512 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch_pre retval ) ” 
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full (input_pre + (retval * sizeof(CHAR))) (batch_pre - retval ) (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
) \/
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (512 - retval ))) (PreH2 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 512 batch_pre retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch_pre)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH10 : ((batch_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= batch_pre)) (PreH12 : (batch_pre <> 0)) (PreH13 : (0 < batch_pre)) (PreH14 : (batch_pre <= INT64_MAX)) (PreH15 : (input_pre <> 0)) (PreH16 : (output_pre <> 0)) (PreH17 : ((-128) <= Imin)) (PreH18 : (Imin <= 127)) (PreH19 : ((-128) <= Imax)) (PreH20 : (Imax <= 127)) ,
  TT && emp 
|--
  “ (mx_inv (sublist (0) ((batch_pre - (batch_pre - retval ) )) (A)) retval (app ((sublist (0) (retval) (A))) (T)) ) ” 
  &&  “ (mn_inv (sublist (0) ((batch_pre - (batch_pre - retval ) )) (A)) retval (app ((sublist (0) (retval) (A))) (T)) ) ” 
  &&  “ ((Zlength ((app ((sublist (0) (retval) (A))) (T)))) = 512) ” 
  &&  “ ((Zlength ((app ((sublist (0) (retval) (A))) (T)))) = 512) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ (vl_room 512 (batch_pre - retval ) retval ) ” 
  &&  “ (retval <= 512) ”
  &&  emp
).

Definition xnn_s8_rminmax_ukernel__rvv_u8v_entail_wit_1_split_goal_1 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (512 - retval ))) (PreH2 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 512 batch_pre retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch_pre)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH10 : ((batch_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= batch_pre)) (PreH12 : (batch_pre <> 0)) (PreH13 : (0 < batch_pre)) (PreH14 : (batch_pre <= INT64_MAX)) (PreH15 : (input_pre <> 0)) (PreH16 : (output_pre <> 0)) (PreH17 : ((-128) <= Imin)) (PreH18 : (Imin <= 127)) (PreH19 : ((-128) <= Imax)) (PreH20 : (Imax <= 127)) ,
  (mx_inv (sublist (0) ((batch_pre - (batch_pre - retval ) )) (A)) retval (app ((sublist (0) (retval) (A))) (T)) )
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_entail_wit_1_split_goal_2 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (512 - retval ))) (PreH2 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 512 batch_pre retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch_pre)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH10 : ((batch_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= batch_pre)) (PreH12 : (batch_pre <> 0)) (PreH13 : (0 < batch_pre)) (PreH14 : (batch_pre <= INT64_MAX)) (PreH15 : (input_pre <> 0)) (PreH16 : (output_pre <> 0)) (PreH17 : ((-128) <= Imin)) (PreH18 : (Imin <= 127)) (PreH19 : ((-128) <= Imax)) (PreH20 : (Imax <= 127)) ,
  (mn_inv (sublist (0) ((batch_pre - (batch_pre - retval ) )) (A)) retval (app ((sublist (0) (retval) (A))) (T)) )
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_entail_wit_1_split_goal_3 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (512 - retval ))) (PreH2 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 512 batch_pre retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch_pre)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH10 : ((batch_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= batch_pre)) (PreH12 : (batch_pre <> 0)) (PreH13 : (0 < batch_pre)) (PreH14 : (batch_pre <= INT64_MAX)) (PreH15 : (input_pre <> 0)) (PreH16 : (output_pre <> 0)) (PreH17 : ((-128) <= Imin)) (PreH18 : (Imin <= 127)) (PreH19 : ((-128) <= Imax)) (PreH20 : (Imax <= 127)) ,
  ((Zlength ((app ((sublist (0) (retval) (A))) (T)))) = 512)
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_entail_wit_1_split_goal_4 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (512 - retval ))) (PreH2 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 512 batch_pre retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch_pre)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH10 : ((batch_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= batch_pre)) (PreH12 : (batch_pre <> 0)) (PreH13 : (0 < batch_pre)) (PreH14 : (batch_pre <= INT64_MAX)) (PreH15 : (input_pre <> 0)) (PreH16 : (output_pre <> 0)) (PreH17 : ((-128) <= Imin)) (PreH18 : (Imin <= 127)) (PreH19 : ((-128) <= Imax)) (PreH20 : (Imax <= 127)) ,
  ((Zlength ((app ((sublist (0) (retval) (A))) (T)))) = 512)
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_entail_wit_1_split_goal_5 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (512 - retval ))) (PreH2 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 512 batch_pre retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch_pre)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH10 : ((batch_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= batch_pre)) (PreH12 : (batch_pre <> 0)) (PreH13 : (0 < batch_pre)) (PreH14 : (batch_pre <= INT64_MAX)) (PreH15 : (input_pre <> 0)) (PreH16 : (output_pre <> 0)) (PreH17 : ((-128) <= Imin)) (PreH18 : (Imin <= 127)) (PreH19 : ((-128) <= Imax)) (PreH20 : (Imax <= 127)) ,
  ((Zlength (A)) = batch_pre)
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_entail_wit_1_split_goal_6 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (512 - retval ))) (PreH2 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 512 batch_pre retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch_pre)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH10 : ((batch_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= batch_pre)) (PreH12 : (batch_pre <> 0)) (PreH13 : (0 < batch_pre)) (PreH14 : (batch_pre <= INT64_MAX)) (PreH15 : (input_pre <> 0)) (PreH16 : (output_pre <> 0)) (PreH17 : ((-128) <= Imin)) (PreH18 : (Imin <= 127)) (PreH19 : ((-128) <= Imax)) (PreH20 : (Imax <= 127)) ,
  (vl_room 512 (batch_pre - retval ) retval )
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_entail_wit_1_split_goal_7 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (512 - retval ))) (PreH2 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 512 batch_pre retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch_pre)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH10 : ((batch_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= batch_pre)) (PreH12 : (batch_pre <> 0)) (PreH13 : (0 < batch_pre)) (PreH14 : (batch_pre <= INT64_MAX)) (PreH15 : (input_pre <> 0)) (PreH16 : (output_pre <> 0)) (PreH17 : ((-128) <= Imin)) (PreH18 : (Imin <= 127)) (PreH19 : ((-128) <= Imax)) (PreH20 : (Imax <= 127)) ,
  (retval <= 512)
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_entail_wit_2 := 
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W_2: (@list Z)) (V_2: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (512 - retval_2 ))) (PreH2 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH3 : ((retval_2 % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 512 batch retval_2 )) (PreH5 : (1 <= retval_2)) (PreH6 : (retval_2 <= batch)) (PreH7 : ((vlmax % ( 1 ) ) = 0)) (PreH8 : ((batch % ( 1 ) ) = 0)) (PreH9 : (0 <= 512)) (PreH10 : (0 <= k_2)) (PreH11 : (batch > 0)) (PreH12 : (k_2 = (batch_pre - batch ))) (PreH13 : (0 <= batch)) (PreH14 : (batch <= batch_pre)) (PreH15 : (input = (input_pre + (k_2 * sizeof(CHAR))))) (PreH16 : (1 <= vlmax)) (PreH17 : (vlmax <= 512)) (PreH18 : (vlmax <= k_2)) (PreH19 : (vl_room 512 batch vlmax )) (PreH20 : ((Zlength (A)) = batch_pre)) (PreH21 : ((Zlength (V_2)) = 512)) (PreH22 : ((Zlength (W_2)) = 512)) (PreH23 : (mn_inv (sublist (0) (k_2) (A)) vlmax V_2 )) (PreH24 : (mx_inv (sublist (0) (k_2) (A)) vlmax W_2 )) (PreH25 : ((Zlength (T)) = (512 - retval ))) (PreH26 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH27 : ((retval % ( 1 ) ) = 0)) (PreH28 : (vsetvl_rel 512 batch_pre retval )) (PreH29 : (1 <= retval)) (PreH30 : (retval <= batch_pre)) (PreH31 : (output_pre <> 0)) (PreH32 : (input_pre <> 0)) (PreH33 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH34 : ((batch_pre % ( 1 ) ) = 0)) (PreH35 : (0 <= batch_pre)) (PreH36 : (batch_pre <> 0)) (PreH37 : (0 < batch_pre)) (PreH38 : (batch_pre <= INT64_MAX)) (PreH39 : (input_pre <> 0)) (PreH40 : (output_pre <> 0)) (PreH41 : ((-128) <= Imin)) (PreH42 : (Imin <= 127)) (PreH43 : ((-128) <= Imax)) (PreH44 : (Imax <= 127)) ,
  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 (vmax_tu_list (retval_2) (W_2) ((app ((sublist (0) (retval_2) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 (vmin_tu_list (retval_2) (V_2) ((app ((sublist (0) (retval_2) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.full input_pre k_2 (sublist (0) (k_2) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  EX (W: (@list Z))  (V: (@list Z))  (k: Z) ,
  “ (k = (batch_pre - (batch - retval_2 ) )) ” 
  &&  “ (0 <= (batch - retval_2 )) ” 
  &&  “ ((batch - retval_2 ) <= batch_pre) ” 
  &&  “ ((input + (retval_2 * sizeof(CHAR))) = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 512) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 512 (batch - retval_2 ) vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 512) ” 
  &&  “ ((Zlength (W)) = 512) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ (mx_inv (sublist (0) (k) (A)) vlmax W ) ” 
  &&  “ ((Zlength (T)) = (512 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch_pre retval ) ” 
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full (input + (retval_2 * sizeof(CHAR))) (batch - retval_2 ) (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
) \/
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W_2: (@list Z)) (V_2: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : (0 <= (batch - (batch - retval_2 ) ))) (PreH2 : ((Zlength (T_2)) = (512 - retval_2 ))) (PreH3 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH4 : ((retval_2 % ( 1 ) ) = 0)) (PreH5 : (vsetvl_rel 512 batch retval_2 )) (PreH6 : (1 <= retval_2)) (PreH7 : (retval_2 <= batch)) (PreH8 : ((vlmax % ( 1 ) ) = 0)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= 512)) (PreH11 : (0 <= k_2)) (PreH12 : (batch > 0)) (PreH13 : (k_2 = (batch_pre - batch ))) (PreH14 : (0 <= batch)) (PreH15 : (batch <= batch_pre)) (PreH16 : (input = (input_pre + (k_2 * sizeof(CHAR))))) (PreH17 : (1 <= vlmax)) (PreH18 : (vlmax <= 512)) (PreH19 : (vlmax <= k_2)) (PreH20 : (vl_room 512 batch vlmax )) (PreH21 : ((Zlength (A)) = batch_pre)) (PreH22 : ((Zlength (V_2)) = 512)) (PreH23 : ((Zlength (W_2)) = 512)) (PreH24 : (mn_inv (sublist (0) (k_2) (A)) vlmax V_2 )) (PreH25 : (mx_inv (sublist (0) (k_2) (A)) vlmax W_2 )) (PreH26 : ((Zlength (T)) = (512 - retval ))) (PreH27 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH28 : ((retval % ( 1 ) ) = 0)) (PreH29 : (vsetvl_rel 512 batch_pre retval )) (PreH30 : (1 <= retval)) (PreH31 : (retval <= batch_pre)) (PreH32 : (output_pre <> 0)) (PreH33 : (input_pre <> 0)) (PreH34 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH35 : ((batch_pre % ( 1 ) ) = 0)) (PreH36 : (0 <= batch_pre)) (PreH37 : (batch_pre <> 0)) (PreH38 : (0 < batch_pre)) (PreH39 : (batch_pre <= INT64_MAX)) (PreH40 : (input_pre <> 0)) (PreH41 : (output_pre <> 0)) (PreH42 : ((-128) <= Imin)) (PreH43 : (Imin <= 127)) (PreH44 : ((-128) <= Imax)) (PreH45 : (Imax <= 127)) ,
  TT && emp 
|--
  “ (mx_inv (sublist (0) ((batch_pre - (batch - retval_2 ) )) (A)) vlmax (vmax_tu_list (retval_2) (W_2) ((app ((sublist (0) (retval_2) ((sublist ((batch_pre - batch )) (batch_pre) (A))))) (T_2)))) ) ” 
  &&  “ (mn_inv (sublist (0) ((batch_pre - (batch - retval_2 ) )) (A)) vlmax (vmin_tu_list (retval_2) (V_2) ((app ((sublist (0) (retval_2) ((sublist ((batch_pre - batch )) (batch_pre) (A))))) (T_2)))) ) ” 
  &&  “ ((Zlength ((vmax_tu_list (retval_2) (W_2) ((app ((sublist (0) (retval_2) ((sublist ((batch_pre - batch )) (batch_pre) (A))))) (T_2)))))) = 512) ” 
  &&  “ ((Zlength ((vmin_tu_list (retval_2) (V_2) ((app ((sublist (0) (retval_2) ((sublist ((batch_pre - batch )) (batch_pre) (A))))) (T_2)))))) = 512) ” 
  &&  “ (vl_room 512 (batch - retval_2 ) vlmax ) ” 
  &&  “ ((sublist ((batch - (batch - retval_2 ) )) (batch) ((sublist ((batch_pre - batch )) (batch_pre) (A)))) = (sublist ((batch_pre - (batch - retval_2 ) )) (batch_pre) (A))) ” 
  &&  “ ((app ((sublist (0) ((batch_pre - batch )) (A))) ((sublist (0) ((batch - (batch - retval_2 ) )) ((sublist ((batch_pre - batch )) (batch_pre) (A)))))) = (sublist (0) ((batch_pre - (batch - retval_2 ) )) (A))) ”
  &&  emp
).

Definition xnn_s8_rminmax_ukernel__rvv_u8v_entail_wit_2_split_goal_1 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W_2: (@list Z)) (V_2: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : (0 <= (batch - (batch - retval_2 ) ))) (PreH2 : ((Zlength (T_2)) = (512 - retval_2 ))) (PreH3 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH4 : ((retval_2 % ( 1 ) ) = 0)) (PreH5 : (vsetvl_rel 512 batch retval_2 )) (PreH6 : (1 <= retval_2)) (PreH7 : (retval_2 <= batch)) (PreH8 : ((vlmax % ( 1 ) ) = 0)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= 512)) (PreH11 : (0 <= k_2)) (PreH12 : (batch > 0)) (PreH13 : (k_2 = (batch_pre - batch ))) (PreH14 : (0 <= batch)) (PreH15 : (batch <= batch_pre)) (PreH16 : (input = (input_pre + (k_2 * sizeof(CHAR))))) (PreH17 : (1 <= vlmax)) (PreH18 : (vlmax <= 512)) (PreH19 : (vlmax <= k_2)) (PreH20 : (vl_room 512 batch vlmax )) (PreH21 : ((Zlength (A)) = batch_pre)) (PreH22 : ((Zlength (V_2)) = 512)) (PreH23 : ((Zlength (W_2)) = 512)) (PreH24 : (mn_inv (sublist (0) (k_2) (A)) vlmax V_2 )) (PreH25 : (mx_inv (sublist (0) (k_2) (A)) vlmax W_2 )) (PreH26 : ((Zlength (T)) = (512 - retval ))) (PreH27 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH28 : ((retval % ( 1 ) ) = 0)) (PreH29 : (vsetvl_rel 512 batch_pre retval )) (PreH30 : (1 <= retval)) (PreH31 : (retval <= batch_pre)) (PreH32 : (output_pre <> 0)) (PreH33 : (input_pre <> 0)) (PreH34 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH35 : ((batch_pre % ( 1 ) ) = 0)) (PreH36 : (0 <= batch_pre)) (PreH37 : (batch_pre <> 0)) (PreH38 : (0 < batch_pre)) (PreH39 : (batch_pre <= INT64_MAX)) (PreH40 : (input_pre <> 0)) (PreH41 : (output_pre <> 0)) (PreH42 : ((-128) <= Imin)) (PreH43 : (Imin <= 127)) (PreH44 : ((-128) <= Imax)) (PreH45 : (Imax <= 127)) ,
  (mx_inv (sublist (0) ((batch_pre - (batch - retval_2 ) )) (A)) vlmax (vmax_tu_list (retval_2) (W_2) ((app ((sublist (0) (retval_2) ((sublist ((batch_pre - batch )) (batch_pre) (A))))) (T_2)))) )
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_entail_wit_2_split_goal_2 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W_2: (@list Z)) (V_2: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : (0 <= (batch - (batch - retval_2 ) ))) (PreH2 : ((Zlength (T_2)) = (512 - retval_2 ))) (PreH3 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH4 : ((retval_2 % ( 1 ) ) = 0)) (PreH5 : (vsetvl_rel 512 batch retval_2 )) (PreH6 : (1 <= retval_2)) (PreH7 : (retval_2 <= batch)) (PreH8 : ((vlmax % ( 1 ) ) = 0)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= 512)) (PreH11 : (0 <= k_2)) (PreH12 : (batch > 0)) (PreH13 : (k_2 = (batch_pre - batch ))) (PreH14 : (0 <= batch)) (PreH15 : (batch <= batch_pre)) (PreH16 : (input = (input_pre + (k_2 * sizeof(CHAR))))) (PreH17 : (1 <= vlmax)) (PreH18 : (vlmax <= 512)) (PreH19 : (vlmax <= k_2)) (PreH20 : (vl_room 512 batch vlmax )) (PreH21 : ((Zlength (A)) = batch_pre)) (PreH22 : ((Zlength (V_2)) = 512)) (PreH23 : ((Zlength (W_2)) = 512)) (PreH24 : (mn_inv (sublist (0) (k_2) (A)) vlmax V_2 )) (PreH25 : (mx_inv (sublist (0) (k_2) (A)) vlmax W_2 )) (PreH26 : ((Zlength (T)) = (512 - retval ))) (PreH27 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH28 : ((retval % ( 1 ) ) = 0)) (PreH29 : (vsetvl_rel 512 batch_pre retval )) (PreH30 : (1 <= retval)) (PreH31 : (retval <= batch_pre)) (PreH32 : (output_pre <> 0)) (PreH33 : (input_pre <> 0)) (PreH34 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH35 : ((batch_pre % ( 1 ) ) = 0)) (PreH36 : (0 <= batch_pre)) (PreH37 : (batch_pre <> 0)) (PreH38 : (0 < batch_pre)) (PreH39 : (batch_pre <= INT64_MAX)) (PreH40 : (input_pre <> 0)) (PreH41 : (output_pre <> 0)) (PreH42 : ((-128) <= Imin)) (PreH43 : (Imin <= 127)) (PreH44 : ((-128) <= Imax)) (PreH45 : (Imax <= 127)) ,
  (mn_inv (sublist (0) ((batch_pre - (batch - retval_2 ) )) (A)) vlmax (vmin_tu_list (retval_2) (V_2) ((app ((sublist (0) (retval_2) ((sublist ((batch_pre - batch )) (batch_pre) (A))))) (T_2)))) )
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_entail_wit_2_split_goal_3 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W_2: (@list Z)) (V_2: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : (0 <= (batch - (batch - retval_2 ) ))) (PreH2 : ((Zlength (T_2)) = (512 - retval_2 ))) (PreH3 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH4 : ((retval_2 % ( 1 ) ) = 0)) (PreH5 : (vsetvl_rel 512 batch retval_2 )) (PreH6 : (1 <= retval_2)) (PreH7 : (retval_2 <= batch)) (PreH8 : ((vlmax % ( 1 ) ) = 0)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= 512)) (PreH11 : (0 <= k_2)) (PreH12 : (batch > 0)) (PreH13 : (k_2 = (batch_pre - batch ))) (PreH14 : (0 <= batch)) (PreH15 : (batch <= batch_pre)) (PreH16 : (input = (input_pre + (k_2 * sizeof(CHAR))))) (PreH17 : (1 <= vlmax)) (PreH18 : (vlmax <= 512)) (PreH19 : (vlmax <= k_2)) (PreH20 : (vl_room 512 batch vlmax )) (PreH21 : ((Zlength (A)) = batch_pre)) (PreH22 : ((Zlength (V_2)) = 512)) (PreH23 : ((Zlength (W_2)) = 512)) (PreH24 : (mn_inv (sublist (0) (k_2) (A)) vlmax V_2 )) (PreH25 : (mx_inv (sublist (0) (k_2) (A)) vlmax W_2 )) (PreH26 : ((Zlength (T)) = (512 - retval ))) (PreH27 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH28 : ((retval % ( 1 ) ) = 0)) (PreH29 : (vsetvl_rel 512 batch_pre retval )) (PreH30 : (1 <= retval)) (PreH31 : (retval <= batch_pre)) (PreH32 : (output_pre <> 0)) (PreH33 : (input_pre <> 0)) (PreH34 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH35 : ((batch_pre % ( 1 ) ) = 0)) (PreH36 : (0 <= batch_pre)) (PreH37 : (batch_pre <> 0)) (PreH38 : (0 < batch_pre)) (PreH39 : (batch_pre <= INT64_MAX)) (PreH40 : (input_pre <> 0)) (PreH41 : (output_pre <> 0)) (PreH42 : ((-128) <= Imin)) (PreH43 : (Imin <= 127)) (PreH44 : ((-128) <= Imax)) (PreH45 : (Imax <= 127)) ,
  ((Zlength ((vmax_tu_list (retval_2) (W_2) ((app ((sublist (0) (retval_2) ((sublist ((batch_pre - batch )) (batch_pre) (A))))) (T_2)))))) = 512)
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_entail_wit_2_split_goal_4 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W_2: (@list Z)) (V_2: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : (0 <= (batch - (batch - retval_2 ) ))) (PreH2 : ((Zlength (T_2)) = (512 - retval_2 ))) (PreH3 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH4 : ((retval_2 % ( 1 ) ) = 0)) (PreH5 : (vsetvl_rel 512 batch retval_2 )) (PreH6 : (1 <= retval_2)) (PreH7 : (retval_2 <= batch)) (PreH8 : ((vlmax % ( 1 ) ) = 0)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= 512)) (PreH11 : (0 <= k_2)) (PreH12 : (batch > 0)) (PreH13 : (k_2 = (batch_pre - batch ))) (PreH14 : (0 <= batch)) (PreH15 : (batch <= batch_pre)) (PreH16 : (input = (input_pre + (k_2 * sizeof(CHAR))))) (PreH17 : (1 <= vlmax)) (PreH18 : (vlmax <= 512)) (PreH19 : (vlmax <= k_2)) (PreH20 : (vl_room 512 batch vlmax )) (PreH21 : ((Zlength (A)) = batch_pre)) (PreH22 : ((Zlength (V_2)) = 512)) (PreH23 : ((Zlength (W_2)) = 512)) (PreH24 : (mn_inv (sublist (0) (k_2) (A)) vlmax V_2 )) (PreH25 : (mx_inv (sublist (0) (k_2) (A)) vlmax W_2 )) (PreH26 : ((Zlength (T)) = (512 - retval ))) (PreH27 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH28 : ((retval % ( 1 ) ) = 0)) (PreH29 : (vsetvl_rel 512 batch_pre retval )) (PreH30 : (1 <= retval)) (PreH31 : (retval <= batch_pre)) (PreH32 : (output_pre <> 0)) (PreH33 : (input_pre <> 0)) (PreH34 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH35 : ((batch_pre % ( 1 ) ) = 0)) (PreH36 : (0 <= batch_pre)) (PreH37 : (batch_pre <> 0)) (PreH38 : (0 < batch_pre)) (PreH39 : (batch_pre <= INT64_MAX)) (PreH40 : (input_pre <> 0)) (PreH41 : (output_pre <> 0)) (PreH42 : ((-128) <= Imin)) (PreH43 : (Imin <= 127)) (PreH44 : ((-128) <= Imax)) (PreH45 : (Imax <= 127)) ,
  ((Zlength ((vmin_tu_list (retval_2) (V_2) ((app ((sublist (0) (retval_2) ((sublist ((batch_pre - batch )) (batch_pre) (A))))) (T_2)))))) = 512)
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_entail_wit_2_split_goal_5 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W_2: (@list Z)) (V_2: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : (0 <= (batch - (batch - retval_2 ) ))) (PreH2 : ((Zlength (T_2)) = (512 - retval_2 ))) (PreH3 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH4 : ((retval_2 % ( 1 ) ) = 0)) (PreH5 : (vsetvl_rel 512 batch retval_2 )) (PreH6 : (1 <= retval_2)) (PreH7 : (retval_2 <= batch)) (PreH8 : ((vlmax % ( 1 ) ) = 0)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= 512)) (PreH11 : (0 <= k_2)) (PreH12 : (batch > 0)) (PreH13 : (k_2 = (batch_pre - batch ))) (PreH14 : (0 <= batch)) (PreH15 : (batch <= batch_pre)) (PreH16 : (input = (input_pre + (k_2 * sizeof(CHAR))))) (PreH17 : (1 <= vlmax)) (PreH18 : (vlmax <= 512)) (PreH19 : (vlmax <= k_2)) (PreH20 : (vl_room 512 batch vlmax )) (PreH21 : ((Zlength (A)) = batch_pre)) (PreH22 : ((Zlength (V_2)) = 512)) (PreH23 : ((Zlength (W_2)) = 512)) (PreH24 : (mn_inv (sublist (0) (k_2) (A)) vlmax V_2 )) (PreH25 : (mx_inv (sublist (0) (k_2) (A)) vlmax W_2 )) (PreH26 : ((Zlength (T)) = (512 - retval ))) (PreH27 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH28 : ((retval % ( 1 ) ) = 0)) (PreH29 : (vsetvl_rel 512 batch_pre retval )) (PreH30 : (1 <= retval)) (PreH31 : (retval <= batch_pre)) (PreH32 : (output_pre <> 0)) (PreH33 : (input_pre <> 0)) (PreH34 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH35 : ((batch_pre % ( 1 ) ) = 0)) (PreH36 : (0 <= batch_pre)) (PreH37 : (batch_pre <> 0)) (PreH38 : (0 < batch_pre)) (PreH39 : (batch_pre <= INT64_MAX)) (PreH40 : (input_pre <> 0)) (PreH41 : (output_pre <> 0)) (PreH42 : ((-128) <= Imin)) (PreH43 : (Imin <= 127)) (PreH44 : ((-128) <= Imax)) (PreH45 : (Imax <= 127)) ,
  (vl_room 512 (batch - retval_2 ) vlmax )
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_entail_wit_2_split_goal_6 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W_2: (@list Z)) (V_2: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : (0 <= (batch - (batch - retval_2 ) ))) (PreH2 : ((Zlength (T_2)) = (512 - retval_2 ))) (PreH3 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH4 : ((retval_2 % ( 1 ) ) = 0)) (PreH5 : (vsetvl_rel 512 batch retval_2 )) (PreH6 : (1 <= retval_2)) (PreH7 : (retval_2 <= batch)) (PreH8 : ((vlmax % ( 1 ) ) = 0)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= 512)) (PreH11 : (0 <= k_2)) (PreH12 : (batch > 0)) (PreH13 : (k_2 = (batch_pre - batch ))) (PreH14 : (0 <= batch)) (PreH15 : (batch <= batch_pre)) (PreH16 : (input = (input_pre + (k_2 * sizeof(CHAR))))) (PreH17 : (1 <= vlmax)) (PreH18 : (vlmax <= 512)) (PreH19 : (vlmax <= k_2)) (PreH20 : (vl_room 512 batch vlmax )) (PreH21 : ((Zlength (A)) = batch_pre)) (PreH22 : ((Zlength (V_2)) = 512)) (PreH23 : ((Zlength (W_2)) = 512)) (PreH24 : (mn_inv (sublist (0) (k_2) (A)) vlmax V_2 )) (PreH25 : (mx_inv (sublist (0) (k_2) (A)) vlmax W_2 )) (PreH26 : ((Zlength (T)) = (512 - retval ))) (PreH27 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH28 : ((retval % ( 1 ) ) = 0)) (PreH29 : (vsetvl_rel 512 batch_pre retval )) (PreH30 : (1 <= retval)) (PreH31 : (retval <= batch_pre)) (PreH32 : (output_pre <> 0)) (PreH33 : (input_pre <> 0)) (PreH34 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH35 : ((batch_pre % ( 1 ) ) = 0)) (PreH36 : (0 <= batch_pre)) (PreH37 : (batch_pre <> 0)) (PreH38 : (0 < batch_pre)) (PreH39 : (batch_pre <= INT64_MAX)) (PreH40 : (input_pre <> 0)) (PreH41 : (output_pre <> 0)) (PreH42 : ((-128) <= Imin)) (PreH43 : (Imin <= 127)) (PreH44 : ((-128) <= Imax)) (PreH45 : (Imax <= 127)) ,
  ((sublist ((batch - (batch - retval_2 ) )) (batch) ((sublist ((batch_pre - batch )) (batch_pre) (A)))) = (sublist ((batch_pre - (batch - retval_2 ) )) (batch_pre) (A)))
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_entail_wit_2_split_goal_7 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W_2: (@list Z)) (V_2: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : (0 <= (batch - (batch - retval_2 ) ))) (PreH2 : ((Zlength (T_2)) = (512 - retval_2 ))) (PreH3 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH4 : ((retval_2 % ( 1 ) ) = 0)) (PreH5 : (vsetvl_rel 512 batch retval_2 )) (PreH6 : (1 <= retval_2)) (PreH7 : (retval_2 <= batch)) (PreH8 : ((vlmax % ( 1 ) ) = 0)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= 512)) (PreH11 : (0 <= k_2)) (PreH12 : (batch > 0)) (PreH13 : (k_2 = (batch_pre - batch ))) (PreH14 : (0 <= batch)) (PreH15 : (batch <= batch_pre)) (PreH16 : (input = (input_pre + (k_2 * sizeof(CHAR))))) (PreH17 : (1 <= vlmax)) (PreH18 : (vlmax <= 512)) (PreH19 : (vlmax <= k_2)) (PreH20 : (vl_room 512 batch vlmax )) (PreH21 : ((Zlength (A)) = batch_pre)) (PreH22 : ((Zlength (V_2)) = 512)) (PreH23 : ((Zlength (W_2)) = 512)) (PreH24 : (mn_inv (sublist (0) (k_2) (A)) vlmax V_2 )) (PreH25 : (mx_inv (sublist (0) (k_2) (A)) vlmax W_2 )) (PreH26 : ((Zlength (T)) = (512 - retval ))) (PreH27 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH28 : ((retval % ( 1 ) ) = 0)) (PreH29 : (vsetvl_rel 512 batch_pre retval )) (PreH30 : (1 <= retval)) (PreH31 : (retval <= batch_pre)) (PreH32 : (output_pre <> 0)) (PreH33 : (input_pre <> 0)) (PreH34 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH35 : ((batch_pre % ( 1 ) ) = 0)) (PreH36 : (0 <= batch_pre)) (PreH37 : (batch_pre <> 0)) (PreH38 : (0 < batch_pre)) (PreH39 : (batch_pre <= INT64_MAX)) (PreH40 : (input_pre <> 0)) (PreH41 : (output_pre <> 0)) (PreH42 : ((-128) <= Imin)) (PreH43 : (Imin <= 127)) (PreH44 : ((-128) <= Imax)) (PreH45 : (Imax <= 127)) ,
  ((app ((sublist (0) ((batch_pre - batch )) (A))) ((sublist (0) ((batch - (batch - retval_2 ) )) ((sublist ((batch_pre - batch )) (batch_pre) (A)))))) = (sublist (0) ((batch_pre - (batch - retval_2 ) )) (A)))
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_return_wit_1 := 
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (T_4: (@list Z)) (retval_2: Z) (T_5: (@list Z)) (retval_3: Z) (PreH1 : (retval_3 = (Znth (0) ((cons ((rmax_fold ((Znth (0) ((cons (Imax) (T_3))) (0))) ((sublist (0) (vlmax) (W))))) (T_5))) (0)))) (PreH2 : ((Zlength (T_5)) = (64 - 1 ))) (PreH3 : (retval_2 = (Znth (0) ((cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4))) (0)))) (PreH4 : ((Zlength (T_4)) = (64 - 1 ))) (PreH5 : ((Zlength (T_3)) = (64 - 1 ))) (PreH6 : (0 <= 64)) (PreH7 : ((Zlength (T_2)) = (64 - 1 ))) (PreH8 : ((vlmax % ( 1 ) ) = 0)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= 512)) (PreH11 : (0 <= k)) (PreH12 : (batch <= 0)) (PreH13 : (k = (batch_pre - batch ))) (PreH14 : (0 <= batch)) (PreH15 : (batch <= batch_pre)) (PreH16 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH17 : (1 <= vlmax)) (PreH18 : (vlmax <= 512)) (PreH19 : (vlmax <= k)) (PreH20 : (vl_room 512 batch vlmax )) (PreH21 : ((Zlength (A)) = batch_pre)) (PreH22 : ((Zlength (V)) = 512)) (PreH23 : ((Zlength (W)) = 512)) (PreH24 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH25 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH26 : ((Zlength (T)) = (512 - retval ))) (PreH27 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH28 : ((retval % ( 1 ) ) = 0)) (PreH29 : (vsetvl_rel 512 batch_pre retval )) (PreH30 : (1 <= retval)) (PreH31 : (retval <= batch_pre)) (PreH32 : (output_pre <> 0)) (PreH33 : (input_pre <> 0)) (PreH34 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH35 : ((batch_pre % ( 1 ) ) = 0)) (PreH36 : (0 <= batch_pre)) (PreH37 : (batch_pre <> 0)) (PreH38 : (0 < batch_pre)) (PreH39 : (batch_pre <= INT64_MAX)) (PreH40 : (input_pre <> 0)) (PreH41 : (output_pre <> 0)) (PreH42 : ((-128) <= Imin)) (PreH43 : (Imin <= 127)) (PreH44 : ((-128) <= Imax)) (PreH45 : (Imax <= 127)) ,
  (((output_pre + (0 * sizeof(CHAR)))) # Char  |-> retval_2)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> retval_3)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
|--
  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> (rmin_values (Imin) (batch_pre) (A)))
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> (rmax_values (Imax) (batch_pre) (A)))
) \/
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (T_4: (@list Z)) (retval_2: Z) (T_5: (@list Z)) (retval_3: Z) (PreH1 : (retval_3 = (Znth (0) ((cons ((rmax_fold ((Znth (0) ((cons (Imax) (T_3))) (0))) ((sublist (0) (vlmax) (W))))) (T_5))) (0)))) (PreH2 : ((Zlength (T_5)) = (64 - 1 ))) (PreH3 : (retval_2 = (Znth (0) ((cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4))) (0)))) (PreH4 : ((Zlength (T_4)) = (64 - 1 ))) (PreH5 : ((Zlength (T_3)) = (64 - 1 ))) (PreH6 : (0 <= 64)) (PreH7 : ((Zlength (T_2)) = (64 - 1 ))) (PreH8 : ((vlmax % ( 1 ) ) = 0)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= 512)) (PreH11 : (0 <= k)) (PreH12 : (batch <= 0)) (PreH13 : (k = (batch_pre - batch ))) (PreH14 : (0 <= batch)) (PreH15 : (batch <= batch_pre)) (PreH16 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH17 : (1 <= vlmax)) (PreH18 : (vlmax <= 512)) (PreH19 : (vlmax <= k)) (PreH20 : (vl_room 512 batch vlmax )) (PreH21 : ((Zlength (A)) = batch_pre)) (PreH22 : ((Zlength (V)) = 512)) (PreH23 : ((Zlength (W)) = 512)) (PreH24 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH25 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH26 : ((Zlength (T)) = (512 - retval ))) (PreH27 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH28 : ((retval % ( 1 ) ) = 0)) (PreH29 : (vsetvl_rel 512 batch_pre retval )) (PreH30 : (1 <= retval)) (PreH31 : (retval <= batch_pre)) (PreH32 : (output_pre <> 0)) (PreH33 : (input_pre <> 0)) (PreH34 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH35 : ((batch_pre % ( 1 ) ) = 0)) (PreH36 : (0 <= batch_pre)) (PreH37 : (batch_pre <> 0)) (PreH38 : (0 < batch_pre)) (PreH39 : (batch_pre <= INT64_MAX)) (PreH40 : (input_pre <> 0)) (PreH41 : (output_pre <> 0)) (PreH42 : ((-128) <= Imin)) (PreH43 : (Imin <= 127)) (PreH44 : ((-128) <= Imax)) (PreH45 : (Imax <= 127)) ,
  (((output_pre + (0 * sizeof(CHAR)))) # Char  |-> retval_2)
|--
  “ (retval_3 = (rmax_values (Imax) (batch_pre) (A))) ” 
  &&  “ ((app ((sublist (0) ((batch_pre - batch )) (A))) ((sublist ((batch_pre - batch )) (batch_pre) (A)))) = A) ”
  &&  ((output_pre) # Char  |-> (rmin_values (Imin) (batch_pre) (A)))
).

Definition xnn_s8_rminmax_ukernel__rvv_u8v_return_wit_1_split_goal_1 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (T_4: (@list Z)) (retval_2: Z) (T_5: (@list Z)) (retval_3: Z) (PreH1 : (retval_3 = (Znth (0) ((cons ((rmax_fold ((Znth (0) ((cons (Imax) (T_3))) (0))) ((sublist (0) (vlmax) (W))))) (T_5))) (0)))) (PreH2 : ((Zlength (T_5)) = (64 - 1 ))) (PreH3 : (retval_2 = (Znth (0) ((cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4))) (0)))) (PreH4 : ((Zlength (T_4)) = (64 - 1 ))) (PreH5 : ((Zlength (T_3)) = (64 - 1 ))) (PreH6 : (0 <= 64)) (PreH7 : ((Zlength (T_2)) = (64 - 1 ))) (PreH8 : ((vlmax % ( 1 ) ) = 0)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= 512)) (PreH11 : (0 <= k)) (PreH12 : (batch <= 0)) (PreH13 : (k = (batch_pre - batch ))) (PreH14 : (0 <= batch)) (PreH15 : (batch <= batch_pre)) (PreH16 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH17 : (1 <= vlmax)) (PreH18 : (vlmax <= 512)) (PreH19 : (vlmax <= k)) (PreH20 : (vl_room 512 batch vlmax )) (PreH21 : ((Zlength (A)) = batch_pre)) (PreH22 : ((Zlength (V)) = 512)) (PreH23 : ((Zlength (W)) = 512)) (PreH24 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH25 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH26 : ((Zlength (T)) = (512 - retval ))) (PreH27 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH28 : ((retval % ( 1 ) ) = 0)) (PreH29 : (vsetvl_rel 512 batch_pre retval )) (PreH30 : (1 <= retval)) (PreH31 : (retval <= batch_pre)) (PreH32 : (output_pre <> 0)) (PreH33 : (input_pre <> 0)) (PreH34 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH35 : ((batch_pre % ( 1 ) ) = 0)) (PreH36 : (0 <= batch_pre)) (PreH37 : (batch_pre <> 0)) (PreH38 : (0 < batch_pre)) (PreH39 : (batch_pre <= INT64_MAX)) (PreH40 : (input_pre <> 0)) (PreH41 : (output_pre <> 0)) (PreH42 : ((-128) <= Imin)) (PreH43 : (Imin <= 127)) (PreH44 : ((-128) <= Imax)) (PreH45 : (Imax <= 127)) ,
  (((output_pre + (0 * sizeof(CHAR)))) # Char  |-> retval_2)
|--
  “ (retval_3 = (rmax_values (Imax) (batch_pre) (A))) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_return_wit_1_split_goal_2 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (T_4: (@list Z)) (retval_2: Z) (T_5: (@list Z)) (retval_3: Z) (PreH1 : (retval_3 = (Znth (0) ((cons ((rmax_fold ((Znth (0) ((cons (Imax) (T_3))) (0))) ((sublist (0) (vlmax) (W))))) (T_5))) (0)))) (PreH2 : ((Zlength (T_5)) = (64 - 1 ))) (PreH3 : (retval_2 = (Znth (0) ((cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4))) (0)))) (PreH4 : ((Zlength (T_4)) = (64 - 1 ))) (PreH5 : ((Zlength (T_3)) = (64 - 1 ))) (PreH6 : (0 <= 64)) (PreH7 : ((Zlength (T_2)) = (64 - 1 ))) (PreH8 : ((vlmax % ( 1 ) ) = 0)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= 512)) (PreH11 : (0 <= k)) (PreH12 : (batch <= 0)) (PreH13 : (k = (batch_pre - batch ))) (PreH14 : (0 <= batch)) (PreH15 : (batch <= batch_pre)) (PreH16 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH17 : (1 <= vlmax)) (PreH18 : (vlmax <= 512)) (PreH19 : (vlmax <= k)) (PreH20 : (vl_room 512 batch vlmax )) (PreH21 : ((Zlength (A)) = batch_pre)) (PreH22 : ((Zlength (V)) = 512)) (PreH23 : ((Zlength (W)) = 512)) (PreH24 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH25 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH26 : ((Zlength (T)) = (512 - retval ))) (PreH27 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH28 : ((retval % ( 1 ) ) = 0)) (PreH29 : (vsetvl_rel 512 batch_pre retval )) (PreH30 : (1 <= retval)) (PreH31 : (retval <= batch_pre)) (PreH32 : (output_pre <> 0)) (PreH33 : (input_pre <> 0)) (PreH34 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH35 : ((batch_pre % ( 1 ) ) = 0)) (PreH36 : (0 <= batch_pre)) (PreH37 : (batch_pre <> 0)) (PreH38 : (0 < batch_pre)) (PreH39 : (batch_pre <= INT64_MAX)) (PreH40 : (input_pre <> 0)) (PreH41 : (output_pre <> 0)) (PreH42 : ((-128) <= Imin)) (PreH43 : (Imin <= 127)) (PreH44 : ((-128) <= Imax)) (PreH45 : (Imax <= 127)) ,
  (((output_pre + (0 * sizeof(CHAR)))) # Char  |-> retval_2)
|--
  “ ((app ((sublist (0) ((batch_pre - batch )) (A))) ((sublist ((batch_pre - batch )) (batch_pre) (A)))) = A) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_return_wit_1_split_goal_spatial := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (T_4: (@list Z)) (retval_2: Z) (T_5: (@list Z)) (retval_3: Z) (PreH1 : (retval_3 = (Znth (0) ((cons ((rmax_fold ((Znth (0) ((cons (Imax) (T_3))) (0))) ((sublist (0) (vlmax) (W))))) (T_5))) (0)))) (PreH2 : ((Zlength (T_5)) = (64 - 1 ))) (PreH3 : (retval_2 = (Znth (0) ((cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4))) (0)))) (PreH4 : ((Zlength (T_4)) = (64 - 1 ))) (PreH5 : ((Zlength (T_3)) = (64 - 1 ))) (PreH6 : (0 <= 64)) (PreH7 : ((Zlength (T_2)) = (64 - 1 ))) (PreH8 : ((vlmax % ( 1 ) ) = 0)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= 512)) (PreH11 : (0 <= k)) (PreH12 : (batch <= 0)) (PreH13 : (k = (batch_pre - batch ))) (PreH14 : (0 <= batch)) (PreH15 : (batch <= batch_pre)) (PreH16 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH17 : (1 <= vlmax)) (PreH18 : (vlmax <= 512)) (PreH19 : (vlmax <= k)) (PreH20 : (vl_room 512 batch vlmax )) (PreH21 : ((Zlength (A)) = batch_pre)) (PreH22 : ((Zlength (V)) = 512)) (PreH23 : ((Zlength (W)) = 512)) (PreH24 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH25 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH26 : ((Zlength (T)) = (512 - retval ))) (PreH27 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH28 : ((retval % ( 1 ) ) = 0)) (PreH29 : (vsetvl_rel 512 batch_pre retval )) (PreH30 : (1 <= retval)) (PreH31 : (retval <= batch_pre)) (PreH32 : (output_pre <> 0)) (PreH33 : (input_pre <> 0)) (PreH34 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH35 : ((batch_pre % ( 1 ) ) = 0)) (PreH36 : (0 <= batch_pre)) (PreH37 : (batch_pre <> 0)) (PreH38 : (0 < batch_pre)) (PreH39 : (batch_pre <= INT64_MAX)) (PreH40 : (input_pre <> 0)) (PreH41 : (output_pre <> 0)) (PreH42 : ((-128) <= Imin)) (PreH43 : (Imin <= 127)) (PreH44 : ((-128) <= Imax)) (PreH45 : (Imax <= 127)) ,
  (((output_pre + (0 * sizeof(CHAR)))) # Char  |-> retval_2)
|--
  ((output_pre) # Char  |-> (rmin_values (Imin) (batch_pre) (A)))
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_1_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (batch_pre <> 0)) (PreH2 : (0 < batch_pre)) (PreH3 : (batch_pre <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (output_pre <> 0)) (PreH6 : ((-128) <= Imin)) (PreH7 : (Imin <= 127)) (PreH8 : ((-128) <= Imax)) (PreH9 : (Imax <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (1 <> 0) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_1_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (batch_pre <> 0)) (PreH2 : (0 < batch_pre)) (PreH3 : (batch_pre <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (output_pre <> 0)) (PreH6 : ((-128) <= Imin)) (PreH7 : (Imin <= 127)) (PreH8 : ((-128) <= Imax)) (PreH9 : (Imax <= 127)) ,
  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (1 <> 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_1 := xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_1_pure -> xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_1_aux.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_2_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH2 : ((batch_pre % ( 1 ) ) = 0)) (PreH3 : (0 <= batch_pre)) (PreH4 : (batch_pre <> 0)) (PreH5 : (0 < batch_pre)) (PreH6 : (batch_pre <= INT64_MAX)) (PreH7 : (input_pre <> 0)) (PreH8 : (output_pre <> 0)) (PreH9 : ((-128) <= Imin)) (PreH10 : (Imin <= 127)) (PreH11 : ((-128) <= Imax)) (PreH12 : (Imax <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (1 <> 0) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_2_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH2 : ((batch_pre % ( 1 ) ) = 0)) (PreH3 : (0 <= batch_pre)) (PreH4 : (batch_pre <> 0)) (PreH5 : (0 < batch_pre)) (PreH6 : (batch_pre <= INT64_MAX)) (PreH7 : (input_pre <> 0)) (PreH8 : (output_pre <> 0)) (PreH9 : ((-128) <= Imin)) (PreH10 : (Imin <= 127)) (PreH11 : ((-128) <= Imax)) (PreH12 : (Imax <= 127)) ,
  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_2 := xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_2_pure -> xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_2_aux.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_3_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (input_pre <> 0)) (PreH2 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH3 : ((batch_pre % ( 1 ) ) = 0)) (PreH4 : (0 <= batch_pre)) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= INT64_MAX)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : ((-128) <= Imin)) (PreH11 : (Imin <= 127)) (PreH12 : ((-128) <= Imax)) (PreH13 : (Imax <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (1 <> 0) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_3_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (input_pre <> 0)) (PreH2 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH3 : ((batch_pre % ( 1 ) ) = 0)) (PreH4 : (0 <= batch_pre)) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= INT64_MAX)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) (PreH10 : ((-128) <= Imin)) (PreH11 : (Imin <= 127)) (PreH12 : ((-128) <= Imax)) (PreH13 : (Imax <= 127)) ,
  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_3 := xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_3_pure -> xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_3_aux.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_4_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= batch_pre)) (PreH6 : (batch_pre <> 0)) (PreH7 : (0 < batch_pre)) (PreH8 : (batch_pre <= INT64_MAX)) (PreH9 : (input_pre <> 0)) (PreH10 : (output_pre <> 0)) (PreH11 : ((-128) <= Imin)) (PreH12 : (Imin <= 127)) (PreH13 : ((-128) <= Imax)) (PreH14 : (Imax <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (1 <> 0) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_4_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= batch_pre)) (PreH6 : (batch_pre <> 0)) (PreH7 : (0 < batch_pre)) (PreH8 : (batch_pre <= INT64_MAX)) (PreH9 : (input_pre <> 0)) (PreH10 : (output_pre <> 0)) (PreH11 : ((-128) <= Imin)) (PreH12 : (Imin <= 127)) (PreH13 : ((-128) <= Imax)) (PreH14 : (Imax <= 127)) ,
  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_4 := xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_4_pure -> xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_4_aux.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_5_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= batch_pre)) (PreH6 : (batch_pre <> 0)) (PreH7 : (0 < batch_pre)) (PreH8 : (batch_pre <= INT64_MAX)) (PreH9 : (input_pre <> 0)) (PreH10 : (output_pre <> 0)) (PreH11 : ((-128) <= Imin)) (PreH12 : (Imin <= 127)) (PreH13 : ((-128) <= Imax)) (PreH14 : (Imax <= 127)) ,
  ((( &( "vlmax" ) )) # UInt64  |->_)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_5_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= batch_pre)) (PreH6 : (batch_pre <> 0)) (PreH7 : (0 < batch_pre)) (PreH8 : (batch_pre <= INT64_MAX)) (PreH9 : (input_pre <> 0)) (PreH10 : (output_pre <> 0)) (PreH11 : ((-128) <= Imin)) (PreH12 : (Imin <= 127)) (PreH13 : ((-128) <= Imax)) (PreH14 : (Imax <= 127)) ,
  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_5 := xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_5_pure -> xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_5_aux.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_6_pure := 
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (PreH1 : (vsetvl_rel 512 batch_pre retval )) (PreH2 : (1 <= retval)) (PreH3 : (retval <= batch_pre)) (PreH4 : (output_pre <> 0)) (PreH5 : (input_pre <> 0)) (PreH6 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH7 : ((batch_pre % ( 1 ) ) = 0)) (PreH8 : (0 <= batch_pre)) (PreH9 : (batch_pre <> 0)) (PreH10 : (0 < batch_pre)) (PreH11 : (batch_pre <= INT64_MAX)) (PreH12 : (input_pre <> 0)) (PreH13 : (output_pre <> 0)) (PreH14 : ((-128) <= Imin)) (PreH15 : (Imin <= 127)) (PreH16 : ((-128) <= Imax)) (PreH17 : (Imax <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "vmin" ) ) )
  **  ((( &( "vlmax" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch_pre - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (retval <= 512) ”
) \/
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (PreH1 : ((batch_pre - retval ) <= UINT64_MAX)) (PreH2 : (retval <= UINT64_MAX)) (PreH3 : ((batch_pre - retval ) >= 0)) (PreH4 : (retval >= 0)) (PreH5 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH6 : ((retval % ( 1 ) ) = 0)) (PreH7 : (vsetvl_rel 512 batch_pre retval )) (PreH8 : (1 <= retval)) (PreH9 : (retval <= batch_pre)) (PreH10 : (output_pre <> 0)) (PreH11 : (input_pre <> 0)) (PreH12 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH13 : ((batch_pre % ( 1 ) ) = 0)) (PreH14 : (0 <= batch_pre)) (PreH15 : (batch_pre <> 0)) (PreH16 : (0 < batch_pre)) (PreH17 : (batch_pre <= INT64_MAX)) (PreH18 : (input_pre <> 0)) (PreH19 : (output_pre <> 0)) (PreH20 : ((-128) <= Imin)) (PreH21 : (Imin <= 127)) (PreH22 : ((-128) <= Imax)) (PreH23 : (Imax <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "vmin" ) ) )
  **  ((( &( "vlmax" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch_pre - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (retval <= 512) ”
).

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_6_pure_split_goal_1 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (PreH1 : ((batch_pre - retval ) <= UINT64_MAX)) (PreH2 : (retval <= UINT64_MAX)) (PreH3 : ((batch_pre - retval ) >= 0)) (PreH4 : (retval >= 0)) (PreH5 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH6 : ((retval % ( 1 ) ) = 0)) (PreH7 : (vsetvl_rel 512 batch_pre retval )) (PreH8 : (1 <= retval)) (PreH9 : (retval <= batch_pre)) (PreH10 : (output_pre <> 0)) (PreH11 : (input_pre <> 0)) (PreH12 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH13 : ((batch_pre % ( 1 ) ) = 0)) (PreH14 : (0 <= batch_pre)) (PreH15 : (batch_pre <> 0)) (PreH16 : (0 < batch_pre)) (PreH17 : (batch_pre <= INT64_MAX)) (PreH18 : (input_pre <> 0)) (PreH19 : (output_pre <> 0)) (PreH20 : ((-128) <= Imin)) (PreH21 : (Imin <= 127)) (PreH22 : ((-128) <= Imax)) (PreH23 : (Imax <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "vmin" ) ) )
  **  ((( &( "vlmax" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch_pre - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (retval <= 512) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_6_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (PreH1 : (vsetvl_rel 512 batch_pre retval )) (PreH2 : (1 <= retval)) (PreH3 : (retval <= batch_pre)) (PreH4 : (output_pre <> 0)) (PreH5 : (input_pre <> 0)) (PreH6 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH7 : ((batch_pre % ( 1 ) ) = 0)) (PreH8 : (0 <= batch_pre)) (PreH9 : (batch_pre <> 0)) (PreH10 : (0 < batch_pre)) (PreH11 : (batch_pre <= INT64_MAX)) (PreH12 : (input_pre <> 0)) (PreH13 : (output_pre <> 0)) (PreH14 : ((-128) <= Imin)) (PreH15 : (Imin <= 127)) (PreH16 : ((-128) <= Imax)) (PreH17 : (Imax <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "vmin" ) ) )
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (retval <= 512) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch_pre retval ) ” 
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.full input_pre batch_pre A )
  **  (CharArray.undef_full &(( &( "vmin" ) )->ₛ "s") 512 )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_6 := xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_6_pure -> xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_6_aux.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_7 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (512 - retval ))) (PreH2 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 512 batch_pre retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch_pre)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH10 : ((batch_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= batch_pre)) (PreH12 : (batch_pre <> 0)) (PreH13 : (0 < batch_pre)) (PreH14 : (batch_pre <= INT64_MAX)) (PreH15 : (input_pre <> 0)) (PreH16 : (output_pre <> 0)) (PreH17 : ((-128) <= Imin)) (PreH18 : (Imin <= 127)) (PreH19 : ((-128) <= Imax)) (PreH20 : (Imax <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "vmax" ) ) )
  **  (CharArray.full input_pre batch_pre A )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 (app ((sublist (0) (retval) (A))) (T)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ ((Zlength (T)) = (512 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch_pre retval ) ” 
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 (app ((sublist (0) (retval) (A))) (T)) )
  **  (CharArray.undef_full &(( &( "vmax" ) )->ₛ "s") 512 )
  **  (CharArray.full input_pre batch_pre A )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_8_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (PreH1 : (batch > 0)) (PreH2 : (k = (batch_pre - batch ))) (PreH3 : (0 <= batch)) (PreH4 : (batch <= batch_pre)) (PreH5 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH6 : (1 <= vlmax)) (PreH7 : (vlmax <= 512)) (PreH8 : (vlmax <= k)) (PreH9 : (vl_room 512 batch vlmax )) (PreH10 : ((Zlength (A)) = batch_pre)) (PreH11 : ((Zlength (V)) = 512)) (PreH12 : ((Zlength (W)) = 512)) (PreH13 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH14 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH15 : ((Zlength (T)) = (512 - retval ))) (PreH16 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH17 : ((retval % ( 1 ) ) = 0)) (PreH18 : (vsetvl_rel 512 batch_pre retval )) (PreH19 : (1 <= retval)) (PreH20 : (retval <= batch_pre)) (PreH21 : (output_pre <> 0)) (PreH22 : (input_pre <> 0)) (PreH23 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH24 : ((batch_pre % ( 1 ) ) = 0)) (PreH25 : (0 <= batch_pre)) (PreH26 : (batch_pre <> 0)) (PreH27 : (0 < batch_pre)) (PreH28 : (batch_pre <= INT64_MAX)) (PreH29 : (input_pre <> 0)) (PreH30 : (output_pre <> 0)) (PreH31 : ((-128) <= Imin)) (PreH32 : (Imin <= 127)) (PreH33 : ((-128) <= Imax)) (PreH34 : (Imax <= 127)) ,
  ((( &( "vl" ) )) # UInt64  |->_)
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 < batch) ” 
  &&  “ (batch <= INT64_MAX) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_8_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (PreH1 : (batch > 0)) (PreH2 : (k = (batch_pre - batch ))) (PreH3 : (0 <= batch)) (PreH4 : (batch <= batch_pre)) (PreH5 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH6 : (1 <= vlmax)) (PreH7 : (vlmax <= 512)) (PreH8 : (vlmax <= k)) (PreH9 : (vl_room 512 batch vlmax )) (PreH10 : ((Zlength (A)) = batch_pre)) (PreH11 : ((Zlength (V)) = 512)) (PreH12 : ((Zlength (W)) = 512)) (PreH13 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH14 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH15 : ((Zlength (T)) = (512 - retval ))) (PreH16 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH17 : ((retval % ( 1 ) ) = 0)) (PreH18 : (vsetvl_rel 512 batch_pre retval )) (PreH19 : (1 <= retval)) (PreH20 : (retval <= batch_pre)) (PreH21 : (output_pre <> 0)) (PreH22 : (input_pre <> 0)) (PreH23 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH24 : ((batch_pre % ( 1 ) ) = 0)) (PreH25 : (0 <= batch_pre)) (PreH26 : (batch_pre <> 0)) (PreH27 : (0 < batch_pre)) (PreH28 : (batch_pre <= INT64_MAX)) (PreH29 : (input_pre <> 0)) (PreH30 : (output_pre <> 0)) (PreH31 : ((-128) <= Imin)) (PreH32 : (Imin <= 127)) (PreH33 : ((-128) <= Imax)) (PreH34 : (Imax <= 127)) ,
  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
|--
  “ (0 < batch) ” 
  &&  “ (batch <= INT64_MAX) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch > 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 512) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 512 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 512) ” 
  &&  “ ((Zlength (W)) = 512) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ (mx_inv (sublist (0) (k) (A)) vlmax W ) ” 
  &&  “ ((Zlength (T)) = (512 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch_pre retval ) ” 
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_8 := xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_8_pure -> xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_8_aux.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_9_pure := 
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (PreH1 : (vsetvl_rel 512 batch retval )) (PreH2 : (1 <= retval)) (PreH3 : (retval <= batch)) (PreH4 : ((vlmax % ( 1 ) ) = 0)) (PreH5 : ((batch % ( 1 ) ) = 0)) (PreH6 : (0 <= 512)) (PreH7 : (0 <= k)) (PreH8 : (batch > 0)) (PreH9 : (k = (batch_pre - batch ))) (PreH10 : (0 <= batch)) (PreH11 : (batch <= batch_pre)) (PreH12 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH13 : (1 <= vlmax)) (PreH14 : (vlmax <= 512)) (PreH15 : (vlmax <= k)) (PreH16 : (vl_room 512 batch vlmax )) (PreH17 : ((Zlength (A)) = batch_pre)) (PreH18 : ((Zlength (V)) = 512)) (PreH19 : ((Zlength (W)) = 512)) (PreH20 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH21 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH22 : ((Zlength (T)) = (512 - retval_2 ))) (PreH23 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH24 : ((retval_2 % ( 1 ) ) = 0)) (PreH25 : (vsetvl_rel 512 batch_pre retval_2 )) (PreH26 : (1 <= retval_2)) (PreH27 : (retval_2 <= batch_pre)) (PreH28 : (output_pre <> 0)) (PreH29 : (input_pre <> 0)) (PreH30 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH31 : ((batch_pre % ( 1 ) ) = 0)) (PreH32 : (0 <= batch_pre)) (PreH33 : (batch_pre <> 0)) (PreH34 : (0 < batch_pre)) (PreH35 : (batch_pre <= INT64_MAX)) (PreH36 : (input_pre <> 0)) (PreH37 : (output_pre <> 0)) (PreH38 : ((-128) <= Imin)) (PreH39 : (Imin <= 127)) (PreH40 : ((-128) <= Imax)) (PreH41 : (Imax <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "vinput" ) ) )
  **  ((( &( "vl" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= batch) ” 
  &&  “ (retval <= 512) ”
) \/
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (PreH1 : (vlmax <= UINT64_MAX)) (PreH2 : ((batch - retval ) <= UINT64_MAX)) (PreH3 : (retval <= UINT64_MAX)) (PreH4 : (vlmax >= 0)) (PreH5 : ((batch - retval ) >= 0)) (PreH6 : (retval >= 0)) (PreH7 : (((batch - retval ) % ( 1 ) ) = 0)) (PreH8 : ((retval % ( 1 ) ) = 0)) (PreH9 : (vsetvl_rel 512 batch retval )) (PreH10 : (1 <= retval)) (PreH11 : (retval <= batch)) (PreH12 : ((vlmax % ( 1 ) ) = 0)) (PreH13 : ((batch % ( 1 ) ) = 0)) (PreH14 : (0 <= 512)) (PreH15 : (0 <= k)) (PreH16 : (batch > 0)) (PreH17 : (k = (batch_pre - batch ))) (PreH18 : (0 <= batch)) (PreH19 : (batch <= batch_pre)) (PreH20 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH21 : (1 <= vlmax)) (PreH22 : (vlmax <= 512)) (PreH23 : (vlmax <= k)) (PreH24 : (vl_room 512 batch vlmax )) (PreH25 : ((Zlength (A)) = batch_pre)) (PreH26 : ((Zlength (V)) = 512)) (PreH27 : ((Zlength (W)) = 512)) (PreH28 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH29 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH30 : ((Zlength (T)) = (512 - retval_2 ))) (PreH31 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH32 : ((retval_2 % ( 1 ) ) = 0)) (PreH33 : (vsetvl_rel 512 batch_pre retval_2 )) (PreH34 : (1 <= retval_2)) (PreH35 : (retval_2 <= batch_pre)) (PreH36 : (output_pre <> 0)) (PreH37 : (input_pre <> 0)) (PreH38 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH39 : ((batch_pre % ( 1 ) ) = 0)) (PreH40 : (0 <= batch_pre)) (PreH41 : (batch_pre <> 0)) (PreH42 : (0 < batch_pre)) (PreH43 : (batch_pre <= INT64_MAX)) (PreH44 : (input_pre <> 0)) (PreH45 : (output_pre <> 0)) (PreH46 : ((-128) <= Imin)) (PreH47 : (Imin <= 127)) (PreH48 : ((-128) <= Imax)) (PreH49 : (Imax <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "vinput" ) ) )
  **  ((( &( "vl" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (retval <= 512) ”
).

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_9_pure_split_goal_1 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (PreH1 : (vlmax <= UINT64_MAX)) (PreH2 : ((batch - retval ) <= UINT64_MAX)) (PreH3 : (retval <= UINT64_MAX)) (PreH4 : (vlmax >= 0)) (PreH5 : ((batch - retval ) >= 0)) (PreH6 : (retval >= 0)) (PreH7 : (((batch - retval ) % ( 1 ) ) = 0)) (PreH8 : ((retval % ( 1 ) ) = 0)) (PreH9 : (vsetvl_rel 512 batch retval )) (PreH10 : (1 <= retval)) (PreH11 : (retval <= batch)) (PreH12 : ((vlmax % ( 1 ) ) = 0)) (PreH13 : ((batch % ( 1 ) ) = 0)) (PreH14 : (0 <= 512)) (PreH15 : (0 <= k)) (PreH16 : (batch > 0)) (PreH17 : (k = (batch_pre - batch ))) (PreH18 : (0 <= batch)) (PreH19 : (batch <= batch_pre)) (PreH20 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH21 : (1 <= vlmax)) (PreH22 : (vlmax <= 512)) (PreH23 : (vlmax <= k)) (PreH24 : (vl_room 512 batch vlmax )) (PreH25 : ((Zlength (A)) = batch_pre)) (PreH26 : ((Zlength (V)) = 512)) (PreH27 : ((Zlength (W)) = 512)) (PreH28 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH29 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH30 : ((Zlength (T)) = (512 - retval_2 ))) (PreH31 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH32 : ((retval_2 % ( 1 ) ) = 0)) (PreH33 : (vsetvl_rel 512 batch_pre retval_2 )) (PreH34 : (1 <= retval_2)) (PreH35 : (retval_2 <= batch_pre)) (PreH36 : (output_pre <> 0)) (PreH37 : (input_pre <> 0)) (PreH38 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH39 : ((batch_pre % ( 1 ) ) = 0)) (PreH40 : (0 <= batch_pre)) (PreH41 : (batch_pre <> 0)) (PreH42 : (0 < batch_pre)) (PreH43 : (batch_pre <= INT64_MAX)) (PreH44 : (input_pre <> 0)) (PreH45 : (output_pre <> 0)) (PreH46 : ((-128) <= Imin)) (PreH47 : (Imin <= 127)) (PreH48 : ((-128) <= Imax)) (PreH49 : (Imax <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "vinput" ) ) )
  **  ((( &( "vl" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (retval <= 512) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_9_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (PreH1 : (vsetvl_rel 512 batch retval )) (PreH2 : (1 <= retval)) (PreH3 : (retval <= batch)) (PreH4 : ((vlmax % ( 1 ) ) = 0)) (PreH5 : ((batch % ( 1 ) ) = 0)) (PreH6 : (0 <= 512)) (PreH7 : (0 <= k)) (PreH8 : (batch > 0)) (PreH9 : (k = (batch_pre - batch ))) (PreH10 : (0 <= batch)) (PreH11 : (batch <= batch_pre)) (PreH12 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH13 : (1 <= vlmax)) (PreH14 : (vlmax <= 512)) (PreH15 : (vlmax <= k)) (PreH16 : (vl_room 512 batch vlmax )) (PreH17 : ((Zlength (A)) = batch_pre)) (PreH18 : ((Zlength (V)) = 512)) (PreH19 : ((Zlength (W)) = 512)) (PreH20 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH21 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH22 : ((Zlength (T)) = (512 - retval_2 ))) (PreH23 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH24 : ((retval_2 % ( 1 ) ) = 0)) (PreH25 : (vsetvl_rel 512 batch_pre retval_2 )) (PreH26 : (1 <= retval_2)) (PreH27 : (retval_2 <= batch_pre)) (PreH28 : (output_pre <> 0)) (PreH29 : (input_pre <> 0)) (PreH30 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH31 : ((batch_pre % ( 1 ) ) = 0)) (PreH32 : (0 <= batch_pre)) (PreH33 : (batch_pre <> 0)) (PreH34 : (0 < batch_pre)) (PreH35 : (batch_pre <= INT64_MAX)) (PreH36 : (input_pre <> 0)) (PreH37 : (output_pre <> 0)) (PreH38 : ((-128) <= Imin)) (PreH39 : (Imin <= 127)) (PreH40 : ((-128) <= Imax)) (PreH41 : (Imax <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "vinput" ) ) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= batch) ” 
  &&  “ (retval <= 512) ” 
  &&  “ (((batch - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch > 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 512) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 512 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 512) ” 
  &&  “ ((Zlength (W)) = 512) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ (mx_inv (sublist (0) (k) (A)) vlmax W ) ” 
  &&  “ ((Zlength (T)) = (512 - retval_2 )) ” 
  &&  “ (((batch_pre - retval_2 ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval_2 % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch_pre retval_2 ) ” 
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.undef_full &(( &( "vinput" ) )->ₛ "s") 512 )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_9 := xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_9_pure -> xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_9_aux.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_10_pure := 
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (512 - retval ))) (PreH2 : (((batch - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 512 batch retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch)) (PreH7 : ((vlmax % ( 1 ) ) = 0)) (PreH8 : ((batch % ( 1 ) ) = 0)) (PreH9 : (0 <= 512)) (PreH10 : (0 <= k)) (PreH11 : (batch > 0)) (PreH12 : (k = (batch_pre - batch ))) (PreH13 : (0 <= batch)) (PreH14 : (batch <= batch_pre)) (PreH15 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH16 : (1 <= vlmax)) (PreH17 : (vlmax <= 512)) (PreH18 : (vlmax <= k)) (PreH19 : (vl_room 512 batch vlmax )) (PreH20 : ((Zlength (A)) = batch_pre)) (PreH21 : ((Zlength (V)) = 512)) (PreH22 : ((Zlength (W)) = 512)) (PreH23 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH24 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH25 : ((Zlength (T)) = (512 - retval_2 ))) (PreH26 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH27 : ((retval_2 % ( 1 ) ) = 0)) (PreH28 : (vsetvl_rel 512 batch_pre retval_2 )) (PreH29 : (1 <= retval_2)) (PreH30 : (retval_2 <= batch_pre)) (PreH31 : (output_pre <> 0)) (PreH32 : (input_pre <> 0)) (PreH33 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH34 : ((batch_pre % ( 1 ) ) = 0)) (PreH35 : (0 <= batch_pre)) (PreH36 : (batch_pre <> 0)) (PreH37 : (0 < batch_pre)) (PreH38 : (batch_pre <= INT64_MAX)) (PreH39 : (input_pre <> 0)) (PreH40 : (output_pre <> 0)) (PreH41 : ((-128) <= Imin)) (PreH42 : (Imin <= 127)) (PreH43 : ((-128) <= Imax)) (PreH44 : (Imax <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "qcpv_t1" ) ) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 512 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  ((( &( "vl" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> (input + (retval * sizeof(CHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (( &( "vmin" ) ) = ( &( "vmin" ) )) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= 512) ”
) \/
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (T_2: (@list Z)) (PreH1 : (vlmax <= UINT64_MAX)) (PreH2 : ((batch - retval ) <= UINT64_MAX)) (PreH3 : (retval <= UINT64_MAX)) (PreH4 : (vlmax >= 0)) (PreH5 : ((batch - retval ) >= 0)) (PreH6 : (retval >= 0)) (PreH7 : ((Zlength (T_2)) = (512 - retval ))) (PreH8 : (((batch - retval ) % ( 1 ) ) = 0)) (PreH9 : ((retval % ( 1 ) ) = 0)) (PreH10 : (vsetvl_rel 512 batch retval )) (PreH11 : (1 <= retval)) (PreH12 : (retval <= batch)) (PreH13 : ((vlmax % ( 1 ) ) = 0)) (PreH14 : ((batch % ( 1 ) ) = 0)) (PreH15 : (0 <= 512)) (PreH16 : (0 <= k)) (PreH17 : (batch > 0)) (PreH18 : (k = (batch_pre - batch ))) (PreH19 : (0 <= batch)) (PreH20 : (batch <= batch_pre)) (PreH21 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH22 : (1 <= vlmax)) (PreH23 : (vlmax <= 512)) (PreH24 : (vlmax <= k)) (PreH25 : (vl_room 512 batch vlmax )) (PreH26 : ((Zlength (A)) = batch_pre)) (PreH27 : ((Zlength (V)) = 512)) (PreH28 : ((Zlength (W)) = 512)) (PreH29 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH30 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH31 : ((Zlength (T)) = (512 - retval_2 ))) (PreH32 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH33 : ((retval_2 % ( 1 ) ) = 0)) (PreH34 : (vsetvl_rel 512 batch_pre retval_2 )) (PreH35 : (1 <= retval_2)) (PreH36 : (retval_2 <= batch_pre)) (PreH37 : (output_pre <> 0)) (PreH38 : (input_pre <> 0)) (PreH39 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH40 : ((batch_pre % ( 1 ) ) = 0)) (PreH41 : (0 <= batch_pre)) (PreH42 : (batch_pre <> 0)) (PreH43 : (0 < batch_pre)) (PreH44 : (batch_pre <= INT64_MAX)) (PreH45 : (input_pre <> 0)) (PreH46 : (output_pre <> 0)) (PreH47 : ((-128) <= Imin)) (PreH48 : (Imin <= 127)) (PreH49 : ((-128) <= Imax)) (PreH50 : (Imax <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "qcpv_t1" ) ) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 512 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  ((( &( "vl" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> (input + (retval * sizeof(CHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (retval <= 512) ”
).

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_10_pure_split_goal_1 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (T_2: (@list Z)) (PreH1 : (vlmax <= UINT64_MAX)) (PreH2 : ((batch - retval ) <= UINT64_MAX)) (PreH3 : (retval <= UINT64_MAX)) (PreH4 : (vlmax >= 0)) (PreH5 : ((batch - retval ) >= 0)) (PreH6 : (retval >= 0)) (PreH7 : ((Zlength (T_2)) = (512 - retval ))) (PreH8 : (((batch - retval ) % ( 1 ) ) = 0)) (PreH9 : ((retval % ( 1 ) ) = 0)) (PreH10 : (vsetvl_rel 512 batch retval )) (PreH11 : (1 <= retval)) (PreH12 : (retval <= batch)) (PreH13 : ((vlmax % ( 1 ) ) = 0)) (PreH14 : ((batch % ( 1 ) ) = 0)) (PreH15 : (0 <= 512)) (PreH16 : (0 <= k)) (PreH17 : (batch > 0)) (PreH18 : (k = (batch_pre - batch ))) (PreH19 : (0 <= batch)) (PreH20 : (batch <= batch_pre)) (PreH21 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH22 : (1 <= vlmax)) (PreH23 : (vlmax <= 512)) (PreH24 : (vlmax <= k)) (PreH25 : (vl_room 512 batch vlmax )) (PreH26 : ((Zlength (A)) = batch_pre)) (PreH27 : ((Zlength (V)) = 512)) (PreH28 : ((Zlength (W)) = 512)) (PreH29 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH30 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH31 : ((Zlength (T)) = (512 - retval_2 ))) (PreH32 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH33 : ((retval_2 % ( 1 ) ) = 0)) (PreH34 : (vsetvl_rel 512 batch_pre retval_2 )) (PreH35 : (1 <= retval_2)) (PreH36 : (retval_2 <= batch_pre)) (PreH37 : (output_pre <> 0)) (PreH38 : (input_pre <> 0)) (PreH39 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH40 : ((batch_pre % ( 1 ) ) = 0)) (PreH41 : (0 <= batch_pre)) (PreH42 : (batch_pre <> 0)) (PreH43 : (0 < batch_pre)) (PreH44 : (batch_pre <= INT64_MAX)) (PreH45 : (input_pre <> 0)) (PreH46 : (output_pre <> 0)) (PreH47 : ((-128) <= Imin)) (PreH48 : (Imin <= 127)) (PreH49 : ((-128) <= Imax)) (PreH50 : (Imax <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "qcpv_t1" ) ) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 512 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  ((( &( "vl" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> (input + (retval * sizeof(CHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (retval <= 512) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_10_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (512 - retval ))) (PreH2 : (((batch - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 512 batch retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch)) (PreH7 : ((vlmax % ( 1 ) ) = 0)) (PreH8 : ((batch % ( 1 ) ) = 0)) (PreH9 : (0 <= 512)) (PreH10 : (0 <= k)) (PreH11 : (batch > 0)) (PreH12 : (k = (batch_pre - batch ))) (PreH13 : (0 <= batch)) (PreH14 : (batch <= batch_pre)) (PreH15 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH16 : (1 <= vlmax)) (PreH17 : (vlmax <= 512)) (PreH18 : (vlmax <= k)) (PreH19 : (vl_room 512 batch vlmax )) (PreH20 : ((Zlength (A)) = batch_pre)) (PreH21 : ((Zlength (V)) = 512)) (PreH22 : ((Zlength (W)) = 512)) (PreH23 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH24 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH25 : ((Zlength (T)) = (512 - retval_2 ))) (PreH26 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH27 : ((retval_2 % ( 1 ) ) = 0)) (PreH28 : (vsetvl_rel 512 batch_pre retval_2 )) (PreH29 : (1 <= retval_2)) (PreH30 : (retval_2 <= batch_pre)) (PreH31 : (output_pre <> 0)) (PreH32 : (input_pre <> 0)) (PreH33 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH34 : ((batch_pre % ( 1 ) ) = 0)) (PreH35 : (0 <= batch_pre)) (PreH36 : (batch_pre <> 0)) (PreH37 : (0 < batch_pre)) (PreH38 : (batch_pre <= INT64_MAX)) (PreH39 : (input_pre <> 0)) (PreH40 : (output_pre <> 0)) (PreH41 : ((-128) <= Imin)) (PreH42 : (Imin <= 127)) (PreH43 : ((-128) <= Imax)) (PreH44 : (Imax <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "qcpv_t1" ) ) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 512 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
|--
  “ (( &( "vmin" ) ) = ( &( "vmin" ) )) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= 512) ” 
  &&  “ ((Zlength (T_2)) = (512 - retval )) ” 
  &&  “ (((batch - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch > 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 512) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 512 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 512) ” 
  &&  “ ((Zlength (W)) = 512) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ (mx_inv (sublist (0) (k) (A)) vlmax W ) ” 
  &&  “ ((Zlength (T)) = (512 - retval_2 )) ” 
  &&  “ (((batch_pre - retval_2 ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval_2 % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch_pre retval_2 ) ” 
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.undef_full &(( &( "qcpv_t1" ) )->ₛ "s") 512 )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 512 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_10 := xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_10_pure -> xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_10_aux.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_11 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (512 - retval_2 ))) (PreH2 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH3 : ((retval_2 % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 512 batch retval_2 )) (PreH5 : (1 <= retval_2)) (PreH6 : (retval_2 <= batch)) (PreH7 : ((vlmax % ( 1 ) ) = 0)) (PreH8 : ((batch % ( 1 ) ) = 0)) (PreH9 : (0 <= 512)) (PreH10 : (0 <= k)) (PreH11 : (batch > 0)) (PreH12 : (k = (batch_pre - batch ))) (PreH13 : (0 <= batch)) (PreH14 : (batch <= batch_pre)) (PreH15 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH16 : (1 <= vlmax)) (PreH17 : (vlmax <= 512)) (PreH18 : (vlmax <= k)) (PreH19 : (vl_room 512 batch vlmax )) (PreH20 : ((Zlength (A)) = batch_pre)) (PreH21 : ((Zlength (V)) = 512)) (PreH22 : ((Zlength (W)) = 512)) (PreH23 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH24 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH25 : ((Zlength (T)) = (512 - retval ))) (PreH26 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH27 : ((retval % ( 1 ) ) = 0)) (PreH28 : (vsetvl_rel 512 batch_pre retval )) (PreH29 : (1 <= retval)) (PreH30 : (retval <= batch_pre)) (PreH31 : (output_pre <> 0)) (PreH32 : (input_pre <> 0)) (PreH33 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH34 : ((batch_pre % ( 1 ) ) = 0)) (PreH35 : (0 <= batch_pre)) (PreH36 : (batch_pre <> 0)) (PreH37 : (0 < batch_pre)) (PreH38 : (batch_pre <= INT64_MAX)) (PreH39 : (input_pre <> 0)) (PreH40 : (output_pre <> 0)) (PreH41 : ((-128) <= Imin)) (PreH42 : (Imin <= 127)) (PreH43 : ((-128) <= Imax)) (PreH44 : (Imax <= 127)) ,
  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 512 (app ((sublist (0) (retval_2) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  (CharArray.full &(( &( "qcpv_t1" ) )->ₛ "s") 512 (vmin_tu_list (retval_2) (V) ((app ((sublist (0) (retval_2) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
|--
  “ ((Zlength (T_2)) = (512 - retval_2 )) ” 
  &&  “ (((batch - retval_2 ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval_2 % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch retval_2 ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 <= batch) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch > 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 512) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 512 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 512) ” 
  &&  “ ((Zlength (W)) = 512) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ (mx_inv (sublist (0) (k) (A)) vlmax W ) ” 
  &&  “ ((Zlength (T)) = (512 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch_pre retval ) ” 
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.full &(( &( "qcpv_t1" ) )->ₛ "s") 512 (vmin_tu_list (retval_2) (V) ((app ((sublist (0) (retval_2) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.undef_full &(( &( "vmin" ) )->ₛ "s") 512 )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 512 (app ((sublist (0) (retval_2) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_12_pure := 
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (512 - retval ))) (PreH2 : (((batch - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 512 batch retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch)) (PreH7 : ((vlmax % ( 1 ) ) = 0)) (PreH8 : ((batch % ( 1 ) ) = 0)) (PreH9 : (0 <= 512)) (PreH10 : (0 <= k)) (PreH11 : (batch > 0)) (PreH12 : (k = (batch_pre - batch ))) (PreH13 : (0 <= batch)) (PreH14 : (batch <= batch_pre)) (PreH15 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH16 : (1 <= vlmax)) (PreH17 : (vlmax <= 512)) (PreH18 : (vlmax <= k)) (PreH19 : (vl_room 512 batch vlmax )) (PreH20 : ((Zlength (A)) = batch_pre)) (PreH21 : ((Zlength (V)) = 512)) (PreH22 : ((Zlength (W)) = 512)) (PreH23 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH24 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH25 : ((Zlength (T)) = (512 - retval_2 ))) (PreH26 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH27 : ((retval_2 % ( 1 ) ) = 0)) (PreH28 : (vsetvl_rel 512 batch_pre retval_2 )) (PreH29 : (1 <= retval_2)) (PreH30 : (retval_2 <= batch_pre)) (PreH31 : (output_pre <> 0)) (PreH32 : (input_pre <> 0)) (PreH33 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH34 : ((batch_pre % ( 1 ) ) = 0)) (PreH35 : (0 <= batch_pre)) (PreH36 : (batch_pre <> 0)) (PreH37 : (0 < batch_pre)) (PreH38 : (batch_pre <= INT64_MAX)) (PreH39 : (input_pre <> 0)) (PreH40 : (output_pre <> 0)) (PreH41 : ((-128) <= Imin)) (PreH42 : (Imin <= 127)) (PreH43 : ((-128) <= Imax)) (PreH44 : (Imax <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "qcpv_t2" ) ) )
  **  (CharArray.full &(( &( "qcpv_t1" ) )->ₛ "s") 512 (vmin_tu_list (retval) (V) ((app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 (vmin_tu_list (retval) (V) ((app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 512 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  ((( &( "vl" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> (input + (retval * sizeof(CHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (( &( "vmax" ) ) = ( &( "vmax" ) )) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= 512) ”
) \/
(
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (T_2: (@list Z)) (PreH1 : (vlmax <= UINT64_MAX)) (PreH2 : ((batch - retval ) <= UINT64_MAX)) (PreH3 : (retval <= UINT64_MAX)) (PreH4 : (vlmax >= 0)) (PreH5 : ((batch - retval ) >= 0)) (PreH6 : (retval >= 0)) (PreH7 : ((Zlength (T_2)) = (512 - retval ))) (PreH8 : (((batch - retval ) % ( 1 ) ) = 0)) (PreH9 : ((retval % ( 1 ) ) = 0)) (PreH10 : (vsetvl_rel 512 batch retval )) (PreH11 : (1 <= retval)) (PreH12 : (retval <= batch)) (PreH13 : ((vlmax % ( 1 ) ) = 0)) (PreH14 : ((batch % ( 1 ) ) = 0)) (PreH15 : (0 <= 512)) (PreH16 : (0 <= k)) (PreH17 : (batch > 0)) (PreH18 : (k = (batch_pre - batch ))) (PreH19 : (0 <= batch)) (PreH20 : (batch <= batch_pre)) (PreH21 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH22 : (1 <= vlmax)) (PreH23 : (vlmax <= 512)) (PreH24 : (vlmax <= k)) (PreH25 : (vl_room 512 batch vlmax )) (PreH26 : ((Zlength (A)) = batch_pre)) (PreH27 : ((Zlength (V)) = 512)) (PreH28 : ((Zlength (W)) = 512)) (PreH29 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH30 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH31 : ((Zlength (T)) = (512 - retval_2 ))) (PreH32 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH33 : ((retval_2 % ( 1 ) ) = 0)) (PreH34 : (vsetvl_rel 512 batch_pre retval_2 )) (PreH35 : (1 <= retval_2)) (PreH36 : (retval_2 <= batch_pre)) (PreH37 : (output_pre <> 0)) (PreH38 : (input_pre <> 0)) (PreH39 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH40 : ((batch_pre % ( 1 ) ) = 0)) (PreH41 : (0 <= batch_pre)) (PreH42 : (batch_pre <> 0)) (PreH43 : (0 < batch_pre)) (PreH44 : (batch_pre <= INT64_MAX)) (PreH45 : (input_pre <> 0)) (PreH46 : (output_pre <> 0)) (PreH47 : ((-128) <= Imin)) (PreH48 : (Imin <= 127)) (PreH49 : ((-128) <= Imax)) (PreH50 : (Imax <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "qcpv_t2" ) ) )
  **  (CharArray.full &(( &( "qcpv_t1" ) )->ₛ "s") 512 (vmin_tu_list (retval) (V) ((app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 (vmin_tu_list (retval) (V) ((app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 512 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  ((( &( "vl" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> (input + (retval * sizeof(CHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (retval <= 512) ”
).

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_12_pure_split_goal_1 := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (T_2: (@list Z)) (PreH1 : (vlmax <= UINT64_MAX)) (PreH2 : ((batch - retval ) <= UINT64_MAX)) (PreH3 : (retval <= UINT64_MAX)) (PreH4 : (vlmax >= 0)) (PreH5 : ((batch - retval ) >= 0)) (PreH6 : (retval >= 0)) (PreH7 : ((Zlength (T_2)) = (512 - retval ))) (PreH8 : (((batch - retval ) % ( 1 ) ) = 0)) (PreH9 : ((retval % ( 1 ) ) = 0)) (PreH10 : (vsetvl_rel 512 batch retval )) (PreH11 : (1 <= retval)) (PreH12 : (retval <= batch)) (PreH13 : ((vlmax % ( 1 ) ) = 0)) (PreH14 : ((batch % ( 1 ) ) = 0)) (PreH15 : (0 <= 512)) (PreH16 : (0 <= k)) (PreH17 : (batch > 0)) (PreH18 : (k = (batch_pre - batch ))) (PreH19 : (0 <= batch)) (PreH20 : (batch <= batch_pre)) (PreH21 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH22 : (1 <= vlmax)) (PreH23 : (vlmax <= 512)) (PreH24 : (vlmax <= k)) (PreH25 : (vl_room 512 batch vlmax )) (PreH26 : ((Zlength (A)) = batch_pre)) (PreH27 : ((Zlength (V)) = 512)) (PreH28 : ((Zlength (W)) = 512)) (PreH29 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH30 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH31 : ((Zlength (T)) = (512 - retval_2 ))) (PreH32 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH33 : ((retval_2 % ( 1 ) ) = 0)) (PreH34 : (vsetvl_rel 512 batch_pre retval_2 )) (PreH35 : (1 <= retval_2)) (PreH36 : (retval_2 <= batch_pre)) (PreH37 : (output_pre <> 0)) (PreH38 : (input_pre <> 0)) (PreH39 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH40 : ((batch_pre % ( 1 ) ) = 0)) (PreH41 : (0 <= batch_pre)) (PreH42 : (batch_pre <> 0)) (PreH43 : (0 < batch_pre)) (PreH44 : (batch_pre <= INT64_MAX)) (PreH45 : (input_pre <> 0)) (PreH46 : (output_pre <> 0)) (PreH47 : ((-128) <= Imin)) (PreH48 : (Imin <= 127)) (PreH49 : ((-128) <= Imax)) (PreH50 : (Imax <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "qcpv_t2" ) ) )
  **  (CharArray.full &(( &( "qcpv_t1" ) )->ₛ "s") 512 (vmin_tu_list (retval) (V) ((app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 (vmin_tu_list (retval) (V) ((app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 512 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  ((( &( "vl" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> (batch - retval ))
  **  ((( &( "input" ) )) # Ptr  |-> (input + (retval * sizeof(CHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (retval <= 512) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_12_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (512 - retval ))) (PreH2 : (((batch - retval ) % ( 1 ) ) = 0)) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 512 batch retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch)) (PreH7 : ((vlmax % ( 1 ) ) = 0)) (PreH8 : ((batch % ( 1 ) ) = 0)) (PreH9 : (0 <= 512)) (PreH10 : (0 <= k)) (PreH11 : (batch > 0)) (PreH12 : (k = (batch_pre - batch ))) (PreH13 : (0 <= batch)) (PreH14 : (batch <= batch_pre)) (PreH15 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH16 : (1 <= vlmax)) (PreH17 : (vlmax <= 512)) (PreH18 : (vlmax <= k)) (PreH19 : (vl_room 512 batch vlmax )) (PreH20 : ((Zlength (A)) = batch_pre)) (PreH21 : ((Zlength (V)) = 512)) (PreH22 : ((Zlength (W)) = 512)) (PreH23 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH24 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH25 : ((Zlength (T)) = (512 - retval_2 ))) (PreH26 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH27 : ((retval_2 % ( 1 ) ) = 0)) (PreH28 : (vsetvl_rel 512 batch_pre retval_2 )) (PreH29 : (1 <= retval_2)) (PreH30 : (retval_2 <= batch_pre)) (PreH31 : (output_pre <> 0)) (PreH32 : (input_pre <> 0)) (PreH33 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH34 : ((batch_pre % ( 1 ) ) = 0)) (PreH35 : (0 <= batch_pre)) (PreH36 : (batch_pre <> 0)) (PreH37 : (0 < batch_pre)) (PreH38 : (batch_pre <= INT64_MAX)) (PreH39 : (input_pre <> 0)) (PreH40 : (output_pre <> 0)) (PreH41 : ((-128) <= Imin)) (PreH42 : (Imin <= 127)) (PreH43 : ((-128) <= Imax)) (PreH44 : (Imax <= 127)) ,
  (UndefStructPredvint8m8_t ( &( "qcpv_t2" ) ) )
  **  (CharArray.full &(( &( "qcpv_t1" ) )->ₛ "s") 512 (vmin_tu_list (retval) (V) ((app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 (vmin_tu_list (retval) (V) ((app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 512 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
|--
  “ (( &( "vmax" ) ) = ( &( "vmax" ) )) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= 512) ” 
  &&  “ ((Zlength (T_2)) = (512 - retval )) ” 
  &&  “ (((batch - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch > 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 512) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 512 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 512) ” 
  &&  “ ((Zlength (W)) = 512) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ (mx_inv (sublist (0) (k) (A)) vlmax W ) ” 
  &&  “ ((Zlength (T)) = (512 - retval_2 )) ” 
  &&  “ (((batch_pre - retval_2 ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval_2 % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch_pre retval_2 ) ” 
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.undef_full &(( &( "qcpv_t2" ) )->ₛ "s") 512 )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 512 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  (CharArray.full &(( &( "qcpv_t1" ) )->ₛ "s") 512 (vmin_tu_list (retval) (V) ((app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 (vmin_tu_list (retval) (V) ((app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_12 := xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_12_pure -> xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_12_aux.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_13 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (retval_2: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (512 - retval_2 ))) (PreH2 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH3 : ((retval_2 % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 512 batch retval_2 )) (PreH5 : (1 <= retval_2)) (PreH6 : (retval_2 <= batch)) (PreH7 : ((vlmax % ( 1 ) ) = 0)) (PreH8 : ((batch % ( 1 ) ) = 0)) (PreH9 : (0 <= 512)) (PreH10 : (0 <= k)) (PreH11 : (batch > 0)) (PreH12 : (k = (batch_pre - batch ))) (PreH13 : (0 <= batch)) (PreH14 : (batch <= batch_pre)) (PreH15 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH16 : (1 <= vlmax)) (PreH17 : (vlmax <= 512)) (PreH18 : (vlmax <= k)) (PreH19 : (vl_room 512 batch vlmax )) (PreH20 : ((Zlength (A)) = batch_pre)) (PreH21 : ((Zlength (V)) = 512)) (PreH22 : ((Zlength (W)) = 512)) (PreH23 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH24 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH25 : ((Zlength (T)) = (512 - retval ))) (PreH26 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH27 : ((retval % ( 1 ) ) = 0)) (PreH28 : (vsetvl_rel 512 batch_pre retval )) (PreH29 : (1 <= retval)) (PreH30 : (retval <= batch_pre)) (PreH31 : (output_pre <> 0)) (PreH32 : (input_pre <> 0)) (PreH33 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH34 : ((batch_pre % ( 1 ) ) = 0)) (PreH35 : (0 <= batch_pre)) (PreH36 : (batch_pre <> 0)) (PreH37 : (0 < batch_pre)) (PreH38 : (batch_pre <= INT64_MAX)) (PreH39 : (input_pre <> 0)) (PreH40 : (output_pre <> 0)) (PreH41 : ((-128) <= Imin)) (PreH42 : (Imin <= 127)) (PreH43 : ((-128) <= Imax)) (PreH44 : (Imax <= 127)) ,
  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 512 (app ((sublist (0) (retval_2) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  (CharArray.full &(( &( "qcpv_t2" ) )->ₛ "s") 512 (vmax_tu_list (retval_2) (W) ((app ((sublist (0) (retval_2) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.full &(( &( "qcpv_t1" ) )->ₛ "s") 512 (vmin_tu_list (retval_2) (V) ((app ((sublist (0) (retval_2) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 (vmin_tu_list (retval_2) (V) ((app ((sublist (0) (retval_2) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
|--
  “ ((Zlength (T_2)) = (512 - retval_2 )) ” 
  &&  “ (((batch - retval_2 ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval_2 % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch retval_2 ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 <= batch) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch > 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 512) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 512 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 512) ” 
  &&  “ ((Zlength (W)) = 512) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ (mx_inv (sublist (0) (k) (A)) vlmax W ) ” 
  &&  “ ((Zlength (T)) = (512 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch_pre retval ) ” 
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.full &(( &( "qcpv_t2" ) )->ₛ "s") 512 (vmax_tu_list (retval_2) (W) ((app ((sublist (0) (retval_2) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.undef_full &(( &( "vmax" ) )->ₛ "s") 512 )
  **  (CharArray.full &(( &( "vinput" ) )->ₛ "s") 512 (app ((sublist (0) (retval_2) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)) )
  **  (CharArray.full &(( &( "qcpv_t1" ) )->ₛ "s") 512 (vmin_tu_list (retval_2) (V) ((app ((sublist (0) (retval_2) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 (vmin_tu_list (retval_2) (V) ((app ((sublist (0) (retval_2) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_2)))) )
  **  (CharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_14_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (PreH1 : (batch <= 0)) (PreH2 : (k = (batch_pre - batch ))) (PreH3 : (0 <= batch)) (PreH4 : (batch <= batch_pre)) (PreH5 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH6 : (1 <= vlmax)) (PreH7 : (vlmax <= 512)) (PreH8 : (vlmax <= k)) (PreH9 : (vl_room 512 batch vlmax )) (PreH10 : ((Zlength (A)) = batch_pre)) (PreH11 : ((Zlength (V)) = 512)) (PreH12 : ((Zlength (W)) = 512)) (PreH13 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH14 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH15 : ((Zlength (T)) = (512 - retval ))) (PreH16 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH17 : ((retval % ( 1 ) ) = 0)) (PreH18 : (vsetvl_rel 512 batch_pre retval )) (PreH19 : (1 <= retval)) (PreH20 : (retval <= batch_pre)) (PreH21 : (output_pre <> 0)) (PreH22 : (input_pre <> 0)) (PreH23 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH24 : ((batch_pre % ( 1 ) ) = 0)) (PreH25 : (0 <= batch_pre)) (PreH26 : (batch_pre <> 0)) (PreH27 : (0 < batch_pre)) (PreH28 : (batch_pre <= INT64_MAX)) (PreH29 : (input_pre <> 0)) (PreH30 : (output_pre <> 0)) (PreH31 : ((-128) <= Imin)) (PreH32 : (Imin <= 127)) (PreH33 : ((-128) <= Imax)) (PreH34 : (Imax <= 127)) ,
  (UndefStructPredvint8m1_t ( &( "min" ) ) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (1 = 1) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_14_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (PreH1 : (batch <= 0)) (PreH2 : (k = (batch_pre - batch ))) (PreH3 : (0 <= batch)) (PreH4 : (batch <= batch_pre)) (PreH5 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH6 : (1 <= vlmax)) (PreH7 : (vlmax <= 512)) (PreH8 : (vlmax <= k)) (PreH9 : (vl_room 512 batch vlmax )) (PreH10 : ((Zlength (A)) = batch_pre)) (PreH11 : ((Zlength (V)) = 512)) (PreH12 : ((Zlength (W)) = 512)) (PreH13 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH14 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH15 : ((Zlength (T)) = (512 - retval ))) (PreH16 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH17 : ((retval % ( 1 ) ) = 0)) (PreH18 : (vsetvl_rel 512 batch_pre retval )) (PreH19 : (1 <= retval)) (PreH20 : (retval <= batch_pre)) (PreH21 : (output_pre <> 0)) (PreH22 : (input_pre <> 0)) (PreH23 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH24 : ((batch_pre % ( 1 ) ) = 0)) (PreH25 : (0 <= batch_pre)) (PreH26 : (batch_pre <> 0)) (PreH27 : (0 < batch_pre)) (PreH28 : (batch_pre <= INT64_MAX)) (PreH29 : (input_pre <> 0)) (PreH30 : (output_pre <> 0)) (PreH31 : ((-128) <= Imin)) (PreH32 : (Imin <= 127)) (PreH33 : ((-128) <= Imax)) (PreH34 : (Imax <= 127)) ,
  (UndefStructPredvint8m1_t ( &( "min" ) ) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
|--
  “ (1 = 1) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch <= 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 512) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 512 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 512) ” 
  &&  “ ((Zlength (W)) = 512) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ (mx_inv (sublist (0) (k) (A)) vlmax W ) ” 
  &&  “ ((Zlength (T)) = (512 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch_pre retval ) ” 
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  ((output_pre) # Char  |-> Imin)
  **  (CharArray.undef_full &(( &( "min" ) )->ₛ "s") 64 )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_14 := xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_14_pure -> xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_14_aux.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_15_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (64 - 1 ))) (PreH2 : ((vlmax % ( 1 ) ) = 0)) (PreH3 : ((batch % ( 1 ) ) = 0)) (PreH4 : (0 <= 512)) (PreH5 : (0 <= k)) (PreH6 : (batch <= 0)) (PreH7 : (k = (batch_pre - batch ))) (PreH8 : (0 <= batch)) (PreH9 : (batch <= batch_pre)) (PreH10 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH11 : (1 <= vlmax)) (PreH12 : (vlmax <= 512)) (PreH13 : (vlmax <= k)) (PreH14 : (vl_room 512 batch vlmax )) (PreH15 : ((Zlength (A)) = batch_pre)) (PreH16 : ((Zlength (V)) = 512)) (PreH17 : ((Zlength (W)) = 512)) (PreH18 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH19 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH20 : ((Zlength (T)) = (512 - retval ))) (PreH21 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH22 : ((retval % ( 1 ) ) = 0)) (PreH23 : (vsetvl_rel 512 batch_pre retval )) (PreH24 : (1 <= retval)) (PreH25 : (retval <= batch_pre)) (PreH26 : (output_pre <> 0)) (PreH27 : (input_pre <> 0)) (PreH28 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH29 : ((batch_pre % ( 1 ) ) = 0)) (PreH30 : (0 <= batch_pre)) (PreH31 : (batch_pre <> 0)) (PreH32 : (0 < batch_pre)) (PreH33 : (batch_pre <= INT64_MAX)) (PreH34 : (input_pre <> 0)) (PreH35 : (output_pre <> 0)) (PreH36 : ((-128) <= Imin)) (PreH37 : (Imin <= 127)) (PreH38 : ((-128) <= Imax)) (PreH39 : (Imax <= 127)) ,
  (UndefStructPredvint8m1_t ( &( "max" ) ) )
  **  ((output_pre) # Char  |-> Imin)
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 64 (cons (Imin) (T_2)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (1 = 1) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_15_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (64 - 1 ))) (PreH2 : ((vlmax % ( 1 ) ) = 0)) (PreH3 : ((batch % ( 1 ) ) = 0)) (PreH4 : (0 <= 512)) (PreH5 : (0 <= k)) (PreH6 : (batch <= 0)) (PreH7 : (k = (batch_pre - batch ))) (PreH8 : (0 <= batch)) (PreH9 : (batch <= batch_pre)) (PreH10 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH11 : (1 <= vlmax)) (PreH12 : (vlmax <= 512)) (PreH13 : (vlmax <= k)) (PreH14 : (vl_room 512 batch vlmax )) (PreH15 : ((Zlength (A)) = batch_pre)) (PreH16 : ((Zlength (V)) = 512)) (PreH17 : ((Zlength (W)) = 512)) (PreH18 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH19 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH20 : ((Zlength (T)) = (512 - retval ))) (PreH21 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH22 : ((retval % ( 1 ) ) = 0)) (PreH23 : (vsetvl_rel 512 batch_pre retval )) (PreH24 : (1 <= retval)) (PreH25 : (retval <= batch_pre)) (PreH26 : (output_pre <> 0)) (PreH27 : (input_pre <> 0)) (PreH28 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH29 : ((batch_pre % ( 1 ) ) = 0)) (PreH30 : (0 <= batch_pre)) (PreH31 : (batch_pre <> 0)) (PreH32 : (0 < batch_pre)) (PreH33 : (batch_pre <= INT64_MAX)) (PreH34 : (input_pre <> 0)) (PreH35 : (output_pre <> 0)) (PreH36 : ((-128) <= Imin)) (PreH37 : (Imin <= 127)) (PreH38 : ((-128) <= Imax)) (PreH39 : (Imax <= 127)) ,
  (UndefStructPredvint8m1_t ( &( "max" ) ) )
  **  ((output_pre) # Char  |-> Imin)
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 64 (cons (Imin) (T_2)) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
|--
  “ (1 = 1) ” 
  &&  “ (0 <= 64) ” 
  &&  “ ((Zlength (T_2)) = (64 - 1 )) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch <= 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 512) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 512 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 512) ” 
  &&  “ ((Zlength (W)) = 512) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ (mx_inv (sublist (0) (k) (A)) vlmax W ) ” 
  &&  “ ((Zlength (T)) = (512 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch_pre retval ) ” 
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.undef_full &(( &( "max" ) )->ₛ "s") 64 )
  **  ((output_pre) # Char  |-> Imin)
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 64 (cons (Imin) (T_2)) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_15 := xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_15_pure -> xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_15_aux.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_16_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (PreH1 : ((Zlength (T_3)) = (64 - 1 ))) (PreH2 : (0 <= 64)) (PreH3 : ((Zlength (T_2)) = (64 - 1 ))) (PreH4 : ((vlmax % ( 1 ) ) = 0)) (PreH5 : ((batch % ( 1 ) ) = 0)) (PreH6 : (0 <= 512)) (PreH7 : (0 <= k)) (PreH8 : (batch <= 0)) (PreH9 : (k = (batch_pre - batch ))) (PreH10 : (0 <= batch)) (PreH11 : (batch <= batch_pre)) (PreH12 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH13 : (1 <= vlmax)) (PreH14 : (vlmax <= 512)) (PreH15 : (vlmax <= k)) (PreH16 : (vl_room 512 batch vlmax )) (PreH17 : ((Zlength (A)) = batch_pre)) (PreH18 : ((Zlength (V)) = 512)) (PreH19 : ((Zlength (W)) = 512)) (PreH20 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH21 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH22 : ((Zlength (T)) = (512 - retval ))) (PreH23 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH24 : ((retval % ( 1 ) ) = 0)) (PreH25 : (vsetvl_rel 512 batch_pre retval )) (PreH26 : (1 <= retval)) (PreH27 : (retval <= batch_pre)) (PreH28 : (output_pre <> 0)) (PreH29 : (input_pre <> 0)) (PreH30 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH31 : ((batch_pre % ( 1 ) ) = 0)) (PreH32 : (0 <= batch_pre)) (PreH33 : (batch_pre <> 0)) (PreH34 : (0 < batch_pre)) (PreH35 : (batch_pre <= INT64_MAX)) (PreH36 : (input_pre <> 0)) (PreH37 : (output_pre <> 0)) (PreH38 : ((-128) <= Imin)) (PreH39 : (Imin <= 127)) (PreH40 : ((-128) <= Imax)) (PreH41 : (Imax <= 127)) ,
  (UndefStructPredvint8m1_t ( &( "qcpv_t3" ) ) )
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "max" ) )->ₛ "s") 64 (cons (Imax) (T_3)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 64 (cons (Imin) (T_2)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 < vlmax) ” 
  &&  “ (vlmax <= 512) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_16_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (PreH1 : ((Zlength (T_3)) = (64 - 1 ))) (PreH2 : (0 <= 64)) (PreH3 : ((Zlength (T_2)) = (64 - 1 ))) (PreH4 : ((vlmax % ( 1 ) ) = 0)) (PreH5 : ((batch % ( 1 ) ) = 0)) (PreH6 : (0 <= 512)) (PreH7 : (0 <= k)) (PreH8 : (batch <= 0)) (PreH9 : (k = (batch_pre - batch ))) (PreH10 : (0 <= batch)) (PreH11 : (batch <= batch_pre)) (PreH12 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH13 : (1 <= vlmax)) (PreH14 : (vlmax <= 512)) (PreH15 : (vlmax <= k)) (PreH16 : (vl_room 512 batch vlmax )) (PreH17 : ((Zlength (A)) = batch_pre)) (PreH18 : ((Zlength (V)) = 512)) (PreH19 : ((Zlength (W)) = 512)) (PreH20 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH21 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH22 : ((Zlength (T)) = (512 - retval ))) (PreH23 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH24 : ((retval % ( 1 ) ) = 0)) (PreH25 : (vsetvl_rel 512 batch_pre retval )) (PreH26 : (1 <= retval)) (PreH27 : (retval <= batch_pre)) (PreH28 : (output_pre <> 0)) (PreH29 : (input_pre <> 0)) (PreH30 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH31 : ((batch_pre % ( 1 ) ) = 0)) (PreH32 : (0 <= batch_pre)) (PreH33 : (batch_pre <> 0)) (PreH34 : (0 < batch_pre)) (PreH35 : (batch_pre <= INT64_MAX)) (PreH36 : (input_pre <> 0)) (PreH37 : (output_pre <> 0)) (PreH38 : ((-128) <= Imin)) (PreH39 : (Imin <= 127)) (PreH40 : ((-128) <= Imax)) (PreH41 : (Imax <= 127)) ,
  (UndefStructPredvint8m1_t ( &( "qcpv_t3" ) ) )
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "max" ) )->ₛ "s") 64 (cons (Imax) (T_3)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 64 (cons (Imin) (T_2)) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
|--
  “ (0 < vlmax) ” 
  &&  “ (vlmax <= 512) ” 
  &&  “ ((Zlength (T_3)) = (64 - 1 )) ” 
  &&  “ (0 <= 64) ” 
  &&  “ ((Zlength (T_2)) = (64 - 1 )) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch <= 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 512) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 512 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 512) ” 
  &&  “ ((Zlength (W)) = 512) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ (mx_inv (sublist (0) (k) (A)) vlmax W ) ” 
  &&  “ ((Zlength (T)) = (512 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch_pre retval ) ” 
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.undef_full &(( &( "qcpv_t3" ) )->ₛ "s") 64 )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 64 (cons (Imin) (T_2)) )
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "max" ) )->ₛ "s") 64 (cons (Imax) (T_3)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_16 := xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_16_pure -> xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_16_aux.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_17 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (T_4: (@list Z)) (PreH1 : ((Zlength (T_4)) = (64 - 1 ))) (PreH2 : ((Zlength (T_3)) = (64 - 1 ))) (PreH3 : (0 <= 64)) (PreH4 : ((Zlength (T_2)) = (64 - 1 ))) (PreH5 : ((vlmax % ( 1 ) ) = 0)) (PreH6 : ((batch % ( 1 ) ) = 0)) (PreH7 : (0 <= 512)) (PreH8 : (0 <= k)) (PreH9 : (batch <= 0)) (PreH10 : (k = (batch_pre - batch ))) (PreH11 : (0 <= batch)) (PreH12 : (batch <= batch_pre)) (PreH13 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH14 : (1 <= vlmax)) (PreH15 : (vlmax <= 512)) (PreH16 : (vlmax <= k)) (PreH17 : (vl_room 512 batch vlmax )) (PreH18 : ((Zlength (A)) = batch_pre)) (PreH19 : ((Zlength (V)) = 512)) (PreH20 : ((Zlength (W)) = 512)) (PreH21 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH22 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH23 : ((Zlength (T)) = (512 - retval ))) (PreH24 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH25 : ((retval % ( 1 ) ) = 0)) (PreH26 : (vsetvl_rel 512 batch_pre retval )) (PreH27 : (1 <= retval)) (PreH28 : (retval <= batch_pre)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH32 : ((batch_pre % ( 1 ) ) = 0)) (PreH33 : (0 <= batch_pre)) (PreH34 : (batch_pre <> 0)) (PreH35 : (0 < batch_pre)) (PreH36 : (batch_pre <= INT64_MAX)) (PreH37 : (input_pre <> 0)) (PreH38 : (output_pre <> 0)) (PreH39 : ((-128) <= Imin)) (PreH40 : (Imin <= 127)) (PreH41 : ((-128) <= Imax)) (PreH42 : (Imax <= 127)) ,
  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 64 (cons (Imin) (T_2)) )
  **  (CharArray.full &(( &( "qcpv_t3" ) )->ₛ "s") 64 (cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4)) )
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "max" ) )->ₛ "s") 64 (cons (Imax) (T_3)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
|--
  “ ((Zlength (T_4)) = (64 - 1 )) ” 
  &&  “ ((Zlength (T_3)) = (64 - 1 )) ” 
  &&  “ (0 <= 64) ” 
  &&  “ ((Zlength (T_2)) = (64 - 1 )) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch <= 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 512) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 512 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 512) ” 
  &&  “ ((Zlength (W)) = 512) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ (mx_inv (sublist (0) (k) (A)) vlmax W ) ” 
  &&  “ ((Zlength (T)) = (512 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch_pre retval ) ” 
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.full &(( &( "qcpv_t3" ) )->ₛ "s") 64 (cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4)) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 64 (cons (Imin) (T_2)) )
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "max" ) )->ₛ "s") 64 (cons (Imax) (T_3)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_18 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (T_4: (@list Z)) (retval_2: Z) (PreH1 : (retval_2 = (Znth (0) ((cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4))) (0)))) (PreH2 : ((Zlength (T_4)) = (64 - 1 ))) (PreH3 : ((Zlength (T_3)) = (64 - 1 ))) (PreH4 : (0 <= 64)) (PreH5 : ((Zlength (T_2)) = (64 - 1 ))) (PreH6 : ((vlmax % ( 1 ) ) = 0)) (PreH7 : ((batch % ( 1 ) ) = 0)) (PreH8 : (0 <= 512)) (PreH9 : (0 <= k)) (PreH10 : (batch <= 0)) (PreH11 : (k = (batch_pre - batch ))) (PreH12 : (0 <= batch)) (PreH13 : (batch <= batch_pre)) (PreH14 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH15 : (1 <= vlmax)) (PreH16 : (vlmax <= 512)) (PreH17 : (vlmax <= k)) (PreH18 : (vl_room 512 batch vlmax )) (PreH19 : ((Zlength (A)) = batch_pre)) (PreH20 : ((Zlength (V)) = 512)) (PreH21 : ((Zlength (W)) = 512)) (PreH22 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH23 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH24 : ((Zlength (T)) = (512 - retval ))) (PreH25 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH26 : ((retval % ( 1 ) ) = 0)) (PreH27 : (vsetvl_rel 512 batch_pre retval )) (PreH28 : (1 <= retval)) (PreH29 : (retval <= batch_pre)) (PreH30 : (output_pre <> 0)) (PreH31 : (input_pre <> 0)) (PreH32 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH33 : ((batch_pre % ( 1 ) ) = 0)) (PreH34 : (0 <= batch_pre)) (PreH35 : (batch_pre <> 0)) (PreH36 : (0 < batch_pre)) (PreH37 : (batch_pre <= INT64_MAX)) (PreH38 : (input_pre <> 0)) (PreH39 : (output_pre <> 0)) (PreH40 : ((-128) <= Imin)) (PreH41 : (Imin <= 127)) (PreH42 : ((-128) <= Imax)) (PreH43 : (Imax <= 127)) ,
  (CharArray.full &(( &( "qcpv_t3" ) )->ₛ "s") 64 (cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4)) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 64 (cons (Imin) (T_2)) )
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "max" ) )->ₛ "s") 64 (cons (Imax) (T_3)) )
  **  ((output_pre) # Char  |-> Imin)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
|--
  “ (retval_2 = (Znth (0) ((cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4))) (0))) ” 
  &&  “ ((Zlength (T_4)) = (64 - 1 )) ” 
  &&  “ ((Zlength (T_3)) = (64 - 1 )) ” 
  &&  “ (0 <= 64) ” 
  &&  “ ((Zlength (T_2)) = (64 - 1 )) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch <= 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 512) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 512 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 512) ” 
  &&  “ ((Zlength (W)) = 512) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ (mx_inv (sublist (0) (k) (A)) vlmax W ) ” 
  &&  “ ((Zlength (T)) = (512 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch_pre retval ) ” 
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (((output_pre + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.full &(( &( "qcpv_t3" ) )->ₛ "s") 64 (cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4)) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 64 (cons (Imin) (T_2)) )
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "max" ) )->ₛ "s") 64 (cons (Imax) (T_3)) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_19_pure := 
forall (params_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (T_4: (@list Z)) (retval_2: Z) (PreH1 : (retval_2 = (Znth (0) ((cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4))) (0)))) (PreH2 : ((Zlength (T_4)) = (64 - 1 ))) (PreH3 : ((Zlength (T_3)) = (64 - 1 ))) (PreH4 : (0 <= 64)) (PreH5 : ((Zlength (T_2)) = (64 - 1 ))) (PreH6 : ((vlmax % ( 1 ) ) = 0)) (PreH7 : ((batch % ( 1 ) ) = 0)) (PreH8 : (0 <= 512)) (PreH9 : (0 <= k)) (PreH10 : (batch <= 0)) (PreH11 : (k = (batch_pre - batch ))) (PreH12 : (0 <= batch)) (PreH13 : (batch <= batch_pre)) (PreH14 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH15 : (1 <= vlmax)) (PreH16 : (vlmax <= 512)) (PreH17 : (vlmax <= k)) (PreH18 : (vl_room 512 batch vlmax )) (PreH19 : ((Zlength (A)) = batch_pre)) (PreH20 : ((Zlength (V)) = 512)) (PreH21 : ((Zlength (W)) = 512)) (PreH22 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH23 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH24 : ((Zlength (T)) = (512 - retval ))) (PreH25 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH26 : ((retval % ( 1 ) ) = 0)) (PreH27 : (vsetvl_rel 512 batch_pre retval )) (PreH28 : (1 <= retval)) (PreH29 : (retval <= batch_pre)) (PreH30 : (output_pre <> 0)) (PreH31 : (input_pre <> 0)) (PreH32 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH33 : ((batch_pre % ( 1 ) ) = 0)) (PreH34 : (0 <= batch_pre)) (PreH35 : (batch_pre <> 0)) (PreH36 : (0 < batch_pre)) (PreH37 : (batch_pre <= INT64_MAX)) (PreH38 : (input_pre <> 0)) (PreH39 : (output_pre <> 0)) (PreH40 : ((-128) <= Imin)) (PreH41 : (Imin <= 127)) (PreH42 : ((-128) <= Imax)) (PreH43 : (Imax <= 127)) ,
  (UndefStructPredvint8m1_t ( &( "qcpv_t4" ) ) )
  **  (((output_pre + (0 * sizeof(CHAR)))) # Char  |-> retval_2)
  **  (CharArray.full &(( &( "qcpv_t3" ) )->ₛ "s") 64 (cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4)) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 64 (cons (Imin) (T_2)) )
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "max" ) )->ₛ "s") 64 (cons (Imax) (T_3)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "vlmax" ) )) # UInt64  |-> vlmax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 < vlmax) ” 
  &&  “ (vlmax <= 512) ”
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_19_aux := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (T_4: (@list Z)) (retval_2: Z) (PreH1 : (retval_2 = (Znth (0) ((cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4))) (0)))) (PreH2 : ((Zlength (T_4)) = (64 - 1 ))) (PreH3 : ((Zlength (T_3)) = (64 - 1 ))) (PreH4 : (0 <= 64)) (PreH5 : ((Zlength (T_2)) = (64 - 1 ))) (PreH6 : ((vlmax % ( 1 ) ) = 0)) (PreH7 : ((batch % ( 1 ) ) = 0)) (PreH8 : (0 <= 512)) (PreH9 : (0 <= k)) (PreH10 : (batch <= 0)) (PreH11 : (k = (batch_pre - batch ))) (PreH12 : (0 <= batch)) (PreH13 : (batch <= batch_pre)) (PreH14 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH15 : (1 <= vlmax)) (PreH16 : (vlmax <= 512)) (PreH17 : (vlmax <= k)) (PreH18 : (vl_room 512 batch vlmax )) (PreH19 : ((Zlength (A)) = batch_pre)) (PreH20 : ((Zlength (V)) = 512)) (PreH21 : ((Zlength (W)) = 512)) (PreH22 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH23 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH24 : ((Zlength (T)) = (512 - retval ))) (PreH25 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH26 : ((retval % ( 1 ) ) = 0)) (PreH27 : (vsetvl_rel 512 batch_pre retval )) (PreH28 : (1 <= retval)) (PreH29 : (retval <= batch_pre)) (PreH30 : (output_pre <> 0)) (PreH31 : (input_pre <> 0)) (PreH32 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH33 : ((batch_pre % ( 1 ) ) = 0)) (PreH34 : (0 <= batch_pre)) (PreH35 : (batch_pre <> 0)) (PreH36 : (0 < batch_pre)) (PreH37 : (batch_pre <= INT64_MAX)) (PreH38 : (input_pre <> 0)) (PreH39 : (output_pre <> 0)) (PreH40 : ((-128) <= Imin)) (PreH41 : (Imin <= 127)) (PreH42 : ((-128) <= Imax)) (PreH43 : (Imax <= 127)) ,
  (UndefStructPredvint8m1_t ( &( "qcpv_t4" ) ) )
  **  (((output_pre + (0 * sizeof(CHAR)))) # Char  |-> retval_2)
  **  (CharArray.full &(( &( "qcpv_t3" ) )->ₛ "s") 64 (cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4)) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 64 (cons (Imin) (T_2)) )
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full &(( &( "max" ) )->ₛ "s") 64 (cons (Imax) (T_3)) )
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
|--
  “ (0 < vlmax) ” 
  &&  “ (vlmax <= 512) ” 
  &&  “ (retval_2 = (Znth (0) ((cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4))) (0))) ” 
  &&  “ ((Zlength (T_4)) = (64 - 1 )) ” 
  &&  “ ((Zlength (T_3)) = (64 - 1 )) ” 
  &&  “ (0 <= 64) ” 
  &&  “ ((Zlength (T_2)) = (64 - 1 )) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch <= 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 512) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 512 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 512) ” 
  &&  “ ((Zlength (W)) = 512) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ (mx_inv (sublist (0) (k) (A)) vlmax W ) ” 
  &&  “ ((Zlength (T)) = (512 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch_pre retval ) ” 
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.undef_full &(( &( "qcpv_t4" ) )->ₛ "s") 64 )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  (CharArray.full &(( &( "max" ) )->ₛ "s") 64 (cons (Imax) (T_3)) )
  **  (((output_pre + (0 * sizeof(CHAR)))) # Char  |-> retval_2)
  **  (CharArray.full &(( &( "qcpv_t3" ) )->ₛ "s") 64 (cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4)) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 64 (cons (Imin) (T_2)) )
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_19 := xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_19_pure -> xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_19_aux.

Definition xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_20 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (Imax: Z) (Imin: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (W: (@list Z)) (V: (@list Z)) (vlmax: Z) (input: Z) (batch: Z) (k: Z) (T_2: (@list Z)) (T_3: (@list Z)) (T_4: (@list Z)) (retval_2: Z) (T_5: (@list Z)) (PreH1 : ((Zlength (T_5)) = (64 - 1 ))) (PreH2 : (retval_2 = (Znth (0) ((cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4))) (0)))) (PreH3 : ((Zlength (T_4)) = (64 - 1 ))) (PreH4 : ((Zlength (T_3)) = (64 - 1 ))) (PreH5 : (0 <= 64)) (PreH6 : ((Zlength (T_2)) = (64 - 1 ))) (PreH7 : ((vlmax % ( 1 ) ) = 0)) (PreH8 : ((batch % ( 1 ) ) = 0)) (PreH9 : (0 <= 512)) (PreH10 : (0 <= k)) (PreH11 : (batch <= 0)) (PreH12 : (k = (batch_pre - batch ))) (PreH13 : (0 <= batch)) (PreH14 : (batch <= batch_pre)) (PreH15 : (input = (input_pre + (k * sizeof(CHAR))))) (PreH16 : (1 <= vlmax)) (PreH17 : (vlmax <= 512)) (PreH18 : (vlmax <= k)) (PreH19 : (vl_room 512 batch vlmax )) (PreH20 : ((Zlength (A)) = batch_pre)) (PreH21 : ((Zlength (V)) = 512)) (PreH22 : ((Zlength (W)) = 512)) (PreH23 : (mn_inv (sublist (0) (k) (A)) vlmax V )) (PreH24 : (mx_inv (sublist (0) (k) (A)) vlmax W )) (PreH25 : ((Zlength (T)) = (512 - retval ))) (PreH26 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH27 : ((retval % ( 1 ) ) = 0)) (PreH28 : (vsetvl_rel 512 batch_pre retval )) (PreH29 : (1 <= retval)) (PreH30 : (retval <= batch_pre)) (PreH31 : (output_pre <> 0)) (PreH32 : (input_pre <> 0)) (PreH33 : ((batch_pre % ( sizeof(CHAR) ) ) = 0)) (PreH34 : ((batch_pre % ( 1 ) ) = 0)) (PreH35 : (0 <= batch_pre)) (PreH36 : (batch_pre <> 0)) (PreH37 : (0 < batch_pre)) (PreH38 : (batch_pre <= INT64_MAX)) (PreH39 : (input_pre <> 0)) (PreH40 : (output_pre <> 0)) (PreH41 : ((-128) <= Imin)) (PreH42 : (Imin <= 127)) (PreH43 : ((-128) <= Imax)) (PreH44 : (Imax <= 127)) ,
  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  (CharArray.full &(( &( "max" ) )->ₛ "s") 64 (cons (Imax) (T_3)) )
  **  (CharArray.full &(( &( "qcpv_t4" ) )->ₛ "s") 64 (cons ((rmax_fold ((Znth (0) ((cons (Imax) (T_3))) (0))) ((sublist (0) (vlmax) (W))))) (T_5)) )
  **  (((output_pre + (0 * sizeof(CHAR)))) # Char  |-> retval_2)
  **  (CharArray.full &(( &( "qcpv_t3" ) )->ₛ "s") 64 (cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4)) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 64 (cons (Imin) (T_2)) )
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
|--
  “ ((Zlength (T_5)) = (64 - 1 )) ” 
  &&  “ (retval_2 = (Znth (0) ((cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4))) (0))) ” 
  &&  “ ((Zlength (T_4)) = (64 - 1 )) ” 
  &&  “ ((Zlength (T_3)) = (64 - 1 )) ” 
  &&  “ (0 <= 64) ” 
  &&  “ ((Zlength (T_2)) = (64 - 1 )) ” 
  &&  “ ((vlmax % ( 1 ) ) = 0) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch <= 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (batch <= batch_pre) ” 
  &&  “ (input = (input_pre + (k * sizeof(CHAR)))) ” 
  &&  “ (1 <= vlmax) ” 
  &&  “ (vlmax <= 512) ” 
  &&  “ (vlmax <= k) ” 
  &&  “ (vl_room 512 batch vlmax ) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((Zlength (V)) = 512) ” 
  &&  “ ((Zlength (W)) = 512) ” 
  &&  “ (mn_inv (sublist (0) (k) (A)) vlmax V ) ” 
  &&  “ (mx_inv (sublist (0) (k) (A)) vlmax W ) ” 
  &&  “ ((Zlength (T)) = (512 - retval )) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 512 batch_pre retval ) ” 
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
  &&  “ ((-128) <= Imin) ” 
  &&  “ (Imin <= 127) ” 
  &&  “ ((-128) <= Imax) ” 
  &&  “ (Imax <= 127) ”
  &&  (CharArray.full &(( &( "qcpv_t4" ) )->ₛ "s") 64 (cons ((rmax_fold ((Znth (0) ((cons (Imax) (T_3))) (0))) ((sublist (0) (vlmax) (W))))) (T_5)) )
  **  (CharArray.full &(( &( "vmax" ) )->ₛ "s") 512 W )
  **  (CharArray.full &(( &( "max" ) )->ₛ "s") 64 (cons (Imax) (T_3)) )
  **  (((output_pre + (0 * sizeof(CHAR)))) # Char  |-> retval_2)
  **  (CharArray.full &(( &( "qcpv_t3" ) )->ₛ "s") 64 (cons ((rmin_fold ((Znth (0) ((cons (Imin) (T_2))) (0))) ((sublist (0) (vlmax) (V))))) (T_4)) )
  **  (CharArray.full &(( &( "vmin" ) )->ₛ "s") 512 V )
  **  (CharArray.full &(( &( "min" ) )->ₛ "s") 64 (cons (Imin) (T_2)) )
  **  (((output_pre + (1 * sizeof(CHAR)))) # Char  |-> Imax)
  **  (CharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (CharArray.full input batch (sublist (k) (batch_pre) (A)) )
.

Module Type VC_Correct.

Include rvv_char_Strategy_Correct.
Include mod1_Strategy_Correct.

Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_1 : xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_1.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_2 : xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_2.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_3 : xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_3.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_4 : xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_4.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_5 : xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_5.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_6 : xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_6.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_7 : xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_7.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_8 : xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_8.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_9 : xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_9.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_10 : xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_10.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_11 : xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_11.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_12 : xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_12.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_13 : xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_13.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_14 : xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_14.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_15 : xnn_s8_rminmax_ukernel__rvv_u8v_safety_wit_15.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_entail_wit_1 : xnn_s8_rminmax_ukernel__rvv_u8v_entail_wit_1.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_entail_wit_2 : xnn_s8_rminmax_ukernel__rvv_u8v_entail_wit_2.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_return_wit_1 : xnn_s8_rminmax_ukernel__rvv_u8v_return_wit_1.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_1_pure : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_1_pure.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_1 : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_1.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_2_pure : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_2_pure.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_2 : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_2.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_3_pure : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_3_pure.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_3 : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_3.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_4_pure : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_4_pure.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_4 : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_4.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_5_pure : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_5_pure.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_5 : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_5.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_6_pure : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_6_pure.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_6 : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_6.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_7 : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_7.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_8_pure : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_8_pure.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_8 : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_8.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_9_pure : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_9_pure.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_9 : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_9.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_10_pure : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_10_pure.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_10 : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_10.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_11 : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_11.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_12_pure : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_12_pure.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_12 : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_12.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_13 : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_13.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_14_pure : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_14_pure.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_14 : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_14.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_15_pure : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_15_pure.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_15 : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_15.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_16_pure : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_16_pure.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_16 : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_16.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_17 : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_17.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_18 : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_18.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_19_pure : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_19_pure.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_19 : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_19.
Axiom proof_of_xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_20 : xnn_s8_rminmax_ukernel__rvv_u8v_partial_solve_wit_20.

End VC_Correct.
