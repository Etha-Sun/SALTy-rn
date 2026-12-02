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
Require Import LutRvv128.Model.
Local Open Scope sac.
From LutStrat Require Import lut_u8_strategy_goal.
From LutStrat Require Import lut_u8_strategy_proof.
From LutStrat Require Import mod1_strategy_goal.
From LutStrat Require Import mod1_strategy_proof.

(*----- Function xnn_x8_lut_ukernel__rvv_u8v -----*)

Definition xnn_x8_lut_ukernel__rvv_u8v_safety_wit_1 := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (PreH1 : (0 < batch_pre)) (PreH2 : (batch_pre <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (output_pre <> 0)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_safety_wit_2 := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (PreH1 : (batch_pre = 0)) (PreH2 : (0 < batch_pre)) (PreH3 : (batch_pre <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (output_pre <> 0)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ False ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_safety_wit_3 := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (PreH1 : ((batch_pre % ( 1 ) ) = 0)) (PreH2 : (0 <= 256)) (PreH3 : (0 <= batch_pre)) (PreH4 : (batch_pre <> 0)) (PreH5 : (0 < batch_pre)) (PreH6 : (batch_pre <= INT64_MAX)) (PreH7 : (input_pre <> 0)) (PreH8 : (output_pre <> 0)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (sizeof(UCHAR) <> 0) ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_safety_wit_4 := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (PreH1 : ((batch_pre % ( 1 ) ) = 0)) (PreH2 : (0 <= 256)) (PreH3 : (0 <= batch_pre)) (PreH4 : (batch_pre <> 0)) (PreH5 : (0 < batch_pre)) (PreH6 : (batch_pre <= INT64_MAX)) (PreH7 : (input_pre <> 0)) (PreH8 : (output_pre <> 0)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_safety_wit_5 := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (PreH1 : ((batch_pre % ( sizeof(UCHAR) ) ) <> 0)) (PreH2 : ((batch_pre % ( 1 ) ) = 0)) (PreH3 : (0 <= 256)) (PreH4 : (0 <= batch_pre)) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= INT64_MAX)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ False ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_safety_wit_6 := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (PreH1 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH2 : ((batch_pre % ( 1 ) ) = 0)) (PreH3 : (0 <= 256)) (PreH4 : (0 <= batch_pre)) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= INT64_MAX)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_safety_wit_7 := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (PreH1 : (input_pre = 0)) (PreH2 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH3 : ((batch_pre % ( 1 ) ) = 0)) (PreH4 : (0 <= 256)) (PreH5 : (0 <= batch_pre)) (PreH6 : (batch_pre <> 0)) (PreH7 : (0 < batch_pre)) (PreH8 : (batch_pre <= INT64_MAX)) (PreH9 : (input_pre <> 0)) (PreH10 : (output_pre <> 0)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ False ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_safety_wit_8 := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (PreH1 : (input_pre <> 0)) (PreH2 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH3 : ((batch_pre % ( 1 ) ) = 0)) (PreH4 : (0 <= 256)) (PreH5 : (0 <= batch_pre)) (PreH6 : (batch_pre <> 0)) (PreH7 : (0 < batch_pre)) (PreH8 : (batch_pre <= INT64_MAX)) (PreH9 : (input_pre <> 0)) (PreH10 : (output_pre <> 0)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_safety_wit_9 := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (PreH1 : (output_pre = 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= 256)) (PreH6 : (0 <= batch_pre)) (PreH7 : (batch_pre <> 0)) (PreH8 : (0 < batch_pre)) (PreH9 : (batch_pre <= INT64_MAX)) (PreH10 : (input_pre <> 0)) (PreH11 : (output_pre <> 0)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ False ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_safety_wit_10 := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k: Z) (PreH1 : (k = (batch_pre - batch ))) (PreH2 : (0 < k)) (PreH3 : (k <= batch_pre)) (PreH4 : (0 <= batch)) (PreH5 : (input = (input_pre + (k * sizeof(UCHAR))))) (PreH6 : (output = (output_pre + (k * sizeof(UCHAR))))) (PreH7 : ((Zlength (A)) = batch_pre)) (PreH8 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH9 : (0 <= retval)) (PreH10 : (0 <= 128)) (PreH11 : ((Zlength (T_2)) = (128 - retval ))) (PreH12 : ((Zlength (T)) = (128 - retval ))) (PreH13 : ((retval % ( 1 ) ) = 0)) (PreH14 : (vsetvl_rel 128 batch_pre retval )) (PreH15 : (1 <= retval)) (PreH16 : (retval <= batch_pre)) (PreH17 : (output_pre <> 0)) (PreH18 : (input_pre <> 0)) (PreH19 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH20 : ((batch_pre % ( 1 ) ) = 0)) (PreH21 : (0 <= 256)) (PreH22 : (0 <= batch_pre)) (PreH23 : (batch_pre <> 0)) (PreH24 : (0 < batch_pre)) (PreH25 : (batch_pre <= INT64_MAX)) (PreH26 : (input_pre <> 0)) (PreH27 : (output_pre <> 0)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full output batch )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_entail_wit_1 := 
(
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_3: (@list Z)) (T_4: (@list Z)) (PreH1 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH2 : (0 <= retval_2)) (PreH3 : ((Zlength (T_4)) = (128 - retval_2 ))) (PreH4 : ((Zlength (T_3)) = (128 - retval_2 ))) (PreH5 : ((retval_2 % ( 1 ) ) = 0)) (PreH6 : (vsetvl_rel 128 batch retval_2 )) (PreH7 : (1 <= retval_2)) (PreH8 : (retval_2 <= batch)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= k_2)) (PreH11 : (batch <> 0)) (PreH12 : (k_2 = (batch_pre - batch ))) (PreH13 : (0 < k_2)) (PreH14 : (k_2 <= batch_pre)) (PreH15 : (0 <= batch)) (PreH16 : (input = (input_pre + (k_2 * sizeof(UCHAR))))) (PreH17 : (output = (output_pre + (k_2 * sizeof(UCHAR))))) (PreH18 : ((Zlength (A)) = batch_pre)) (PreH19 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH20 : (0 <= retval)) (PreH21 : (0 <= 128)) (PreH22 : ((Zlength (T_2)) = (128 - retval ))) (PreH23 : ((Zlength (T)) = (128 - retval ))) (PreH24 : ((retval % ( 1 ) ) = 0)) (PreH25 : (vsetvl_rel 128 batch_pre retval )) (PreH26 : (1 <= retval)) (PreH27 : (retval <= batch_pre)) (PreH28 : (output_pre <> 0)) (PreH29 : (input_pre <> 0)) (PreH30 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH31 : ((batch_pre % ( 1 ) ) = 0)) (PreH32 : (0 <= 256)) (PreH33 : (0 <= batch_pre)) (PreH34 : (batch_pre <> 0)) (PreH35 : (0 < batch_pre)) (PreH36 : (batch_pre <= INT64_MAX)) (PreH37 : (input_pre <> 0)) (PreH38 : (output_pre <> 0)) ,
  (UCharArray.full output retval_2 (sublist (0) (retval_2) ((app ((lut_list (TB) ((sublist (0) (retval_2) ((app ((sublist (0) (retval_2) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_3))))))) (T_4)))) )
  **  (UCharArray.undef_full (output + (retval_2 * sizeof(UCHAR))) (batch - retval_2 ) )
  **  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (UCharArray.full input_pre k_2 (sublist (0) (k_2) (A)) )
  **  (UCharArray.full output_pre k_2 (lut_list (TB) ((sublist (0) (k_2) (A)))) )
|--
  EX (k: Z) ,
  “ (k = (batch_pre - (batch - retval_2 ) )) ” 
  &&  “ (0 < k) ” 
  &&  “ (k <= batch_pre) ” 
  &&  “ (0 <= (batch - retval_2 )) ” 
  &&  “ ((input + (retval_2 * sizeof(UCHAR))) = (input_pre + (k * sizeof(UCHAR)))) ” 
  &&  “ ((output + (retval_2 * sizeof(UCHAR))) = (output_pre + (k * sizeof(UCHAR)))) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= 128) ” 
  &&  “ ((Zlength (T_2)) = (128 - retval )) ” 
  &&  “ ((Zlength (T)) = (128 - retval )) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch_pre retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(UCHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ”
  &&  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full (input + (retval_2 * sizeof(UCHAR))) (batch - retval_2 ) (sublist (k) (batch_pre) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full (output + (retval_2 * sizeof(UCHAR))) (batch - retval_2 ) )
  **  (UCharArray.full table_pre 256 TB )
) \/
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_3: (@list Z)) (T_4: (@list Z)) (PreH1 : (0 <= (batch - (batch - retval_2 ) ))) (PreH2 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH3 : (0 <= retval_2)) (PreH4 : ((Zlength (T_4)) = (128 - retval_2 ))) (PreH5 : ((Zlength (T_3)) = (128 - retval_2 ))) (PreH6 : ((retval_2 % ( 1 ) ) = 0)) (PreH7 : (vsetvl_rel 128 batch retval_2 )) (PreH8 : (1 <= retval_2)) (PreH9 : (retval_2 <= batch)) (PreH10 : ((batch % ( 1 ) ) = 0)) (PreH11 : (0 <= k_2)) (PreH12 : (batch <> 0)) (PreH13 : (k_2 = (batch_pre - batch ))) (PreH14 : (0 < k_2)) (PreH15 : (k_2 <= batch_pre)) (PreH16 : (0 <= batch)) (PreH17 : (input = (input_pre + (k_2 * sizeof(UCHAR))))) (PreH18 : (output = (output_pre + (k_2 * sizeof(UCHAR))))) (PreH19 : ((Zlength (A)) = batch_pre)) (PreH20 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH21 : (0 <= retval)) (PreH22 : (0 <= 128)) (PreH23 : ((Zlength (T_2)) = (128 - retval ))) (PreH24 : ((Zlength (T)) = (128 - retval ))) (PreH25 : ((retval % ( 1 ) ) = 0)) (PreH26 : (vsetvl_rel 128 batch_pre retval )) (PreH27 : (1 <= retval)) (PreH28 : (retval <= batch_pre)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH32 : ((batch_pre % ( 1 ) ) = 0)) (PreH33 : (0 <= 256)) (PreH34 : (0 <= batch_pre)) (PreH35 : (batch_pre <> 0)) (PreH36 : (0 < batch_pre)) (PreH37 : (batch_pre <= INT64_MAX)) (PreH38 : (input_pre <> 0)) (PreH39 : (output_pre <> 0)) ,
  TT && emp 
|--
  “ ((sublist ((batch - (batch - retval_2 ) )) (batch) ((sublist ((batch_pre - batch )) (batch_pre) (A)))) = (sublist ((batch_pre - (batch - retval_2 ) )) (batch_pre) (A))) ” 
  &&  “ ((app ((sublist (0) ((batch_pre - batch )) (A))) ((sublist (0) ((batch - (batch - retval_2 ) )) ((sublist ((batch_pre - batch )) (batch_pre) (A)))))) = (sublist (0) ((batch_pre - (batch - retval_2 ) )) (A))) ” 
  &&  “ ((app ((lut_list (TB) ((sublist (0) ((batch_pre - batch )) (A))))) ((sublist (0) (retval_2) ((app ((lut_list (TB) ((sublist (0) (retval_2) ((app ((sublist (0) (retval_2) ((sublist ((batch_pre - batch )) (batch_pre) (A))))) (T_3))))))) (T_4)))))) = (lut_list (TB) ((sublist (0) ((batch_pre - (batch - retval_2 ) )) (A))))) ”
  &&  emp
).

Definition xnn_x8_lut_ukernel__rvv_u8v_entail_wit_1_split_goal_1 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_3: (@list Z)) (T_4: (@list Z)) (PreH1 : (0 <= (batch - (batch - retval_2 ) ))) (PreH2 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH3 : (0 <= retval_2)) (PreH4 : ((Zlength (T_4)) = (128 - retval_2 ))) (PreH5 : ((Zlength (T_3)) = (128 - retval_2 ))) (PreH6 : ((retval_2 % ( 1 ) ) = 0)) (PreH7 : (vsetvl_rel 128 batch retval_2 )) (PreH8 : (1 <= retval_2)) (PreH9 : (retval_2 <= batch)) (PreH10 : ((batch % ( 1 ) ) = 0)) (PreH11 : (0 <= k_2)) (PreH12 : (batch <> 0)) (PreH13 : (k_2 = (batch_pre - batch ))) (PreH14 : (0 < k_2)) (PreH15 : (k_2 <= batch_pre)) (PreH16 : (0 <= batch)) (PreH17 : (input = (input_pre + (k_2 * sizeof(UCHAR))))) (PreH18 : (output = (output_pre + (k_2 * sizeof(UCHAR))))) (PreH19 : ((Zlength (A)) = batch_pre)) (PreH20 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH21 : (0 <= retval)) (PreH22 : (0 <= 128)) (PreH23 : ((Zlength (T_2)) = (128 - retval ))) (PreH24 : ((Zlength (T)) = (128 - retval ))) (PreH25 : ((retval % ( 1 ) ) = 0)) (PreH26 : (vsetvl_rel 128 batch_pre retval )) (PreH27 : (1 <= retval)) (PreH28 : (retval <= batch_pre)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH32 : ((batch_pre % ( 1 ) ) = 0)) (PreH33 : (0 <= 256)) (PreH34 : (0 <= batch_pre)) (PreH35 : (batch_pre <> 0)) (PreH36 : (0 < batch_pre)) (PreH37 : (batch_pre <= INT64_MAX)) (PreH38 : (input_pre <> 0)) (PreH39 : (output_pre <> 0)) ,
  ((sublist ((batch - (batch - retval_2 ) )) (batch) ((sublist ((batch_pre - batch )) (batch_pre) (A)))) = (sublist ((batch_pre - (batch - retval_2 ) )) (batch_pre) (A)))
.

Definition xnn_x8_lut_ukernel__rvv_u8v_entail_wit_1_split_goal_2 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_3: (@list Z)) (T_4: (@list Z)) (PreH1 : (0 <= (batch - (batch - retval_2 ) ))) (PreH2 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH3 : (0 <= retval_2)) (PreH4 : ((Zlength (T_4)) = (128 - retval_2 ))) (PreH5 : ((Zlength (T_3)) = (128 - retval_2 ))) (PreH6 : ((retval_2 % ( 1 ) ) = 0)) (PreH7 : (vsetvl_rel 128 batch retval_2 )) (PreH8 : (1 <= retval_2)) (PreH9 : (retval_2 <= batch)) (PreH10 : ((batch % ( 1 ) ) = 0)) (PreH11 : (0 <= k_2)) (PreH12 : (batch <> 0)) (PreH13 : (k_2 = (batch_pre - batch ))) (PreH14 : (0 < k_2)) (PreH15 : (k_2 <= batch_pre)) (PreH16 : (0 <= batch)) (PreH17 : (input = (input_pre + (k_2 * sizeof(UCHAR))))) (PreH18 : (output = (output_pre + (k_2 * sizeof(UCHAR))))) (PreH19 : ((Zlength (A)) = batch_pre)) (PreH20 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH21 : (0 <= retval)) (PreH22 : (0 <= 128)) (PreH23 : ((Zlength (T_2)) = (128 - retval ))) (PreH24 : ((Zlength (T)) = (128 - retval ))) (PreH25 : ((retval % ( 1 ) ) = 0)) (PreH26 : (vsetvl_rel 128 batch_pre retval )) (PreH27 : (1 <= retval)) (PreH28 : (retval <= batch_pre)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH32 : ((batch_pre % ( 1 ) ) = 0)) (PreH33 : (0 <= 256)) (PreH34 : (0 <= batch_pre)) (PreH35 : (batch_pre <> 0)) (PreH36 : (0 < batch_pre)) (PreH37 : (batch_pre <= INT64_MAX)) (PreH38 : (input_pre <> 0)) (PreH39 : (output_pre <> 0)) ,
  ((app ((sublist (0) ((batch_pre - batch )) (A))) ((sublist (0) ((batch - (batch - retval_2 ) )) ((sublist ((batch_pre - batch )) (batch_pre) (A)))))) = (sublist (0) ((batch_pre - (batch - retval_2 ) )) (A)))
.

Definition xnn_x8_lut_ukernel__rvv_u8v_entail_wit_1_split_goal_3 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k_2: Z) (retval_2: Z) (T_3: (@list Z)) (T_4: (@list Z)) (PreH1 : (0 <= (batch - (batch - retval_2 ) ))) (PreH2 : (((batch - retval_2 ) % ( 1 ) ) = 0)) (PreH3 : (0 <= retval_2)) (PreH4 : ((Zlength (T_4)) = (128 - retval_2 ))) (PreH5 : ((Zlength (T_3)) = (128 - retval_2 ))) (PreH6 : ((retval_2 % ( 1 ) ) = 0)) (PreH7 : (vsetvl_rel 128 batch retval_2 )) (PreH8 : (1 <= retval_2)) (PreH9 : (retval_2 <= batch)) (PreH10 : ((batch % ( 1 ) ) = 0)) (PreH11 : (0 <= k_2)) (PreH12 : (batch <> 0)) (PreH13 : (k_2 = (batch_pre - batch ))) (PreH14 : (0 < k_2)) (PreH15 : (k_2 <= batch_pre)) (PreH16 : (0 <= batch)) (PreH17 : (input = (input_pre + (k_2 * sizeof(UCHAR))))) (PreH18 : (output = (output_pre + (k_2 * sizeof(UCHAR))))) (PreH19 : ((Zlength (A)) = batch_pre)) (PreH20 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH21 : (0 <= retval)) (PreH22 : (0 <= 128)) (PreH23 : ((Zlength (T_2)) = (128 - retval ))) (PreH24 : ((Zlength (T)) = (128 - retval ))) (PreH25 : ((retval % ( 1 ) ) = 0)) (PreH26 : (vsetvl_rel 128 batch_pre retval )) (PreH27 : (1 <= retval)) (PreH28 : (retval <= batch_pre)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH32 : ((batch_pre % ( 1 ) ) = 0)) (PreH33 : (0 <= 256)) (PreH34 : (0 <= batch_pre)) (PreH35 : (batch_pre <> 0)) (PreH36 : (0 < batch_pre)) (PreH37 : (batch_pre <= INT64_MAX)) (PreH38 : (input_pre <> 0)) (PreH39 : (output_pre <> 0)) ,
  ((app ((lut_list (TB) ((sublist (0) ((batch_pre - batch )) (A))))) ((sublist (0) (retval_2) ((app ((lut_list (TB) ((sublist (0) (retval_2) ((app ((sublist (0) (retval_2) ((sublist ((batch_pre - batch )) (batch_pre) (A))))) (T_3))))))) (T_4)))))) = (lut_list (TB) ((sublist (0) ((batch_pre - (batch - retval_2 ) )) (A)))))
.

Definition xnn_x8_lut_ukernel__rvv_u8v_entail_wit_2 := 
(
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (PreH1 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH2 : (0 <= retval)) (PreH3 : (0 <= 128)) (PreH4 : ((Zlength (T_2)) = (128 - retval ))) (PreH5 : ((Zlength (T)) = (128 - retval ))) (PreH6 : ((retval % ( 1 ) ) = 0)) (PreH7 : (vsetvl_rel 128 batch_pre retval )) (PreH8 : (1 <= retval)) (PreH9 : (retval <= batch_pre)) (PreH10 : (output_pre <> 0)) (PreH11 : (input_pre <> 0)) (PreH12 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH13 : ((batch_pre % ( 1 ) ) = 0)) (PreH14 : (0 <= 256)) (PreH15 : (0 <= batch_pre)) (PreH16 : (batch_pre <> 0)) (PreH17 : (0 < batch_pre)) (PreH18 : (batch_pre <= INT64_MAX)) (PreH19 : (input_pre <> 0)) (PreH20 : (output_pre <> 0)) ,
  (UCharArray.full output_pre retval (sublist (0) (retval) ((app ((lut_list (TB) ((sublist (0) (retval) ((app ((sublist (0) (retval) (A))) (T))))))) (T_2)))) )
  **  (UCharArray.undef_full (output_pre + (retval * sizeof(UCHAR))) (batch_pre - retval ) )
  **  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full input_pre batch_pre A )
|--
  EX (k: Z) ,
  “ (k = (batch_pre - (batch_pre - retval ) )) ” 
  &&  “ (0 < k) ” 
  &&  “ (k <= batch_pre) ” 
  &&  “ (0 <= (batch_pre - retval )) ” 
  &&  “ ((input_pre + (retval * sizeof(UCHAR))) = (input_pre + (k * sizeof(UCHAR)))) ” 
  &&  “ ((output_pre + (retval * sizeof(UCHAR))) = (output_pre + (k * sizeof(UCHAR)))) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= 128) ” 
  &&  “ ((Zlength (T_2)) = (128 - retval )) ” 
  &&  “ ((Zlength (T)) = (128 - retval )) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch_pre retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(UCHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ”
  &&  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full (input_pre + (retval * sizeof(UCHAR))) (batch_pre - retval ) (sublist (k) (batch_pre) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full (output_pre + (retval * sizeof(UCHAR))) (batch_pre - retval ) )
  **  (UCharArray.full table_pre 256 TB )
) \/
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (PreH1 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH2 : (0 <= retval)) (PreH3 : (0 <= 128)) (PreH4 : ((Zlength (T_2)) = (128 - retval ))) (PreH5 : ((Zlength (T)) = (128 - retval ))) (PreH6 : ((retval % ( 1 ) ) = 0)) (PreH7 : (vsetvl_rel 128 batch_pre retval )) (PreH8 : (1 <= retval)) (PreH9 : (retval <= batch_pre)) (PreH10 : (output_pre <> 0)) (PreH11 : (input_pre <> 0)) (PreH12 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH13 : ((batch_pre % ( 1 ) ) = 0)) (PreH14 : (0 <= 256)) (PreH15 : (0 <= batch_pre)) (PreH16 : (batch_pre <> 0)) (PreH17 : (0 < batch_pre)) (PreH18 : (batch_pre <= INT64_MAX)) (PreH19 : (input_pre <> 0)) (PreH20 : (output_pre <> 0)) ,
  TT && emp 
|--
  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ ((sublist (0) (retval) ((app ((lut_list (TB) ((sublist (0) (retval) ((app ((sublist (0) (retval) (A))) (T))))))) (T_2)))) = (lut_list (TB) ((sublist (0) ((batch_pre - (batch_pre - retval ) )) (A))))) ”
  &&  emp
).

Definition xnn_x8_lut_ukernel__rvv_u8v_entail_wit_2_split_goal_1 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (PreH1 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH2 : (0 <= retval)) (PreH3 : (0 <= 128)) (PreH4 : ((Zlength (T_2)) = (128 - retval ))) (PreH5 : ((Zlength (T)) = (128 - retval ))) (PreH6 : ((retval % ( 1 ) ) = 0)) (PreH7 : (vsetvl_rel 128 batch_pre retval )) (PreH8 : (1 <= retval)) (PreH9 : (retval <= batch_pre)) (PreH10 : (output_pre <> 0)) (PreH11 : (input_pre <> 0)) (PreH12 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH13 : ((batch_pre % ( 1 ) ) = 0)) (PreH14 : (0 <= 256)) (PreH15 : (0 <= batch_pre)) (PreH16 : (batch_pre <> 0)) (PreH17 : (0 < batch_pre)) (PreH18 : (batch_pre <= INT64_MAX)) (PreH19 : (input_pre <> 0)) (PreH20 : (output_pre <> 0)) ,
  ((Zlength (A)) = batch_pre)
.

Definition xnn_x8_lut_ukernel__rvv_u8v_entail_wit_2_split_goal_2 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (PreH1 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH2 : (0 <= retval)) (PreH3 : (0 <= 128)) (PreH4 : ((Zlength (T_2)) = (128 - retval ))) (PreH5 : ((Zlength (T)) = (128 - retval ))) (PreH6 : ((retval % ( 1 ) ) = 0)) (PreH7 : (vsetvl_rel 128 batch_pre retval )) (PreH8 : (1 <= retval)) (PreH9 : (retval <= batch_pre)) (PreH10 : (output_pre <> 0)) (PreH11 : (input_pre <> 0)) (PreH12 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH13 : ((batch_pre % ( 1 ) ) = 0)) (PreH14 : (0 <= 256)) (PreH15 : (0 <= batch_pre)) (PreH16 : (batch_pre <> 0)) (PreH17 : (0 < batch_pre)) (PreH18 : (batch_pre <= INT64_MAX)) (PreH19 : (input_pre <> 0)) (PreH20 : (output_pre <> 0)) ,
  ((sublist (0) (retval) ((app ((lut_list (TB) ((sublist (0) (retval) ((app ((sublist (0) (retval) (A))) (T))))))) (T_2)))) = (lut_list (TB) ((sublist (0) ((batch_pre - (batch_pre - retval ) )) (A)))))
.

Definition xnn_x8_lut_ukernel__rvv_u8v_return_wit_1 := 
(
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k: Z) (PreH1 : (batch = 0)) (PreH2 : (k = (batch_pre - batch ))) (PreH3 : (0 < k)) (PreH4 : (k <= batch_pre)) (PreH5 : (0 <= batch)) (PreH6 : (input = (input_pre + (k * sizeof(UCHAR))))) (PreH7 : (output = (output_pre + (k * sizeof(UCHAR))))) (PreH8 : ((Zlength (A)) = batch_pre)) (PreH9 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH10 : (0 <= retval)) (PreH11 : (0 <= 128)) (PreH12 : ((Zlength (T_2)) = (128 - retval ))) (PreH13 : ((Zlength (T)) = (128 - retval ))) (PreH14 : ((retval % ( 1 ) ) = 0)) (PreH15 : (vsetvl_rel 128 batch_pre retval )) (PreH16 : (1 <= retval)) (PreH17 : (retval <= batch_pre)) (PreH18 : (output_pre <> 0)) (PreH19 : (input_pre <> 0)) (PreH20 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH21 : ((batch_pre % ( 1 ) ) = 0)) (PreH22 : (0 <= 256)) (PreH23 : (0 <= batch_pre)) (PreH24 : (batch_pre <> 0)) (PreH25 : (0 < batch_pre)) (PreH26 : (batch_pre <= INT64_MAX)) (PreH27 : (input_pre <> 0)) (PreH28 : (output_pre <> 0)) ,
  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full output batch )
  **  (UCharArray.full table_pre 256 TB )
|--
  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full output_pre batch_pre (lut_list (TB) (A)) )
) \/
(
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k: Z) (PreH1 : (0 <= k)) (PreH2 : (batch = 0)) (PreH3 : (k = (batch_pre - batch ))) (PreH4 : (0 < k)) (PreH5 : (k <= batch_pre)) (PreH6 : (0 <= batch)) (PreH7 : (input = (input_pre + (k * sizeof(UCHAR))))) (PreH8 : (output = (output_pre + (k * sizeof(UCHAR))))) (PreH9 : ((Zlength (A)) = batch_pre)) (PreH10 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH11 : (0 <= retval)) (PreH12 : (0 <= 128)) (PreH13 : ((Zlength (T_2)) = (128 - retval ))) (PreH14 : ((Zlength (T)) = (128 - retval ))) (PreH15 : ((retval % ( 1 ) ) = 0)) (PreH16 : (vsetvl_rel 128 batch_pre retval )) (PreH17 : (1 <= retval)) (PreH18 : (retval <= batch_pre)) (PreH19 : (output_pre <> 0)) (PreH20 : (input_pre <> 0)) (PreH21 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH22 : ((batch_pre % ( 1 ) ) = 0)) (PreH23 : (0 <= 256)) (PreH24 : (0 <= batch_pre)) (PreH25 : (batch_pre <> 0)) (PreH26 : (0 < batch_pre)) (PreH27 : (batch_pre <= INT64_MAX)) (PreH28 : (input_pre <> 0)) (PreH29 : (output_pre <> 0)) ,
  (UCharArray.undef_full output batch )
|--
  “ ((app ((sublist (0) ((batch_pre - batch )) (A))) ((sublist ((batch_pre - batch )) (batch_pre) (A)))) = A) ” 
  &&  “ ((lut_list (TB) ((sublist (0) ((batch_pre - batch )) (A)))) = (lut_list (TB) (A))) ”
  &&  emp
).

Definition xnn_x8_lut_ukernel__rvv_u8v_return_wit_1_split_goal_1 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k: Z) (PreH1 : (0 <= k)) (PreH2 : (batch = 0)) (PreH3 : (k = (batch_pre - batch ))) (PreH4 : (0 < k)) (PreH5 : (k <= batch_pre)) (PreH6 : (0 <= batch)) (PreH7 : (input = (input_pre + (k * sizeof(UCHAR))))) (PreH8 : (output = (output_pre + (k * sizeof(UCHAR))))) (PreH9 : ((Zlength (A)) = batch_pre)) (PreH10 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH11 : (0 <= retval)) (PreH12 : (0 <= 128)) (PreH13 : ((Zlength (T_2)) = (128 - retval ))) (PreH14 : ((Zlength (T)) = (128 - retval ))) (PreH15 : ((retval % ( 1 ) ) = 0)) (PreH16 : (vsetvl_rel 128 batch_pre retval )) (PreH17 : (1 <= retval)) (PreH18 : (retval <= batch_pre)) (PreH19 : (output_pre <> 0)) (PreH20 : (input_pre <> 0)) (PreH21 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH22 : ((batch_pre % ( 1 ) ) = 0)) (PreH23 : (0 <= 256)) (PreH24 : (0 <= batch_pre)) (PreH25 : (batch_pre <> 0)) (PreH26 : (0 < batch_pre)) (PreH27 : (batch_pre <= INT64_MAX)) (PreH28 : (input_pre <> 0)) (PreH29 : (output_pre <> 0)) ,
  (UCharArray.undef_full output batch )
|--
  “ ((app ((sublist (0) ((batch_pre - batch )) (A))) ((sublist ((batch_pre - batch )) (batch_pre) (A)))) = A) ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_return_wit_1_split_goal_2 := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k: Z) (PreH1 : (0 <= k)) (PreH2 : (batch = 0)) (PreH3 : (k = (batch_pre - batch ))) (PreH4 : (0 < k)) (PreH5 : (k <= batch_pre)) (PreH6 : (0 <= batch)) (PreH7 : (input = (input_pre + (k * sizeof(UCHAR))))) (PreH8 : (output = (output_pre + (k * sizeof(UCHAR))))) (PreH9 : ((Zlength (A)) = batch_pre)) (PreH10 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH11 : (0 <= retval)) (PreH12 : (0 <= 128)) (PreH13 : ((Zlength (T_2)) = (128 - retval ))) (PreH14 : ((Zlength (T)) = (128 - retval ))) (PreH15 : ((retval % ( 1 ) ) = 0)) (PreH16 : (vsetvl_rel 128 batch_pre retval )) (PreH17 : (1 <= retval)) (PreH18 : (retval <= batch_pre)) (PreH19 : (output_pre <> 0)) (PreH20 : (input_pre <> 0)) (PreH21 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH22 : ((batch_pre % ( 1 ) ) = 0)) (PreH23 : (0 <= 256)) (PreH24 : (0 <= batch_pre)) (PreH25 : (batch_pre <> 0)) (PreH26 : (0 < batch_pre)) (PreH27 : (batch_pre <= INT64_MAX)) (PreH28 : (input_pre <> 0)) (PreH29 : (output_pre <> 0)) ,
  (UCharArray.undef_full output batch )
|--
  “ ((lut_list (TB) ((sublist (0) ((batch_pre - batch )) (A)))) = (lut_list (TB) (A))) ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_return_wit_1_split_goal_spatial := 
forall (output_pre: Z) (input_pre: Z) (batch_pre: Z) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k: Z) (PreH1 : (0 <= k)) (PreH2 : (batch = 0)) (PreH3 : (k = (batch_pre - batch ))) (PreH4 : (0 < k)) (PreH5 : (k <= batch_pre)) (PreH6 : (0 <= batch)) (PreH7 : (input = (input_pre + (k * sizeof(UCHAR))))) (PreH8 : (output = (output_pre + (k * sizeof(UCHAR))))) (PreH9 : ((Zlength (A)) = batch_pre)) (PreH10 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH11 : (0 <= retval)) (PreH12 : (0 <= 128)) (PreH13 : ((Zlength (T_2)) = (128 - retval ))) (PreH14 : ((Zlength (T)) = (128 - retval ))) (PreH15 : ((retval % ( 1 ) ) = 0)) (PreH16 : (vsetvl_rel 128 batch_pre retval )) (PreH17 : (1 <= retval)) (PreH18 : (retval <= batch_pre)) (PreH19 : (output_pre <> 0)) (PreH20 : (input_pre <> 0)) (PreH21 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH22 : ((batch_pre % ( 1 ) ) = 0)) (PreH23 : (0 <= 256)) (PreH24 : (0 <= batch_pre)) (PreH25 : (batch_pre <> 0)) (PreH26 : (0 < batch_pre)) (PreH27 : (batch_pre <= INT64_MAX)) (PreH28 : (input_pre <> 0)) (PreH29 : (output_pre <> 0)) ,
  (UCharArray.undef_full output batch )
|--
  TT && emp 
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_1_pure := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (PreH1 : (batch_pre <> 0)) (PreH2 : (0 < batch_pre)) (PreH3 : (batch_pre <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (output_pre <> 0)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (1 <> 0) ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_1_aux := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (PreH1 : (batch_pre <> 0)) (PreH2 : (0 < batch_pre)) (PreH3 : (batch_pre <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (output_pre <> 0)) ,
  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (1 <> 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ”
  &&  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_1 := xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_1_pure -> xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_1_aux.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_2_pure := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (PreH1 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH2 : ((batch_pre % ( 1 ) ) = 0)) (PreH3 : (0 <= 256)) (PreH4 : (0 <= batch_pre)) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= INT64_MAX)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (1 <> 0) ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_2_aux := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (PreH1 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH2 : ((batch_pre % ( 1 ) ) = 0)) (PreH3 : (0 <= 256)) (PreH4 : (0 <= batch_pre)) (PreH5 : (batch_pre <> 0)) (PreH6 : (0 < batch_pre)) (PreH7 : (batch_pre <= INT64_MAX)) (PreH8 : (input_pre <> 0)) (PreH9 : (output_pre <> 0)) ,
  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (1 <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(UCHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ”
  &&  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_2 := xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_2_pure -> xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_2_aux.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_3_pure := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (PreH1 : (input_pre <> 0)) (PreH2 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH3 : ((batch_pre % ( 1 ) ) = 0)) (PreH4 : (0 <= 256)) (PreH5 : (0 <= batch_pre)) (PreH6 : (batch_pre <> 0)) (PreH7 : (0 < batch_pre)) (PreH8 : (batch_pre <= INT64_MAX)) (PreH9 : (input_pre <> 0)) (PreH10 : (output_pre <> 0)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (1 <> 0) ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_3_aux := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (PreH1 : (input_pre <> 0)) (PreH2 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH3 : ((batch_pre % ( 1 ) ) = 0)) (PreH4 : (0 <= 256)) (PreH5 : (0 <= batch_pre)) (PreH6 : (batch_pre <> 0)) (PreH7 : (0 < batch_pre)) (PreH8 : (batch_pre <= INT64_MAX)) (PreH9 : (input_pre <> 0)) (PreH10 : (output_pre <> 0)) ,
  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (1 <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(UCHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ”
  &&  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_3 := xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_3_pure -> xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_3_aux.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_4_pure := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= 256)) (PreH6 : (0 <= batch_pre)) (PreH7 : (batch_pre <> 0)) (PreH8 : (0 < batch_pre)) (PreH9 : (batch_pre <= INT64_MAX)) (PreH10 : (input_pre <> 0)) (PreH11 : (output_pre <> 0)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (1 <> 0) ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_4_aux := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= 256)) (PreH6 : (0 <= batch_pre)) (PreH7 : (batch_pre <> 0)) (PreH8 : (0 < batch_pre)) (PreH9 : (batch_pre <= INT64_MAX)) (PreH10 : (input_pre <> 0)) (PreH11 : (output_pre <> 0)) ,
  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (1 <> 0) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(UCHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ”
  &&  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_4 := xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_4_pure -> xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_4_aux.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_5_pure := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= 256)) (PreH6 : (0 <= batch_pre)) (PreH7 : (batch_pre <> 0)) (PreH8 : (0 < batch_pre)) (PreH9 : (batch_pre <= INT64_MAX)) (PreH10 : (input_pre <> 0)) (PreH11 : (output_pre <> 0)) ,
  ((( &( "n" ) )) # UInt64  |->_)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_5_aux := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (PreH1 : (output_pre <> 0)) (PreH2 : (input_pre <> 0)) (PreH3 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH4 : ((batch_pre % ( 1 ) ) = 0)) (PreH5 : (0 <= 256)) (PreH6 : (0 <= batch_pre)) (PreH7 : (batch_pre <> 0)) (PreH8 : (0 < batch_pre)) (PreH9 : (batch_pre <= INT64_MAX)) (PreH10 : (input_pre <> 0)) (PreH11 : (output_pre <> 0)) ,
  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(UCHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ”
  &&  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_5 := xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_5_pure -> xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_5_aux.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_6_pure := 
(
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (PreH1 : (vsetvl_rel 128 batch_pre retval )) (PreH2 : (1 <= retval)) (PreH3 : (retval <= batch_pre)) (PreH4 : (output_pre <> 0)) (PreH5 : (input_pre <> 0)) (PreH6 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH7 : ((batch_pre % ( 1 ) ) = 0)) (PreH8 : (0 <= 256)) (PreH9 : (0 <= batch_pre)) (PreH10 : (batch_pre <> 0)) (PreH11 : (0 < batch_pre)) (PreH12 : (batch_pre <= INT64_MAX)) (PreH13 : (input_pre <> 0)) (PreH14 : (output_pre <> 0)) ,
  (UndefStructPredvuint8m8_t ( &( "vx" ) ) )
  **  ((( &( "n" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (retval <= 128) ”
) \/
(
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (retval <= UINT64_MAX)) (PreH3 : (batch_pre >= 0)) (PreH4 : (retval >= 0)) (PreH5 : ((retval % ( 1 ) ) = 0)) (PreH6 : (vsetvl_rel 128 batch_pre retval )) (PreH7 : (1 <= retval)) (PreH8 : (retval <= batch_pre)) (PreH9 : (output_pre <> 0)) (PreH10 : (input_pre <> 0)) (PreH11 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH12 : ((batch_pre % ( 1 ) ) = 0)) (PreH13 : (0 <= 256)) (PreH14 : (0 <= batch_pre)) (PreH15 : (batch_pre <> 0)) (PreH16 : (0 < batch_pre)) (PreH17 : (batch_pre <= INT64_MAX)) (PreH18 : (input_pre <> 0)) (PreH19 : (output_pre <> 0)) ,
  (UndefStructPredvuint8m8_t ( &( "vx" ) ) )
  **  ((( &( "n" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (retval <= 128) ”
).

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_6_pure_split_goal_1 := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (retval <= UINT64_MAX)) (PreH3 : (batch_pre >= 0)) (PreH4 : (retval >= 0)) (PreH5 : ((retval % ( 1 ) ) = 0)) (PreH6 : (vsetvl_rel 128 batch_pre retval )) (PreH7 : (1 <= retval)) (PreH8 : (retval <= batch_pre)) (PreH9 : (output_pre <> 0)) (PreH10 : (input_pre <> 0)) (PreH11 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH12 : ((batch_pre % ( 1 ) ) = 0)) (PreH13 : (0 <= 256)) (PreH14 : (0 <= batch_pre)) (PreH15 : (batch_pre <> 0)) (PreH16 : (0 < batch_pre)) (PreH17 : (batch_pre <= INT64_MAX)) (PreH18 : (input_pre <> 0)) (PreH19 : (output_pre <> 0)) ,
  (UndefStructPredvuint8m8_t ( &( "vx" ) ) )
  **  ((( &( "n" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (retval <= 128) ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_6_aux := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (PreH1 : (vsetvl_rel 128 batch_pre retval )) (PreH2 : (1 <= retval)) (PreH3 : (retval <= batch_pre)) (PreH4 : (output_pre <> 0)) (PreH5 : (input_pre <> 0)) (PreH6 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH7 : ((batch_pre % ( 1 ) ) = 0)) (PreH8 : (0 <= 256)) (PreH9 : (0 <= batch_pre)) (PreH10 : (batch_pre <> 0)) (PreH11 : (0 < batch_pre)) (PreH12 : (batch_pre <= INT64_MAX)) (PreH13 : (input_pre <> 0)) (PreH14 : (output_pre <> 0)) ,
  (UndefStructPredvuint8m8_t ( &( "vx" ) ) )
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (retval <= 128) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch_pre retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(UCHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ”
  &&  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full &(( &( "vx" ) )->ₛ "s") 128 )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_6 := xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_6_pure -> xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_6_aux.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_7_pure := 
(
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (128 - retval ))) (PreH2 : ((retval % ( 1 ) ) = 0)) (PreH3 : (vsetvl_rel 128 batch_pre retval )) (PreH4 : (1 <= retval)) (PreH5 : (retval <= batch_pre)) (PreH6 : (output_pre <> 0)) (PreH7 : (input_pre <> 0)) (PreH8 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH9 : ((batch_pre % ( 1 ) ) = 0)) (PreH10 : (0 <= 256)) (PreH11 : (0 <= batch_pre)) (PreH12 : (batch_pre <> 0)) (PreH13 : (0 < batch_pre)) (PreH14 : (batch_pre <= INT64_MAX)) (PreH15 : (input_pre <> 0)) (PreH16 : (output_pre <> 0)) ,
  (UndefStructPredvuint8m8_t ( &( "vy" ) ) )
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.full &(( &( "vx" ) )->ₛ "s") 128 (app ((sublist (0) (retval) (A))) (T)) )
  **  ((( &( "n" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> (input_pre + (retval * sizeof(UCHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= 128) ”
) \/
(
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (T: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (retval <= UINT64_MAX)) (PreH3 : (batch_pre >= 0)) (PreH4 : (retval >= 0)) (PreH5 : (0 <= 128)) (PreH6 : ((Zlength (T)) = (128 - retval ))) (PreH7 : ((retval % ( 1 ) ) = 0)) (PreH8 : (vsetvl_rel 128 batch_pre retval )) (PreH9 : (1 <= retval)) (PreH10 : (retval <= batch_pre)) (PreH11 : (output_pre <> 0)) (PreH12 : (input_pre <> 0)) (PreH13 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH14 : ((batch_pre % ( 1 ) ) = 0)) (PreH15 : (0 <= 256)) (PreH16 : (0 <= batch_pre)) (PreH17 : (batch_pre <> 0)) (PreH18 : (0 < batch_pre)) (PreH19 : (batch_pre <= INT64_MAX)) (PreH20 : (input_pre <> 0)) (PreH21 : (output_pre <> 0)) ,
  (UndefStructPredvuint8m8_t ( &( "vy" ) ) )
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.full &(( &( "vx" ) )->ₛ "s") 128 (app ((sublist (0) (retval) (A))) (T)) )
  **  ((( &( "n" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> (input_pre + (retval * sizeof(UCHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (retval <= 128) ”
).

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_7_pure_split_goal_1 := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (T: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (retval <= UINT64_MAX)) (PreH3 : (batch_pre >= 0)) (PreH4 : (retval >= 0)) (PreH5 : (0 <= 128)) (PreH6 : ((Zlength (T)) = (128 - retval ))) (PreH7 : ((retval % ( 1 ) ) = 0)) (PreH8 : (vsetvl_rel 128 batch_pre retval )) (PreH9 : (1 <= retval)) (PreH10 : (retval <= batch_pre)) (PreH11 : (output_pre <> 0)) (PreH12 : (input_pre <> 0)) (PreH13 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH14 : ((batch_pre % ( 1 ) ) = 0)) (PreH15 : (0 <= 256)) (PreH16 : (0 <= batch_pre)) (PreH17 : (batch_pre <> 0)) (PreH18 : (0 < batch_pre)) (PreH19 : (batch_pre <= INT64_MAX)) (PreH20 : (input_pre <> 0)) (PreH21 : (output_pre <> 0)) ,
  (UndefStructPredvuint8m8_t ( &( "vy" ) ) )
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.full &(( &( "vx" ) )->ₛ "s") 128 (app ((sublist (0) (retval) (A))) (T)) )
  **  ((( &( "n" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> (input_pre + (retval * sizeof(UCHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (retval <= 128) ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_7_aux := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (T: (@list Z)) (PreH1 : ((Zlength (T)) = (128 - retval ))) (PreH2 : ((retval % ( 1 ) ) = 0)) (PreH3 : (vsetvl_rel 128 batch_pre retval )) (PreH4 : (1 <= retval)) (PreH5 : (retval <= batch_pre)) (PreH6 : (output_pre <> 0)) (PreH7 : (input_pre <> 0)) (PreH8 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH9 : ((batch_pre % ( 1 ) ) = 0)) (PreH10 : (0 <= 256)) (PreH11 : (0 <= batch_pre)) (PreH12 : (batch_pre <> 0)) (PreH13 : (0 < batch_pre)) (PreH14 : (batch_pre <= INT64_MAX)) (PreH15 : (input_pre <> 0)) (PreH16 : (output_pre <> 0)) ,
  (UndefStructPredvuint8m8_t ( &( "vy" ) ) )
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.full &(( &( "vx" ) )->ₛ "s") 128 (app ((sublist (0) (retval) (A))) (T)) )
  **  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= 128) ” 
  &&  “ ((Zlength (T)) = (128 - retval )) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch_pre retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(UCHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ”
  &&  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full &(( &( "vx" ) )->ₛ "s") 128 (app ((sublist (0) (retval) (A))) (T)) )
  **  (UCharArray.undef_full &(( &( "vy" ) )->ₛ "s") 128 )
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_7 := xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_7_pure -> xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_7_aux.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_8_pure := 
(
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (128 - retval ))) (PreH2 : ((Zlength (T)) = (128 - retval ))) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 128 batch_pre retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch_pre)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH10 : ((batch_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= 256)) (PreH12 : (0 <= batch_pre)) (PreH13 : (batch_pre <> 0)) (PreH14 : (0 < batch_pre)) (PreH15 : (batch_pre <= INT64_MAX)) (PreH16 : (input_pre <> 0)) (PreH17 : (output_pre <> 0)) ,
  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full &(( &( "vx" ) )->ₛ "s") 128 (app ((sublist (0) (retval) (A))) (T)) )
  **  (UCharArray.full &(( &( "vy" ) )->ₛ "s") 128 (app ((lut_list (TB) ((sublist (0) (retval) ((app ((sublist (0) (retval) (A))) (T))))))) (T_2)) )
  **  (UCharArray.full input_pre batch_pre A )
  **  ((( &( "n" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> (input_pre + (retval * sizeof(UCHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.undef_full output_pre batch_pre )
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (retval <= 128) ”
) \/
(
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (retval <= UINT64_MAX)) (PreH3 : (batch_pre >= 0)) (PreH4 : (retval >= 0)) (PreH5 : (0 <= 128)) (PreH6 : ((Zlength (T_2)) = (128 - retval ))) (PreH7 : ((Zlength (T)) = (128 - retval ))) (PreH8 : ((retval % ( 1 ) ) = 0)) (PreH9 : (vsetvl_rel 128 batch_pre retval )) (PreH10 : (1 <= retval)) (PreH11 : (retval <= batch_pre)) (PreH12 : (output_pre <> 0)) (PreH13 : (input_pre <> 0)) (PreH14 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH15 : ((batch_pre % ( 1 ) ) = 0)) (PreH16 : (0 <= 256)) (PreH17 : (0 <= batch_pre)) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : (batch_pre <= INT64_MAX)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) ,
  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full &(( &( "vx" ) )->ₛ "s") 128 (app ((sublist (0) (retval) (A))) (T)) )
  **  (UCharArray.full &(( &( "vy" ) )->ₛ "s") 128 (app ((lut_list (TB) ((sublist (0) (retval) ((app ((sublist (0) (retval) (A))) (T))))))) (T_2)) )
  **  (UCharArray.full input_pre batch_pre A )
  **  ((( &( "n" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> (input_pre + (retval * sizeof(UCHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.undef_full output_pre batch_pre )
|--
  “ (retval <= 128) ”
).

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_8_pure_split_goal_1 := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (retval <= UINT64_MAX)) (PreH3 : (batch_pre >= 0)) (PreH4 : (retval >= 0)) (PreH5 : (0 <= 128)) (PreH6 : ((Zlength (T_2)) = (128 - retval ))) (PreH7 : ((Zlength (T)) = (128 - retval ))) (PreH8 : ((retval % ( 1 ) ) = 0)) (PreH9 : (vsetvl_rel 128 batch_pre retval )) (PreH10 : (1 <= retval)) (PreH11 : (retval <= batch_pre)) (PreH12 : (output_pre <> 0)) (PreH13 : (input_pre <> 0)) (PreH14 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH15 : ((batch_pre % ( 1 ) ) = 0)) (PreH16 : (0 <= 256)) (PreH17 : (0 <= batch_pre)) (PreH18 : (batch_pre <> 0)) (PreH19 : (0 < batch_pre)) (PreH20 : (batch_pre <= INT64_MAX)) (PreH21 : (input_pre <> 0)) (PreH22 : (output_pre <> 0)) ,
  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full &(( &( "vx" ) )->ₛ "s") 128 (app ((sublist (0) (retval) (A))) (T)) )
  **  (UCharArray.full &(( &( "vy" ) )->ₛ "s") 128 (app ((lut_list (TB) ((sublist (0) (retval) ((app ((sublist (0) (retval) (A))) (T))))))) (T_2)) )
  **  (UCharArray.full input_pre batch_pre A )
  **  ((( &( "n" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> (input_pre + (retval * sizeof(UCHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.undef_full output_pre batch_pre )
|--
  “ (retval <= 128) ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_8_aux := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (PreH1 : ((Zlength (T_2)) = (128 - retval ))) (PreH2 : ((Zlength (T)) = (128 - retval ))) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 128 batch_pre retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch_pre)) (PreH7 : (output_pre <> 0)) (PreH8 : (input_pre <> 0)) (PreH9 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH10 : ((batch_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= 256)) (PreH12 : (0 <= batch_pre)) (PreH13 : (batch_pre <> 0)) (PreH14 : (0 < batch_pre)) (PreH15 : (batch_pre <= INT64_MAX)) (PreH16 : (input_pre <> 0)) (PreH17 : (output_pre <> 0)) ,
  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full &(( &( "vx" ) )->ₛ "s") 128 (app ((sublist (0) (retval) (A))) (T)) )
  **  (UCharArray.full &(( &( "vy" ) )->ₛ "s") 128 (app ((lut_list (TB) ((sublist (0) (retval) ((app ((sublist (0) (retval) (A))) (T))))))) (T_2)) )
  **  (UCharArray.full input_pre batch_pre A )
  **  (UCharArray.undef_full output_pre batch_pre )
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (retval <= 128) ” 
  &&  “ (0 <= 128) ” 
  &&  “ ((Zlength (T_2)) = (128 - retval )) ” 
  &&  “ ((Zlength (T)) = (128 - retval )) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch_pre retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(UCHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ”
  &&  (UCharArray.undef_full output_pre batch_pre )
  **  (UCharArray.full &(( &( "vy" ) )->ₛ "s") 128 (app ((lut_list (TB) ((sublist (0) (retval) ((app ((sublist (0) (retval) (A))) (T))))))) (T_2)) )
  **  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full &(( &( "vx" ) )->ₛ "s") 128 (app ((sublist (0) (retval) (A))) (T)) )
  **  (UCharArray.full input_pre batch_pre A )
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_8 := xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_8_pure -> xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_8_aux.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_9_pure := 
(
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (T_3: (@list Z)) (T_4: (@list Z)) (PreH1 : ((Zlength (T_4)) = (128 - retval ))) (PreH2 : ((Zlength (T_3)) = (128 - retval ))) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 128 batch retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch)) (PreH7 : ((batch % ( 1 ) ) = 0)) (PreH8 : (0 <= k)) (PreH9 : (batch <> 0)) (PreH10 : (k = (batch_pre - batch ))) (PreH11 : (0 < k)) (PreH12 : (k <= batch_pre)) (PreH13 : (0 <= batch)) (PreH14 : (input = (input_pre + (k * sizeof(UCHAR))))) (PreH15 : (output = (output_pre + (k * sizeof(UCHAR))))) (PreH16 : ((Zlength (A)) = batch_pre)) (PreH17 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH18 : (0 <= retval_2)) (PreH19 : (0 <= 128)) (PreH20 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH21 : ((Zlength (T)) = (128 - retval_2 ))) (PreH22 : ((retval_2 % ( 1 ) ) = 0)) (PreH23 : (vsetvl_rel 128 batch_pre retval_2 )) (PreH24 : (1 <= retval_2)) (PreH25 : (retval_2 <= batch_pre)) (PreH26 : (output_pre <> 0)) (PreH27 : (input_pre <> 0)) (PreH28 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH29 : ((batch_pre % ( 1 ) ) = 0)) (PreH30 : (0 <= 256)) (PreH31 : (0 <= batch_pre)) (PreH32 : (batch_pre <> 0)) (PreH33 : (0 < batch_pre)) (PreH34 : (batch_pre <= INT64_MAX)) (PreH35 : (input_pre <> 0)) (PreH36 : (output_pre <> 0)) ,
  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full &(( &( "vx" ) )->ₛ "s") 128 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_3)) )
  **  (UCharArray.full &(( &( "vy" ) )->ₛ "s") 128 (app ((lut_list (TB) ((sublist (0) (retval) ((app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_3))))))) (T_4)) )
  **  (UCharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  ((( &( "n" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> (input + (retval * sizeof(UCHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full output batch )
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= batch) ” 
  &&  “ (retval <= 128) ”
) \/
(
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (T_3: (@list Z)) (T_4: (@list Z)) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (retval <= UINT64_MAX)) (PreH3 : (batch >= 0)) (PreH4 : (retval >= 0)) (PreH5 : ((Zlength (T_4)) = (128 - retval ))) (PreH6 : ((Zlength (T_3)) = (128 - retval ))) (PreH7 : ((retval % ( 1 ) ) = 0)) (PreH8 : (vsetvl_rel 128 batch retval )) (PreH9 : (1 <= retval)) (PreH10 : (retval <= batch)) (PreH11 : ((batch % ( 1 ) ) = 0)) (PreH12 : (0 <= k)) (PreH13 : (batch <> 0)) (PreH14 : (k = (batch_pre - batch ))) (PreH15 : (0 < k)) (PreH16 : (k <= batch_pre)) (PreH17 : (0 <= batch)) (PreH18 : (input = (input_pre + (k * sizeof(UCHAR))))) (PreH19 : (output = (output_pre + (k * sizeof(UCHAR))))) (PreH20 : ((Zlength (A)) = batch_pre)) (PreH21 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH22 : (0 <= retval_2)) (PreH23 : (0 <= 128)) (PreH24 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH25 : ((Zlength (T)) = (128 - retval_2 ))) (PreH26 : ((retval_2 % ( 1 ) ) = 0)) (PreH27 : (vsetvl_rel 128 batch_pre retval_2 )) (PreH28 : (1 <= retval_2)) (PreH29 : (retval_2 <= batch_pre)) (PreH30 : (output_pre <> 0)) (PreH31 : (input_pre <> 0)) (PreH32 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH33 : ((batch_pre % ( 1 ) ) = 0)) (PreH34 : (0 <= 256)) (PreH35 : (0 <= batch_pre)) (PreH36 : (batch_pre <> 0)) (PreH37 : (0 < batch_pre)) (PreH38 : (batch_pre <= INT64_MAX)) (PreH39 : (input_pre <> 0)) (PreH40 : (output_pre <> 0)) ,
  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full &(( &( "vx" ) )->ₛ "s") 128 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_3)) )
  **  (UCharArray.full &(( &( "vy" ) )->ₛ "s") 128 (app ((lut_list (TB) ((sublist (0) (retval) ((app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_3))))))) (T_4)) )
  **  (UCharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  ((( &( "n" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> (input + (retval * sizeof(UCHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full output batch )
|--
  “ (retval <= 128) ”
).

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_9_pure_split_goal_1 := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (T_3: (@list Z)) (T_4: (@list Z)) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (retval <= UINT64_MAX)) (PreH3 : (batch >= 0)) (PreH4 : (retval >= 0)) (PreH5 : ((Zlength (T_4)) = (128 - retval ))) (PreH6 : ((Zlength (T_3)) = (128 - retval ))) (PreH7 : ((retval % ( 1 ) ) = 0)) (PreH8 : (vsetvl_rel 128 batch retval )) (PreH9 : (1 <= retval)) (PreH10 : (retval <= batch)) (PreH11 : ((batch % ( 1 ) ) = 0)) (PreH12 : (0 <= k)) (PreH13 : (batch <> 0)) (PreH14 : (k = (batch_pre - batch ))) (PreH15 : (0 < k)) (PreH16 : (k <= batch_pre)) (PreH17 : (0 <= batch)) (PreH18 : (input = (input_pre + (k * sizeof(UCHAR))))) (PreH19 : (output = (output_pre + (k * sizeof(UCHAR))))) (PreH20 : ((Zlength (A)) = batch_pre)) (PreH21 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH22 : (0 <= retval_2)) (PreH23 : (0 <= 128)) (PreH24 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH25 : ((Zlength (T)) = (128 - retval_2 ))) (PreH26 : ((retval_2 % ( 1 ) ) = 0)) (PreH27 : (vsetvl_rel 128 batch_pre retval_2 )) (PreH28 : (1 <= retval_2)) (PreH29 : (retval_2 <= batch_pre)) (PreH30 : (output_pre <> 0)) (PreH31 : (input_pre <> 0)) (PreH32 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH33 : ((batch_pre % ( 1 ) ) = 0)) (PreH34 : (0 <= 256)) (PreH35 : (0 <= batch_pre)) (PreH36 : (batch_pre <> 0)) (PreH37 : (0 < batch_pre)) (PreH38 : (batch_pre <= INT64_MAX)) (PreH39 : (input_pre <> 0)) (PreH40 : (output_pre <> 0)) ,
  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full &(( &( "vx" ) )->ₛ "s") 128 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_3)) )
  **  (UCharArray.full &(( &( "vy" ) )->ₛ "s") 128 (app ((lut_list (TB) ((sublist (0) (retval) ((app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_3))))))) (T_4)) )
  **  (UCharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  ((( &( "n" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> (input + (retval * sizeof(UCHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full output batch )
|--
  “ (retval <= 128) ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_9_aux := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (T_3: (@list Z)) (T_4: (@list Z)) (PreH1 : ((Zlength (T_4)) = (128 - retval ))) (PreH2 : ((Zlength (T_3)) = (128 - retval ))) (PreH3 : ((retval % ( 1 ) ) = 0)) (PreH4 : (vsetvl_rel 128 batch retval )) (PreH5 : (1 <= retval)) (PreH6 : (retval <= batch)) (PreH7 : ((batch % ( 1 ) ) = 0)) (PreH8 : (0 <= k)) (PreH9 : (batch <> 0)) (PreH10 : (k = (batch_pre - batch ))) (PreH11 : (0 < k)) (PreH12 : (k <= batch_pre)) (PreH13 : (0 <= batch)) (PreH14 : (input = (input_pre + (k * sizeof(UCHAR))))) (PreH15 : (output = (output_pre + (k * sizeof(UCHAR))))) (PreH16 : ((Zlength (A)) = batch_pre)) (PreH17 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH18 : (0 <= retval_2)) (PreH19 : (0 <= 128)) (PreH20 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH21 : ((Zlength (T)) = (128 - retval_2 ))) (PreH22 : ((retval_2 % ( 1 ) ) = 0)) (PreH23 : (vsetvl_rel 128 batch_pre retval_2 )) (PreH24 : (1 <= retval_2)) (PreH25 : (retval_2 <= batch_pre)) (PreH26 : (output_pre <> 0)) (PreH27 : (input_pre <> 0)) (PreH28 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH29 : ((batch_pre % ( 1 ) ) = 0)) (PreH30 : (0 <= 256)) (PreH31 : (0 <= batch_pre)) (PreH32 : (batch_pre <> 0)) (PreH33 : (0 < batch_pre)) (PreH34 : (batch_pre <= INT64_MAX)) (PreH35 : (input_pre <> 0)) (PreH36 : (output_pre <> 0)) ,
  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full &(( &( "vx" ) )->ₛ "s") 128 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_3)) )
  **  (UCharArray.full &(( &( "vy" ) )->ₛ "s") 128 (app ((lut_list (TB) ((sublist (0) (retval) ((app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_3))))))) (T_4)) )
  **  (UCharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full output batch )
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= batch) ” 
  &&  “ (retval <= 128) ” 
  &&  “ ((Zlength (T_4)) = (128 - retval )) ” 
  &&  “ ((Zlength (T_3)) = (128 - retval )) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch <> 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 < k) ” 
  &&  “ (k <= batch_pre) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (input = (input_pre + (k * sizeof(UCHAR)))) ” 
  &&  “ (output = (output_pre + (k * sizeof(UCHAR)))) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ (((batch_pre - retval_2 ) % ( 1 ) ) = 0) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (0 <= 128) ” 
  &&  “ ((Zlength (T_2)) = (128 - retval_2 )) ” 
  &&  “ ((Zlength (T)) = (128 - retval_2 )) ” 
  &&  “ ((retval_2 % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch_pre retval_2 ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 <= batch_pre) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(UCHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ”
  &&  (UCharArray.undef_full output batch )
  **  (UCharArray.full &(( &( "vy" ) )->ₛ "s") 128 (app ((lut_list (TB) ((sublist (0) (retval) ((app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_3))))))) (T_4)) )
  **  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full &(( &( "vx" ) )->ₛ "s") 128 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_3)) )
  **  (UCharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_9 := xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_9_pure -> xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_9_aux.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_10_pure := 
(
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (T_3: (@list Z)) (PreH1 : ((Zlength (T_3)) = (128 - retval ))) (PreH2 : ((retval % ( 1 ) ) = 0)) (PreH3 : (vsetvl_rel 128 batch retval )) (PreH4 : (1 <= retval)) (PreH5 : (retval <= batch)) (PreH6 : ((batch % ( 1 ) ) = 0)) (PreH7 : (0 <= k)) (PreH8 : (batch <> 0)) (PreH9 : (k = (batch_pre - batch ))) (PreH10 : (0 < k)) (PreH11 : (k <= batch_pre)) (PreH12 : (0 <= batch)) (PreH13 : (input = (input_pre + (k * sizeof(UCHAR))))) (PreH14 : (output = (output_pre + (k * sizeof(UCHAR))))) (PreH15 : ((Zlength (A)) = batch_pre)) (PreH16 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH17 : (0 <= retval_2)) (PreH18 : (0 <= 128)) (PreH19 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH20 : ((Zlength (T)) = (128 - retval_2 ))) (PreH21 : ((retval_2 % ( 1 ) ) = 0)) (PreH22 : (vsetvl_rel 128 batch_pre retval_2 )) (PreH23 : (1 <= retval_2)) (PreH24 : (retval_2 <= batch_pre)) (PreH25 : (output_pre <> 0)) (PreH26 : (input_pre <> 0)) (PreH27 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH28 : ((batch_pre % ( 1 ) ) = 0)) (PreH29 : (0 <= 256)) (PreH30 : (0 <= batch_pre)) (PreH31 : (batch_pre <> 0)) (PreH32 : (0 < batch_pre)) (PreH33 : (batch_pre <= INT64_MAX)) (PreH34 : (input_pre <> 0)) (PreH35 : (output_pre <> 0)) ,
  (UndefStructPredvuint8m8_t ( &( "vy" ) ) )
  **  (UCharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (UCharArray.full &(( &( "vx" ) )->ₛ "s") 128 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_3)) )
  **  ((( &( "n" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> (input + (retval * sizeof(UCHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full output batch )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= 128) ”
) \/
(
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (T_3: (@list Z)) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (retval <= UINT64_MAX)) (PreH3 : (batch >= 0)) (PreH4 : (retval >= 0)) (PreH5 : ((Zlength (T_3)) = (128 - retval ))) (PreH6 : ((retval % ( 1 ) ) = 0)) (PreH7 : (vsetvl_rel 128 batch retval )) (PreH8 : (1 <= retval)) (PreH9 : (retval <= batch)) (PreH10 : ((batch % ( 1 ) ) = 0)) (PreH11 : (0 <= k)) (PreH12 : (batch <> 0)) (PreH13 : (k = (batch_pre - batch ))) (PreH14 : (0 < k)) (PreH15 : (k <= batch_pre)) (PreH16 : (0 <= batch)) (PreH17 : (input = (input_pre + (k * sizeof(UCHAR))))) (PreH18 : (output = (output_pre + (k * sizeof(UCHAR))))) (PreH19 : ((Zlength (A)) = batch_pre)) (PreH20 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH21 : (0 <= retval_2)) (PreH22 : (0 <= 128)) (PreH23 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH24 : ((Zlength (T)) = (128 - retval_2 ))) (PreH25 : ((retval_2 % ( 1 ) ) = 0)) (PreH26 : (vsetvl_rel 128 batch_pre retval_2 )) (PreH27 : (1 <= retval_2)) (PreH28 : (retval_2 <= batch_pre)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH32 : ((batch_pre % ( 1 ) ) = 0)) (PreH33 : (0 <= 256)) (PreH34 : (0 <= batch_pre)) (PreH35 : (batch_pre <> 0)) (PreH36 : (0 < batch_pre)) (PreH37 : (batch_pre <= INT64_MAX)) (PreH38 : (input_pre <> 0)) (PreH39 : (output_pre <> 0)) ,
  (UndefStructPredvuint8m8_t ( &( "vy" ) ) )
  **  (UCharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (UCharArray.full &(( &( "vx" ) )->ₛ "s") 128 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_3)) )
  **  ((( &( "n" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> (input + (retval * sizeof(UCHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full output batch )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (retval <= 128) ”
).

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_10_pure_split_goal_1 := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (T_3: (@list Z)) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (retval <= UINT64_MAX)) (PreH3 : (batch >= 0)) (PreH4 : (retval >= 0)) (PreH5 : ((Zlength (T_3)) = (128 - retval ))) (PreH6 : ((retval % ( 1 ) ) = 0)) (PreH7 : (vsetvl_rel 128 batch retval )) (PreH8 : (1 <= retval)) (PreH9 : (retval <= batch)) (PreH10 : ((batch % ( 1 ) ) = 0)) (PreH11 : (0 <= k)) (PreH12 : (batch <> 0)) (PreH13 : (k = (batch_pre - batch ))) (PreH14 : (0 < k)) (PreH15 : (k <= batch_pre)) (PreH16 : (0 <= batch)) (PreH17 : (input = (input_pre + (k * sizeof(UCHAR))))) (PreH18 : (output = (output_pre + (k * sizeof(UCHAR))))) (PreH19 : ((Zlength (A)) = batch_pre)) (PreH20 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH21 : (0 <= retval_2)) (PreH22 : (0 <= 128)) (PreH23 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH24 : ((Zlength (T)) = (128 - retval_2 ))) (PreH25 : ((retval_2 % ( 1 ) ) = 0)) (PreH26 : (vsetvl_rel 128 batch_pre retval_2 )) (PreH27 : (1 <= retval_2)) (PreH28 : (retval_2 <= batch_pre)) (PreH29 : (output_pre <> 0)) (PreH30 : (input_pre <> 0)) (PreH31 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH32 : ((batch_pre % ( 1 ) ) = 0)) (PreH33 : (0 <= 256)) (PreH34 : (0 <= batch_pre)) (PreH35 : (batch_pre <> 0)) (PreH36 : (0 < batch_pre)) (PreH37 : (batch_pre <= INT64_MAX)) (PreH38 : (input_pre <> 0)) (PreH39 : (output_pre <> 0)) ,
  (UndefStructPredvuint8m8_t ( &( "vy" ) ) )
  **  (UCharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (UCharArray.full &(( &( "vx" ) )->ₛ "s") 128 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_3)) )
  **  ((( &( "n" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> (input + (retval * sizeof(UCHAR))))
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full output batch )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (retval <= 128) ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_10_aux := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (T_3: (@list Z)) (PreH1 : ((Zlength (T_3)) = (128 - retval ))) (PreH2 : ((retval % ( 1 ) ) = 0)) (PreH3 : (vsetvl_rel 128 batch retval )) (PreH4 : (1 <= retval)) (PreH5 : (retval <= batch)) (PreH6 : ((batch % ( 1 ) ) = 0)) (PreH7 : (0 <= k)) (PreH8 : (batch <> 0)) (PreH9 : (k = (batch_pre - batch ))) (PreH10 : (0 < k)) (PreH11 : (k <= batch_pre)) (PreH12 : (0 <= batch)) (PreH13 : (input = (input_pre + (k * sizeof(UCHAR))))) (PreH14 : (output = (output_pre + (k * sizeof(UCHAR))))) (PreH15 : ((Zlength (A)) = batch_pre)) (PreH16 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH17 : (0 <= retval_2)) (PreH18 : (0 <= 128)) (PreH19 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH20 : ((Zlength (T)) = (128 - retval_2 ))) (PreH21 : ((retval_2 % ( 1 ) ) = 0)) (PreH22 : (vsetvl_rel 128 batch_pre retval_2 )) (PreH23 : (1 <= retval_2)) (PreH24 : (retval_2 <= batch_pre)) (PreH25 : (output_pre <> 0)) (PreH26 : (input_pre <> 0)) (PreH27 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH28 : ((batch_pre % ( 1 ) ) = 0)) (PreH29 : (0 <= 256)) (PreH30 : (0 <= batch_pre)) (PreH31 : (batch_pre <> 0)) (PreH32 : (0 < batch_pre)) (PreH33 : (batch_pre <= INT64_MAX)) (PreH34 : (input_pre <> 0)) (PreH35 : (output_pre <> 0)) ,
  (UndefStructPredvuint8m8_t ( &( "vy" ) ) )
  **  (UCharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (UCharArray.full &(( &( "vx" ) )->ₛ "s") 128 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_3)) )
  **  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full output batch )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= 128) ” 
  &&  “ ((Zlength (T_3)) = (128 - retval )) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch <> 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 < k) ” 
  &&  “ (k <= batch_pre) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (input = (input_pre + (k * sizeof(UCHAR)))) ” 
  &&  “ (output = (output_pre + (k * sizeof(UCHAR)))) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ (((batch_pre - retval_2 ) % ( 1 ) ) = 0) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (0 <= 128) ” 
  &&  “ ((Zlength (T_2)) = (128 - retval_2 )) ” 
  &&  “ ((Zlength (T)) = (128 - retval_2 )) ” 
  &&  “ ((retval_2 % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch_pre retval_2 ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 <= batch_pre) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(UCHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ”
  &&  (UCharArray.full table_pre 256 TB )
  **  (UCharArray.full &(( &( "vx" ) )->ₛ "s") 128 (app ((sublist (0) (retval) ((sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A))))) (T_3)) )
  **  (UCharArray.undef_full &(( &( "vy" ) )->ₛ "s") 128 )
  **  (UCharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full output batch )
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_10 := xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_10_pure -> xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_10_aux.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_11_pure := 
(
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (PreH1 : (vsetvl_rel 128 batch retval )) (PreH2 : (1 <= retval)) (PreH3 : (retval <= batch)) (PreH4 : ((batch % ( 1 ) ) = 0)) (PreH5 : (0 <= k)) (PreH6 : (batch <> 0)) (PreH7 : (k = (batch_pre - batch ))) (PreH8 : (0 < k)) (PreH9 : (k <= batch_pre)) (PreH10 : (0 <= batch)) (PreH11 : (input = (input_pre + (k * sizeof(UCHAR))))) (PreH12 : (output = (output_pre + (k * sizeof(UCHAR))))) (PreH13 : ((Zlength (A)) = batch_pre)) (PreH14 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH15 : (0 <= retval_2)) (PreH16 : (0 <= 128)) (PreH17 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH18 : ((Zlength (T)) = (128 - retval_2 ))) (PreH19 : ((retval_2 % ( 1 ) ) = 0)) (PreH20 : (vsetvl_rel 128 batch_pre retval_2 )) (PreH21 : (1 <= retval_2)) (PreH22 : (retval_2 <= batch_pre)) (PreH23 : (output_pre <> 0)) (PreH24 : (input_pre <> 0)) (PreH25 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH26 : ((batch_pre % ( 1 ) ) = 0)) (PreH27 : (0 <= 256)) (PreH28 : (0 <= batch_pre)) (PreH29 : (batch_pre <> 0)) (PreH30 : (0 < batch_pre)) (PreH31 : (batch_pre <= INT64_MAX)) (PreH32 : (input_pre <> 0)) (PreH33 : (output_pre <> 0)) ,
  (UndefStructPredvuint8m8_t ( &( "vx" ) ) )
  **  ((( &( "n" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full output batch )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= batch) ” 
  &&  “ (retval <= 128) ”
) \/
(
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (retval <= UINT64_MAX)) (PreH3 : (batch >= 0)) (PreH4 : (retval >= 0)) (PreH5 : ((retval % ( 1 ) ) = 0)) (PreH6 : (vsetvl_rel 128 batch retval )) (PreH7 : (1 <= retval)) (PreH8 : (retval <= batch)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= k)) (PreH11 : (batch <> 0)) (PreH12 : (k = (batch_pre - batch ))) (PreH13 : (0 < k)) (PreH14 : (k <= batch_pre)) (PreH15 : (0 <= batch)) (PreH16 : (input = (input_pre + (k * sizeof(UCHAR))))) (PreH17 : (output = (output_pre + (k * sizeof(UCHAR))))) (PreH18 : ((Zlength (A)) = batch_pre)) (PreH19 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH20 : (0 <= retval_2)) (PreH21 : (0 <= 128)) (PreH22 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH23 : ((Zlength (T)) = (128 - retval_2 ))) (PreH24 : ((retval_2 % ( 1 ) ) = 0)) (PreH25 : (vsetvl_rel 128 batch_pre retval_2 )) (PreH26 : (1 <= retval_2)) (PreH27 : (retval_2 <= batch_pre)) (PreH28 : (output_pre <> 0)) (PreH29 : (input_pre <> 0)) (PreH30 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH31 : ((batch_pre % ( 1 ) ) = 0)) (PreH32 : (0 <= 256)) (PreH33 : (0 <= batch_pre)) (PreH34 : (batch_pre <> 0)) (PreH35 : (0 < batch_pre)) (PreH36 : (batch_pre <= INT64_MAX)) (PreH37 : (input_pre <> 0)) (PreH38 : (output_pre <> 0)) ,
  (UndefStructPredvuint8m8_t ( &( "vx" ) ) )
  **  ((( &( "n" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full output batch )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (retval <= 128) ”
).

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_11_pure_split_goal_1 := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (PreH1 : (batch <= UINT64_MAX)) (PreH2 : (retval <= UINT64_MAX)) (PreH3 : (batch >= 0)) (PreH4 : (retval >= 0)) (PreH5 : ((retval % ( 1 ) ) = 0)) (PreH6 : (vsetvl_rel 128 batch retval )) (PreH7 : (1 <= retval)) (PreH8 : (retval <= batch)) (PreH9 : ((batch % ( 1 ) ) = 0)) (PreH10 : (0 <= k)) (PreH11 : (batch <> 0)) (PreH12 : (k = (batch_pre - batch ))) (PreH13 : (0 < k)) (PreH14 : (k <= batch_pre)) (PreH15 : (0 <= batch)) (PreH16 : (input = (input_pre + (k * sizeof(UCHAR))))) (PreH17 : (output = (output_pre + (k * sizeof(UCHAR))))) (PreH18 : ((Zlength (A)) = batch_pre)) (PreH19 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH20 : (0 <= retval_2)) (PreH21 : (0 <= 128)) (PreH22 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH23 : ((Zlength (T)) = (128 - retval_2 ))) (PreH24 : ((retval_2 % ( 1 ) ) = 0)) (PreH25 : (vsetvl_rel 128 batch_pre retval_2 )) (PreH26 : (1 <= retval_2)) (PreH27 : (retval_2 <= batch_pre)) (PreH28 : (output_pre <> 0)) (PreH29 : (input_pre <> 0)) (PreH30 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH31 : ((batch_pre % ( 1 ) ) = 0)) (PreH32 : (0 <= 256)) (PreH33 : (0 <= batch_pre)) (PreH34 : (batch_pre <> 0)) (PreH35 : (0 < batch_pre)) (PreH36 : (batch_pre <= INT64_MAX)) (PreH37 : (input_pre <> 0)) (PreH38 : (output_pre <> 0)) ,
  (UndefStructPredvuint8m8_t ( &( "vx" ) ) )
  **  ((( &( "n" ) )) # UInt64  |-> retval)
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full output batch )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (retval <= 128) ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_11_aux := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval_2: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k: Z) (retval: Z) (PreH1 : (vsetvl_rel 128 batch retval )) (PreH2 : (1 <= retval)) (PreH3 : (retval <= batch)) (PreH4 : ((batch % ( 1 ) ) = 0)) (PreH5 : (0 <= k)) (PreH6 : (batch <> 0)) (PreH7 : (k = (batch_pre - batch ))) (PreH8 : (0 < k)) (PreH9 : (k <= batch_pre)) (PreH10 : (0 <= batch)) (PreH11 : (input = (input_pre + (k * sizeof(UCHAR))))) (PreH12 : (output = (output_pre + (k * sizeof(UCHAR))))) (PreH13 : ((Zlength (A)) = batch_pre)) (PreH14 : (((batch_pre - retval_2 ) % ( 1 ) ) = 0)) (PreH15 : (0 <= retval_2)) (PreH16 : (0 <= 128)) (PreH17 : ((Zlength (T_2)) = (128 - retval_2 ))) (PreH18 : ((Zlength (T)) = (128 - retval_2 ))) (PreH19 : ((retval_2 % ( 1 ) ) = 0)) (PreH20 : (vsetvl_rel 128 batch_pre retval_2 )) (PreH21 : (1 <= retval_2)) (PreH22 : (retval_2 <= batch_pre)) (PreH23 : (output_pre <> 0)) (PreH24 : (input_pre <> 0)) (PreH25 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH26 : ((batch_pre % ( 1 ) ) = 0)) (PreH27 : (0 <= 256)) (PreH28 : (0 <= batch_pre)) (PreH29 : (batch_pre <> 0)) (PreH30 : (0 < batch_pre)) (PreH31 : (batch_pre <= INT64_MAX)) (PreH32 : (input_pre <> 0)) (PreH33 : (output_pre <> 0)) ,
  (UndefStructPredvuint8m8_t ( &( "vx" ) ) )
  **  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full output batch )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= batch) ” 
  &&  “ (retval <= 128) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch <> 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 < k) ” 
  &&  “ (k <= batch_pre) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (input = (input_pre + (k * sizeof(UCHAR)))) ” 
  &&  “ (output = (output_pre + (k * sizeof(UCHAR)))) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ (((batch_pre - retval_2 ) % ( 1 ) ) = 0) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (0 <= 128) ” 
  &&  “ ((Zlength (T_2)) = (128 - retval_2 )) ” 
  &&  “ ((Zlength (T)) = (128 - retval_2 )) ” 
  &&  “ ((retval_2 % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch_pre retval_2 ) ” 
  &&  “ (1 <= retval_2) ” 
  &&  “ (retval_2 <= batch_pre) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(UCHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ”
  &&  (UCharArray.full input batch (sublist (((Zlength (A)) - batch )) ((Zlength (A))) (A)) )
  **  (UCharArray.undef_full &(( &( "vx" ) )->ₛ "s") 128 )
  **  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full output batch )
  **  (UCharArray.full table_pre 256 TB )
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_11 := xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_11_pure -> xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_11_aux.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_12_pure := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k: Z) (PreH1 : (batch <> 0)) (PreH2 : (k = (batch_pre - batch ))) (PreH3 : (0 < k)) (PreH4 : (k <= batch_pre)) (PreH5 : (0 <= batch)) (PreH6 : (input = (input_pre + (k * sizeof(UCHAR))))) (PreH7 : (output = (output_pre + (k * sizeof(UCHAR))))) (PreH8 : ((Zlength (A)) = batch_pre)) (PreH9 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH10 : (0 <= retval)) (PreH11 : (0 <= 128)) (PreH12 : ((Zlength (T_2)) = (128 - retval ))) (PreH13 : ((Zlength (T)) = (128 - retval ))) (PreH14 : ((retval % ( 1 ) ) = 0)) (PreH15 : (vsetvl_rel 128 batch_pre retval )) (PreH16 : (1 <= retval)) (PreH17 : (retval <= batch_pre)) (PreH18 : (output_pre <> 0)) (PreH19 : (input_pre <> 0)) (PreH20 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH21 : ((batch_pre % ( 1 ) ) = 0)) (PreH22 : (0 <= 256)) (PreH23 : (0 <= batch_pre)) (PreH24 : (batch_pre <> 0)) (PreH25 : (0 < batch_pre)) (PreH26 : (batch_pre <= INT64_MAX)) (PreH27 : (input_pre <> 0)) (PreH28 : (output_pre <> 0)) ,
  ((( &( "n" ) )) # UInt64  |->_)
  **  ((( &( "batch" ) )) # UInt64  |-> batch)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "table" ) )) # Ptr  |-> table_pre)
  **  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full output batch )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (0 < batch) ” 
  &&  “ (batch <= INT64_MAX) ”
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_12_aux := 
forall (table_pre: Z) (output_pre: Z) (input_pre: Z) (batch_pre: Z) (TB: (@list Z)) (A: (@list Z)) (retval: Z) (T: (@list Z)) (T_2: (@list Z)) (output: Z) (input: Z) (batch: Z) (k: Z) (PreH1 : (batch <> 0)) (PreH2 : (k = (batch_pre - batch ))) (PreH3 : (0 < k)) (PreH4 : (k <= batch_pre)) (PreH5 : (0 <= batch)) (PreH6 : (input = (input_pre + (k * sizeof(UCHAR))))) (PreH7 : (output = (output_pre + (k * sizeof(UCHAR))))) (PreH8 : ((Zlength (A)) = batch_pre)) (PreH9 : (((batch_pre - retval ) % ( 1 ) ) = 0)) (PreH10 : (0 <= retval)) (PreH11 : (0 <= 128)) (PreH12 : ((Zlength (T_2)) = (128 - retval ))) (PreH13 : ((Zlength (T)) = (128 - retval ))) (PreH14 : ((retval % ( 1 ) ) = 0)) (PreH15 : (vsetvl_rel 128 batch_pre retval )) (PreH16 : (1 <= retval)) (PreH17 : (retval <= batch_pre)) (PreH18 : (output_pre <> 0)) (PreH19 : (input_pre <> 0)) (PreH20 : ((batch_pre % ( sizeof(UCHAR) ) ) = 0)) (PreH21 : ((batch_pre % ( 1 ) ) = 0)) (PreH22 : (0 <= 256)) (PreH23 : (0 <= batch_pre)) (PreH24 : (batch_pre <> 0)) (PreH25 : (0 < batch_pre)) (PreH26 : (batch_pre <= INT64_MAX)) (PreH27 : (input_pre <> 0)) (PreH28 : (output_pre <> 0)) ,
  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full output batch )
  **  (UCharArray.full table_pre 256 TB )
|--
  “ (0 < batch) ” 
  &&  “ (batch <= INT64_MAX) ” 
  &&  “ ((batch % ( 1 ) ) = 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (batch <> 0) ” 
  &&  “ (k = (batch_pre - batch )) ” 
  &&  “ (0 < k) ” 
  &&  “ (k <= batch_pre) ” 
  &&  “ (0 <= batch) ” 
  &&  “ (input = (input_pre + (k * sizeof(UCHAR)))) ” 
  &&  “ (output = (output_pre + (k * sizeof(UCHAR)))) ” 
  &&  “ ((Zlength (A)) = batch_pre) ” 
  &&  “ (((batch_pre - retval ) % ( 1 ) ) = 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= 128) ” 
  &&  “ ((Zlength (T_2)) = (128 - retval )) ” 
  &&  “ ((Zlength (T)) = (128 - retval )) ” 
  &&  “ ((retval % ( 1 ) ) = 0) ” 
  &&  “ (vsetvl_rel 128 batch_pre retval ) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval <= batch_pre) ” 
  &&  “ (output_pre <> 0) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ ((batch_pre % ( sizeof(UCHAR) ) ) = 0) ” 
  &&  “ ((batch_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <> 0) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (output_pre <> 0) ”
  &&  (UCharArray.full input_pre k (sublist (0) (k) (A)) )
  **  (UCharArray.full input batch (sublist (k) (batch_pre) (A)) )
  **  (UCharArray.full output_pre k (lut_list (TB) ((sublist (0) (k) (A)))) )
  **  (UCharArray.undef_full output batch )
  **  (UCharArray.full table_pre 256 TB )
.

Definition xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_12 := xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_12_pure -> xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_12_aux.

Module Type VC_Correct.

Include lut_u8_Strategy_Correct.
Include mod1_Strategy_Correct.

Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_safety_wit_1 : xnn_x8_lut_ukernel__rvv_u8v_safety_wit_1.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_safety_wit_2 : xnn_x8_lut_ukernel__rvv_u8v_safety_wit_2.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_safety_wit_3 : xnn_x8_lut_ukernel__rvv_u8v_safety_wit_3.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_safety_wit_4 : xnn_x8_lut_ukernel__rvv_u8v_safety_wit_4.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_safety_wit_5 : xnn_x8_lut_ukernel__rvv_u8v_safety_wit_5.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_safety_wit_6 : xnn_x8_lut_ukernel__rvv_u8v_safety_wit_6.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_safety_wit_7 : xnn_x8_lut_ukernel__rvv_u8v_safety_wit_7.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_safety_wit_8 : xnn_x8_lut_ukernel__rvv_u8v_safety_wit_8.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_safety_wit_9 : xnn_x8_lut_ukernel__rvv_u8v_safety_wit_9.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_safety_wit_10 : xnn_x8_lut_ukernel__rvv_u8v_safety_wit_10.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_entail_wit_1 : xnn_x8_lut_ukernel__rvv_u8v_entail_wit_1.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_entail_wit_2 : xnn_x8_lut_ukernel__rvv_u8v_entail_wit_2.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_return_wit_1 : xnn_x8_lut_ukernel__rvv_u8v_return_wit_1.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_1_pure : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_1_pure.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_1 : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_1.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_2_pure : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_2_pure.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_2 : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_2.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_3_pure : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_3_pure.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_3 : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_3.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_4_pure : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_4_pure.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_4 : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_4.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_5_pure : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_5_pure.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_5 : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_5.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_6_pure : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_6_pure.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_6 : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_6.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_7_pure : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_7_pure.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_7 : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_7.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_8_pure : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_8_pure.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_8 : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_8.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_9_pure : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_9_pure.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_9 : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_9.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_10_pure : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_10_pure.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_10 : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_10.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_11_pure : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_11_pure.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_11 : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_11.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_12_pure : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_12_pure.
Axiom proof_of_xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_12 : xnn_x8_lut_ukernel__rvv_u8v_partial_solve_wit_12.

End VC_Correct.
