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
Require Import VclampSpec.VclampSpec.
Require Import VektoSpec.Observation.
Require Import VclampSpec.BridgeSpec.
Local Open Scope sac.
From VclampBridgeS8 Require Import bytes_s8_strategy_goal.
From VclampBridgeS8 Require Import bytes_s8_strategy_proof.

(*----- Function compare_outputs_s8 -----*)

Definition compare_outputs_s8_safety_wit_1 := 
forall (n_pre: Z) (right_pre: Z) (left_pre: Z) (Y: (@list Z)) (X: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : ((Zlength (X)) = n_pre)) (PreH4 : ((Zlength (Y)) = n_pre)) ,
  ((( &( "i" ) )) # UInt64  |->_)
  **  ((( &( "left" ) )) # Ptr  |-> left_pre)
  **  ((( &( "right" ) )) # Ptr  |-> right_pre)
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  (CharArray.full left_pre n_pre X )
  **  (CharArray.full right_pre n_pre Y )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition compare_outputs_s8_safety_wit_2 := 
forall (n_pre: Z) (right_pre: Z) (left_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : ((Znth i X 0) <> (Znth i Y 0))) (PreH2 : (0 <= n_pre)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : ((Zlength (X)) = n_pre)) (PreH7 : ((Zlength (Y)) = n_pre)) (PreH8 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  (CharArray.full right_pre n_pre Y )
  **  (CharArray.full left_pre n_pre X )
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "left" ) )) # Ptr  |-> left_pre)
  **  ((( &( "right" ) )) # Ptr  |-> right_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition compare_outputs_s8_safety_wit_3 := 
forall (n_pre: Z) (right_pre: Z) (left_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : ((Znth i X 0) = (Znth i Y 0))) (PreH2 : (0 <= n_pre)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : ((Zlength (X)) = n_pre)) (PreH7 : ((Zlength (Y)) = n_pre)) (PreH8 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  (CharArray.full right_pre n_pre Y )
  **  (CharArray.full left_pre n_pre X )
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "left" ) )) # Ptr  |-> left_pre)
  **  ((( &( "right" ) )) # Ptr  |-> right_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition compare_outputs_s8_safety_wit_4 := 
forall (n_pre: Z) (right_pre: Z) (left_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (X)) = n_pre)) (PreH5 : ((Zlength (Y)) = n_pre)) (PreH6 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "left" ) )) # Ptr  |-> left_pre)
  **  ((( &( "right" ) )) # Ptr  |-> right_pre)
  **  (CharArray.full left_pre n_pre X )
  **  (CharArray.full right_pre n_pre Y )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition compare_outputs_s8_entail_wit_1 := 
(
forall (n_pre: Z) (right_pre: Z) (left_pre: Z) (Y: (@list Z)) (X: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : ((Zlength (X)) = n_pre)) (PreH4 : ((Zlength (Y)) = n_pre)) ,
  (CharArray.full left_pre n_pre X )
  **  (CharArray.full right_pre n_pre Y )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ ((Zlength (X)) = n_pre) ” 
  &&  “ ((Zlength (Y)) = n_pre) ” 
  &&  “ ((sublist (0) (0) (X)) = (sublist (0) (0) (Y))) ”
  &&  (CharArray.full left_pre n_pre X )
  **  (CharArray.full right_pre n_pre Y )
) \/
(
forall (n_pre: Z) (Y: (@list Z)) (X: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : ((Zlength (X)) = n_pre)) (PreH4 : ((Zlength (Y)) = n_pre)) ,
  TT && emp 
|--
  “ ((sublist (0) (0) (X)) = (sublist (0) (0) (Y))) ”
  &&  emp
).

Definition compare_outputs_s8_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (Y: (@list Z)) (X: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : ((Zlength (X)) = n_pre)) (PreH4 : ((Zlength (Y)) = n_pre)) ,
  ((sublist (0) (0) (X)) = (sublist (0) (0) (Y)))
.

Definition compare_outputs_s8_entail_wit_2 := 
(
forall (n_pre: Z) (right_pre: Z) (left_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : ((Znth i X 0) = (Znth i Y 0))) (PreH2 : (0 <= n_pre)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : ((Zlength (X)) = n_pre)) (PreH7 : ((Zlength (Y)) = n_pre)) (PreH8 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  (CharArray.full right_pre n_pre Y )
  **  (CharArray.full left_pre n_pre X )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ ((Zlength (X)) = n_pre) ” 
  &&  “ ((Zlength (Y)) = n_pre) ” 
  &&  “ ((sublist (0) ((i + 1 )) (X)) = (sublist (0) ((i + 1 )) (Y))) ”
  &&  (CharArray.full left_pre n_pre X )
  **  (CharArray.full right_pre n_pre Y )
) \/
(
forall (n_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : ((Znth i X 0) = (Znth i Y 0))) (PreH2 : (0 <= n_pre)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : ((Zlength (X)) = n_pre)) (PreH7 : ((Zlength (Y)) = n_pre)) (PreH8 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  TT && emp 
|--
  “ ((sublist (0) ((i + 1 )) (X)) = (sublist (0) ((i + 1 )) (Y))) ”
  &&  emp
).

Definition compare_outputs_s8_entail_wit_2_split_goal_1 := 
forall (n_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : ((Znth i X 0) = (Znth i Y 0))) (PreH2 : (0 <= n_pre)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : ((Zlength (X)) = n_pre)) (PreH7 : ((Zlength (Y)) = n_pre)) (PreH8 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  ((sublist (0) ((i + 1 )) (X)) = (sublist (0) ((i + 1 )) (Y)))
.

Definition compare_outputs_s8_return_wit_1 := 
(
forall (n_pre: Z) (right_pre: Z) (left_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (X)) = n_pre)) (PreH5 : ((Zlength (Y)) = n_pre)) (PreH6 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  (CharArray.full left_pre n_pre X )
  **  (CharArray.full right_pre n_pre Y )
|--
  “ (1 = (cmp_ret (X) (Y))) ”
  &&  (CharArray.full left_pre n_pre X )
  **  (CharArray.full right_pre n_pre Y )
) \/
(
forall (n_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (X)) = n_pre)) (PreH5 : ((Zlength (Y)) = n_pre)) (PreH6 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  TT && emp 
|--
  “ (1 = (cmp_ret (X) (Y))) ”
  &&  emp
).

Definition compare_outputs_s8_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (X)) = n_pre)) (PreH5 : ((Zlength (Y)) = n_pre)) (PreH6 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  (1 = (cmp_ret (X) (Y)))
.

Definition compare_outputs_s8_return_wit_2 := 
(
forall (n_pre: Z) (right_pre: Z) (left_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : ((Znth i X 0) <> (Znth i Y 0))) (PreH2 : (0 <= n_pre)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : ((Zlength (X)) = n_pre)) (PreH7 : ((Zlength (Y)) = n_pre)) (PreH8 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  (CharArray.full right_pre n_pre Y )
  **  (CharArray.full left_pre n_pre X )
|--
  “ (0 = (cmp_ret (X) (Y))) ”
  &&  (CharArray.full left_pre n_pre X )
  **  (CharArray.full right_pre n_pre Y )
) \/
(
forall (n_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : ((Znth i X 0) <> (Znth i Y 0))) (PreH2 : (0 <= n_pre)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : ((Zlength (X)) = n_pre)) (PreH7 : ((Zlength (Y)) = n_pre)) (PreH8 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  TT && emp 
|--
  “ (0 = (cmp_ret (X) (Y))) ”
  &&  emp
).

Definition compare_outputs_s8_return_wit_2_split_goal_1 := 
forall (n_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : ((Znth i X 0) <> (Znth i Y 0))) (PreH2 : (0 <= n_pre)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : ((Zlength (X)) = n_pre)) (PreH7 : ((Zlength (Y)) = n_pre)) (PreH8 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  (0 = (cmp_ret (X) (Y)))
.

Definition compare_outputs_s8_partial_solve_wit_1 := 
forall (n_pre: Z) (right_pre: Z) (left_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (X)) = n_pre)) (PreH5 : ((Zlength (Y)) = n_pre)) (PreH6 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  (CharArray.full left_pre n_pre X )
  **  (CharArray.full right_pre n_pre Y )
|--
  “ (0 <= n_pre) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ ((Zlength (X)) = n_pre) ” 
  &&  “ ((Zlength (Y)) = n_pre) ” 
  &&  “ ((sublist (0) (i) (X)) = (sublist (0) (i) (Y))) ”
  &&  (((left_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i X 0))
  **  (CharArray.missing_i left_pre i 0 n_pre X )
  **  (CharArray.full right_pre n_pre Y )
.

Definition compare_outputs_s8_partial_solve_wit_2 := 
forall (n_pre: Z) (right_pre: Z) (left_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((Zlength (X)) = n_pre)) (PreH6 : ((Zlength (Y)) = n_pre)) (PreH7 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  (CharArray.full left_pre n_pre X )
  **  (CharArray.full right_pre n_pre Y )
|--
  “ (0 <= n_pre) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ ((Zlength (X)) = n_pre) ” 
  &&  “ ((Zlength (Y)) = n_pre) ” 
  &&  “ ((sublist (0) (i) (X)) = (sublist (0) (i) (Y))) ”
  &&  (((right_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i Y 0))
  **  (CharArray.missing_i right_pre i 0 n_pre Y )
  **  (CharArray.full left_pre n_pre X )
.

(*----- Function cex_s8 -----*)

Definition cex_s8_return_wit_1 := 
(
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (retval: Z) (PreH1 : (retval = (cmp_ret ((a_out (lo) (hi) (batch_pre) (L) (batch_pre))) ((b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)))))) (PreH2 : (0 <= (batch_pre + 15 ))) (PreH3 : (0 <= batch_pre)) (PreH4 : (batch_pre = 64)) (PreH5 : (input_pre <> 0)) (PreH6 : (out_neon_pre <> 0)) (PreH7 : (out_avx2_pre <> 0)) (PreH8 : (params_pre <> 0)) (PreH9 : ((-128) <= hi)) (PreH10 : (hi < lo)) (PreH11 : (lo <= 127)) ,
  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  (CharArray.full out_avx2_pre batch_pre (b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
|--
  EX (X: (@list Z))  (Y: (@list Z)) ,
  “ (retval = 0) ” 
  &&  “ (outputs_differ X Y ) ”
  &&  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.full out_neon_pre batch_pre X )
  **  (CharArray.full out_avx2_pre batch_pre Y )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
) \/
(
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (retval: Z) (PreH1 : (retval = (cmp_ret ((a_out (lo) (hi) (batch_pre) (L) (batch_pre))) ((b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)))))) (PreH2 : (0 <= (batch_pre + 15 ))) (PreH3 : (0 <= batch_pre)) (PreH4 : (batch_pre = 64)) (PreH5 : (input_pre <> 0)) (PreH6 : (out_neon_pre <> 0)) (PreH7 : (out_avx2_pre <> 0)) (PreH8 : (params_pre <> 0)) (PreH9 : ((-128) <= hi)) (PreH10 : (hi < lo)) (PreH11 : (lo <= 127)) ,
  TT && emp 
|--
  “ (outputs_differ (a_out (lo) (hi) (64) (L) (64)) (b8s_out (lo) (hi) (64) (L) (64)) ) ” 
  &&  “ (retval = 0) ”
  &&  emp
).

Definition cex_s8_return_wit_1_split_goal_1 := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (retval: Z) (PreH1 : (retval = (cmp_ret ((a_out (lo) (hi) (batch_pre) (L) (batch_pre))) ((b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)))))) (PreH2 : (0 <= (batch_pre + 15 ))) (PreH3 : (0 <= batch_pre)) (PreH4 : (batch_pre = 64)) (PreH5 : (input_pre <> 0)) (PreH6 : (out_neon_pre <> 0)) (PreH7 : (out_avx2_pre <> 0)) (PreH8 : (params_pre <> 0)) (PreH9 : ((-128) <= hi)) (PreH10 : (hi < lo)) (PreH11 : (lo <= 127)) ,
  (outputs_differ (a_out (lo) (hi) (64) (L) (64)) (b8s_out (lo) (hi) (64) (L) (64)) )
.

Definition cex_s8_return_wit_1_split_goal_2 := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (retval: Z) (PreH1 : (retval = (cmp_ret ((a_out (lo) (hi) (batch_pre) (L) (batch_pre))) ((b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)))))) (PreH2 : (0 <= (batch_pre + 15 ))) (PreH3 : (0 <= batch_pre)) (PreH4 : (batch_pre = 64)) (PreH5 : (input_pre <> 0)) (PreH6 : (out_neon_pre <> 0)) (PreH7 : (out_avx2_pre <> 0)) (PreH8 : (params_pre <> 0)) (PreH9 : ((-128) <= hi)) (PreH10 : (hi < lo)) (PreH11 : (lo <= 127)) ,
  (retval = 0)
.

Definition cex_s8_partial_solve_wit_1_pure := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre = 64)) (PreH2 : (input_pre <> 0)) (PreH3 : (out_neon_pre <> 0)) (PreH4 : (out_avx2_pre <> 0)) (PreH5 : (params_pre <> 0)) (PreH6 : ((-128) <= hi)) (PreH7 : (hi < lo)) (PreH8 : (lo <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.undef_full out_neon_pre batch_pre )
  **  (CharArray.undef_full out_avx2_pre batch_pre )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
|--
  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ ((-128) <= lo) ” 
  &&  “ (lo <= 127) ” 
  &&  “ ((-128) <= hi) ” 
  &&  “ (hi <= 127) ”
.

Definition cex_s8_partial_solve_wit_1_aux := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre = 64)) (PreH2 : (input_pre <> 0)) (PreH3 : (out_neon_pre <> 0)) (PreH4 : (out_avx2_pre <> 0)) (PreH5 : (params_pre <> 0)) (PreH6 : ((-128) <= hi)) (PreH7 : (hi < lo)) (PreH8 : (lo <= 127)) ,
  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.undef_full out_neon_pre batch_pre )
  **  (CharArray.undef_full out_avx2_pre batch_pre )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
|--
  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ ((-128) <= lo) ” 
  &&  “ (lo <= 127) ” 
  &&  “ ((-128) <= hi) ” 
  &&  “ (hi <= 127) ” 
  &&  “ (batch_pre = 64) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_avx2_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ ((-128) <= hi) ” 
  &&  “ (hi < lo) ” 
  &&  “ (lo <= 127) ”
  &&  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.undef_full out_neon_pre batch_pre )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
  **  (CharArray.undef_full out_avx2_pre batch_pre )
.

Definition cex_s8_partial_solve_wit_1 := cex_s8_partial_solve_wit_1_pure -> cex_s8_partial_solve_wit_1_aux.

Definition cex_s8_partial_solve_wit_2_pure := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre = 64)) (PreH2 : (input_pre <> 0)) (PreH3 : (out_neon_pre <> 0)) (PreH4 : (out_avx2_pre <> 0)) (PreH5 : (params_pre <> 0)) (PreH6 : ((-128) <= hi)) (PreH7 : (hi < lo)) (PreH8 : (lo <= 127)) ,
  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.undef_full out_avx2_pre batch_pre )
|--
  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_avx2_pre <> 0) ” 
  &&  “ ((-128) <= lo) ” 
  &&  “ (lo <= 127) ” 
  &&  “ ((-128) <= hi) ” 
  &&  “ (hi <= 127) ”
.

Definition cex_s8_partial_solve_wit_2_aux := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre = 64)) (PreH2 : (input_pre <> 0)) (PreH3 : (out_neon_pre <> 0)) (PreH4 : (out_avx2_pre <> 0)) (PreH5 : (params_pre <> 0)) (PreH6 : ((-128) <= hi)) (PreH7 : (hi < lo)) (PreH8 : (lo <= 127)) ,
  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
  **  (CharArray.undef_full out_avx2_pre batch_pre )
|--
  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_avx2_pre <> 0) ” 
  &&  “ ((-128) <= lo) ” 
  &&  “ (lo <= 127) ” 
  &&  “ ((-128) <= hi) ” 
  &&  “ (hi <= 127) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre = 64) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_avx2_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ ((-128) <= hi) ” 
  &&  “ (hi < lo) ” 
  &&  “ (lo <= 127) ”
  &&  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.undef_full out_avx2_pre batch_pre )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
  **  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
.

Definition cex_s8_partial_solve_wit_2 := cex_s8_partial_solve_wit_2_pure -> cex_s8_partial_solve_wit_2_aux.

Definition cex_s8_partial_solve_wit_3_pure := 
(
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (0 <= batch_pre)) (PreH2 : (batch_pre = 64)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_avx2_pre <> 0)) (PreH6 : (params_pre <> 0)) (PreH7 : ((-128) <= hi)) (PreH8 : (hi < lo)) (PreH9 : (lo <= 127)) ,
  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.full out_avx2_pre batch_pre (b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
  **  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ ((Zlength ((a_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ” 
  &&  “ ((Zlength ((b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ” 
  &&  “ ((Zlength ((b8s_out (lo) (hi) (64) (L) (64)))) = 64) ” 
  &&  “ ((Zlength ((a_out (lo) (hi) (64) (L) (64)))) = 64) ”
) \/
(
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (hi >= INT_MIN)) (PreH6 : (lo >= INT_MIN)) (PreH7 : (0 <= (batch_pre + 15 ))) (PreH8 : (0 <= batch_pre)) (PreH9 : (batch_pre = 64)) (PreH10 : (input_pre <> 0)) (PreH11 : (out_neon_pre <> 0)) (PreH12 : (out_avx2_pre <> 0)) (PreH13 : (params_pre <> 0)) (PreH14 : ((-128) <= hi)) (PreH15 : (hi < lo)) (PreH16 : (lo <= 127)) ,
  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.full out_avx2_pre batch_pre (b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
  **  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((Zlength ((a_out (lo) (hi) (64) (L) (64)))) = 64) ” 
  &&  “ ((Zlength ((b8s_out (lo) (hi) (64) (L) (64)))) = 64) ” 
  &&  “ ((Zlength ((b8s_out (lo) (hi) (64) (L) (64)))) = 64) ” 
  &&  “ ((Zlength ((a_out (lo) (hi) (64) (L) (64)))) = 64) ”
).

Definition cex_s8_partial_solve_wit_3_pure_split_goal_1 := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (hi >= INT_MIN)) (PreH6 : (lo >= INT_MIN)) (PreH7 : (0 <= (batch_pre + 15 ))) (PreH8 : (0 <= batch_pre)) (PreH9 : (batch_pre = 64)) (PreH10 : (input_pre <> 0)) (PreH11 : (out_neon_pre <> 0)) (PreH12 : (out_avx2_pre <> 0)) (PreH13 : (params_pre <> 0)) (PreH14 : ((-128) <= hi)) (PreH15 : (hi < lo)) (PreH16 : (lo <= 127)) ,
  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.full out_avx2_pre batch_pre (b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
  **  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((Zlength ((a_out (lo) (hi) (64) (L) (64)))) = 64) ”
.

Definition cex_s8_partial_solve_wit_3_pure_split_goal_2 := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (hi >= INT_MIN)) (PreH6 : (lo >= INT_MIN)) (PreH7 : (0 <= (batch_pre + 15 ))) (PreH8 : (0 <= batch_pre)) (PreH9 : (batch_pre = 64)) (PreH10 : (input_pre <> 0)) (PreH11 : (out_neon_pre <> 0)) (PreH12 : (out_avx2_pre <> 0)) (PreH13 : (params_pre <> 0)) (PreH14 : ((-128) <= hi)) (PreH15 : (hi < lo)) (PreH16 : (lo <= 127)) ,
  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.full out_avx2_pre batch_pre (b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
  **  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((Zlength ((b8s_out (lo) (hi) (64) (L) (64)))) = 64) ”
.

Definition cex_s8_partial_solve_wit_3_pure_split_goal_3 := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (hi >= INT_MIN)) (PreH6 : (lo >= INT_MIN)) (PreH7 : (0 <= (batch_pre + 15 ))) (PreH8 : (0 <= batch_pre)) (PreH9 : (batch_pre = 64)) (PreH10 : (input_pre <> 0)) (PreH11 : (out_neon_pre <> 0)) (PreH12 : (out_avx2_pre <> 0)) (PreH13 : (params_pre <> 0)) (PreH14 : ((-128) <= hi)) (PreH15 : (hi < lo)) (PreH16 : (lo <= 127)) ,
  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.full out_avx2_pre batch_pre (b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
  **  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((Zlength ((b8s_out (lo) (hi) (64) (L) (64)))) = 64) ”
.

Definition cex_s8_partial_solve_wit_3_pure_split_goal_4 := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (hi >= INT_MIN)) (PreH6 : (lo >= INT_MIN)) (PreH7 : (0 <= (batch_pre + 15 ))) (PreH8 : (0 <= batch_pre)) (PreH9 : (batch_pre = 64)) (PreH10 : (input_pre <> 0)) (PreH11 : (out_neon_pre <> 0)) (PreH12 : (out_avx2_pre <> 0)) (PreH13 : (params_pre <> 0)) (PreH14 : ((-128) <= hi)) (PreH15 : (hi < lo)) (PreH16 : (lo <= 127)) ,
  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.full out_avx2_pre batch_pre (b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
  **  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((Zlength ((a_out (lo) (hi) (64) (L) (64)))) = 64) ”
.

Definition cex_s8_partial_solve_wit_3_aux := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (0 <= batch_pre)) (PreH2 : (batch_pre = 64)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_avx2_pre <> 0)) (PreH6 : (params_pre <> 0)) (PreH7 : ((-128) <= hi)) (PreH8 : (hi < lo)) (PreH9 : (lo <= 127)) ,
  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.full out_avx2_pre batch_pre (b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
  **  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
|--
  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ ((Zlength ((a_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ” 
  &&  “ ((Zlength ((b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ” 
  &&  “ ((Zlength ((b8s_out (lo) (hi) (64) (L) (64)))) = 64) ” 
  &&  “ ((Zlength ((a_out (lo) (hi) (64) (L) (64)))) = 64) ” 
  &&  “ (0 <= (batch_pre + 15 )) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre = 64) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_avx2_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ ((-128) <= hi) ” 
  &&  “ (hi < lo) ” 
  &&  “ (lo <= 127) ”
  &&  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  (CharArray.full out_avx2_pre batch_pre (b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
.

Definition cex_s8_partial_solve_wit_3 := cex_s8_partial_solve_wit_3_pure -> cex_s8_partial_solve_wit_3_aux.

(*----- Function equivalent_s8 -----*)

Definition equivalent_s8_return_wit_1 := 
(
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (retval: Z) (PreH1 : (retval = (cmp_ret ((a_out (lo) (hi) (batch_pre) (L) (batch_pre))) ((b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)))))) (PreH2 : (0 <= (batch_pre + 15 ))) (PreH3 : (0 <= batch_pre)) (PreH4 : (0 < batch_pre)) (PreH5 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH6 : (input_pre <> 0)) (PreH7 : (out_neon_pre <> 0)) (PreH8 : (out_avx2_pre <> 0)) (PreH9 : (params_pre <> 0)) (PreH10 : ((-128) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 127)) ,
  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  (CharArray.full out_avx2_pre batch_pre (b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
|--
  EX (X: (@list Z))  (Y: (@list Z)) ,
  “ (retval = 1) ” 
  &&  “ (outputs_related X Y ) ”
  &&  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.full out_neon_pre batch_pre X )
  **  (CharArray.full out_avx2_pre batch_pre Y )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
) \/
(
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (retval: Z) (PreH1 : (retval = (cmp_ret ((a_out (lo) (hi) (batch_pre) (L) (batch_pre))) ((b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)))))) (PreH2 : (0 <= (batch_pre + 15 ))) (PreH3 : (0 <= batch_pre)) (PreH4 : (0 < batch_pre)) (PreH5 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH6 : (input_pre <> 0)) (PreH7 : (out_neon_pre <> 0)) (PreH8 : (out_avx2_pre <> 0)) (PreH9 : (params_pre <> 0)) (PreH10 : ((-128) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 127)) ,
  TT && emp 
|--
  “ (outputs_related (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) (b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)) ) ” 
  &&  “ (retval = 1) ”
  &&  emp
).

Definition equivalent_s8_return_wit_1_split_goal_1 := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (retval: Z) (PreH1 : (retval = (cmp_ret ((a_out (lo) (hi) (batch_pre) (L) (batch_pre))) ((b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)))))) (PreH2 : (0 <= (batch_pre + 15 ))) (PreH3 : (0 <= batch_pre)) (PreH4 : (0 < batch_pre)) (PreH5 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH6 : (input_pre <> 0)) (PreH7 : (out_neon_pre <> 0)) (PreH8 : (out_avx2_pre <> 0)) (PreH9 : (params_pre <> 0)) (PreH10 : ((-128) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 127)) ,
  (outputs_related (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) (b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
.

Definition equivalent_s8_return_wit_1_split_goal_2 := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (retval: Z) (PreH1 : (retval = (cmp_ret ((a_out (lo) (hi) (batch_pre) (L) (batch_pre))) ((b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)))))) (PreH2 : (0 <= (batch_pre + 15 ))) (PreH3 : (0 <= batch_pre)) (PreH4 : (0 < batch_pre)) (PreH5 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH6 : (input_pre <> 0)) (PreH7 : (out_neon_pre <> 0)) (PreH8 : (out_avx2_pre <> 0)) (PreH9 : (params_pre <> 0)) (PreH10 : ((-128) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 127)) ,
  (retval = 1)
.

Definition equivalent_s8_partial_solve_wit_1_pure := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (0 < batch_pre)) (PreH2 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_avx2_pre <> 0)) (PreH6 : (params_pre <> 0)) (PreH7 : ((-128) <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= 127)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.undef_full out_neon_pre batch_pre )
  **  (CharArray.undef_full out_avx2_pre batch_pre )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
|--
  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ ((-128) <= lo) ” 
  &&  “ (lo <= 127) ” 
  &&  “ ((-128) <= hi) ” 
  &&  “ (hi <= 127) ”
.

Definition equivalent_s8_partial_solve_wit_1_aux := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (0 < batch_pre)) (PreH2 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_avx2_pre <> 0)) (PreH6 : (params_pre <> 0)) (PreH7 : ((-128) <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= 127)) ,
  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.undef_full out_neon_pre batch_pre )
  **  (CharArray.undef_full out_avx2_pre batch_pre )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
|--
  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ ((-128) <= lo) ” 
  &&  “ (lo <= 127) ” 
  &&  “ ((-128) <= hi) ” 
  &&  “ (hi <= 127) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_avx2_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ ((-128) <= lo) ” 
  &&  “ (lo <= hi) ” 
  &&  “ (hi <= 127) ”
  &&  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.undef_full out_neon_pre batch_pre )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
  **  (CharArray.undef_full out_avx2_pre batch_pre )
.

Definition equivalent_s8_partial_solve_wit_1 := equivalent_s8_partial_solve_wit_1_pure -> equivalent_s8_partial_solve_wit_1_aux.

Definition equivalent_s8_partial_solve_wit_2_pure := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (0 < batch_pre)) (PreH2 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_avx2_pre <> 0)) (PreH6 : (params_pre <> 0)) (PreH7 : ((-128) <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= 127)) ,
  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (CharArray.undef_full out_avx2_pre batch_pre )
|--
  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_avx2_pre <> 0) ” 
  &&  “ ((-128) <= lo) ” 
  &&  “ (lo <= 127) ” 
  &&  “ ((-128) <= hi) ” 
  &&  “ (hi <= 127) ”
.

Definition equivalent_s8_partial_solve_wit_2_aux := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (0 < batch_pre)) (PreH2 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_avx2_pre <> 0)) (PreH6 : (params_pre <> 0)) (PreH7 : ((-128) <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= 127)) ,
  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
  **  (CharArray.undef_full out_avx2_pre batch_pre )
|--
  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_avx2_pre <> 0) ” 
  &&  “ ((-128) <= lo) ” 
  &&  “ (lo <= 127) ” 
  &&  “ ((-128) <= hi) ” 
  &&  “ (hi <= 127) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_avx2_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ ((-128) <= lo) ” 
  &&  “ (lo <= hi) ” 
  &&  “ (hi <= 127) ”
  &&  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.undef_full out_avx2_pre batch_pre )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
  **  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
.

Definition equivalent_s8_partial_solve_wit_2 := equivalent_s8_partial_solve_wit_2_pure -> equivalent_s8_partial_solve_wit_2_aux.

Definition equivalent_s8_partial_solve_wit_3_pure := 
(
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (0 <= batch_pre)) (PreH2 : (0 < batch_pre)) (PreH3 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (out_neon_pre <> 0)) (PreH6 : (out_avx2_pre <> 0)) (PreH7 : (params_pre <> 0)) (PreH8 : ((-128) <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= 127)) ,
  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.full out_avx2_pre batch_pre (b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
  **  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ ((Zlength ((b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ” 
  &&  “ ((Zlength ((a_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ”
) \/
(
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (hi >= INT_MIN)) (PreH6 : (lo >= INT_MIN)) (PreH7 : (0 <= (batch_pre + 15 ))) (PreH8 : (0 <= batch_pre)) (PreH9 : (0 < batch_pre)) (PreH10 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH11 : (input_pre <> 0)) (PreH12 : (out_neon_pre <> 0)) (PreH13 : (out_avx2_pre <> 0)) (PreH14 : (params_pre <> 0)) (PreH15 : ((-128) <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 127)) ,
  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.full out_avx2_pre batch_pre (b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
  **  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((Zlength ((a_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ” 
  &&  “ ((Zlength ((b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ”
).

Definition equivalent_s8_partial_solve_wit_3_pure_split_goal_1 := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (hi >= INT_MIN)) (PreH6 : (lo >= INT_MIN)) (PreH7 : (0 <= (batch_pre + 15 ))) (PreH8 : (0 <= batch_pre)) (PreH9 : (0 < batch_pre)) (PreH10 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH11 : (input_pre <> 0)) (PreH12 : (out_neon_pre <> 0)) (PreH13 : (out_avx2_pre <> 0)) (PreH14 : (params_pre <> 0)) (PreH15 : ((-128) <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 127)) ,
  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.full out_avx2_pre batch_pre (b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
  **  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((Zlength ((a_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ”
.

Definition equivalent_s8_partial_solve_wit_3_pure_split_goal_2 := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (hi >= INT_MIN)) (PreH6 : (lo >= INT_MIN)) (PreH7 : (0 <= (batch_pre + 15 ))) (PreH8 : (0 <= batch_pre)) (PreH9 : (0 < batch_pre)) (PreH10 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH11 : (input_pre <> 0)) (PreH12 : (out_neon_pre <> 0)) (PreH13 : (out_avx2_pre <> 0)) (PreH14 : (params_pre <> 0)) (PreH15 : ((-128) <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 127)) ,
  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.full out_avx2_pre batch_pre (b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
  **  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((Zlength ((b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ”
.

Definition equivalent_s8_partial_solve_wit_3_aux := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (0 <= batch_pre)) (PreH2 : (0 < batch_pre)) (PreH3 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (out_neon_pre <> 0)) (PreH6 : (out_avx2_pre <> 0)) (PreH7 : (params_pre <> 0)) (PreH8 : ((-128) <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= 127)) ,
  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  (CharArray.full out_avx2_pre batch_pre (b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
  **  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
|--
  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ ((Zlength ((b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ” 
  &&  “ ((Zlength ((a_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ” 
  &&  “ (0 <= (batch_pre + 15 )) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_avx2_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ ((-128) <= lo) ” 
  &&  “ (lo <= hi) ” 
  &&  “ (hi <= 127) ”
  &&  (CharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  (CharArray.full out_avx2_pre batch_pre (b8s_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  (CharArray.full input_pre (batch_pre + 15 ) L )
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min")) # Int  |-> lo)
  **  ((&((params_pre)  # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max")) # Int  |-> hi)
.

Definition equivalent_s8_partial_solve_wit_3 := equivalent_s8_partial_solve_wit_3_pure -> equivalent_s8_partial_solve_wit_3_aux.

Module Type VC_Correct.

Include bytes_s8_Strategy_Correct.

Axiom proof_of_compare_outputs_s8_safety_wit_1 : compare_outputs_s8_safety_wit_1.
Axiom proof_of_compare_outputs_s8_safety_wit_2 : compare_outputs_s8_safety_wit_2.
Axiom proof_of_compare_outputs_s8_safety_wit_3 : compare_outputs_s8_safety_wit_3.
Axiom proof_of_compare_outputs_s8_safety_wit_4 : compare_outputs_s8_safety_wit_4.
Axiom proof_of_compare_outputs_s8_entail_wit_1 : compare_outputs_s8_entail_wit_1.
Axiom proof_of_compare_outputs_s8_entail_wit_2 : compare_outputs_s8_entail_wit_2.
Axiom proof_of_compare_outputs_s8_return_wit_1 : compare_outputs_s8_return_wit_1.
Axiom proof_of_compare_outputs_s8_return_wit_2 : compare_outputs_s8_return_wit_2.
Axiom proof_of_compare_outputs_s8_partial_solve_wit_1 : compare_outputs_s8_partial_solve_wit_1.
Axiom proof_of_compare_outputs_s8_partial_solve_wit_2 : compare_outputs_s8_partial_solve_wit_2.
Axiom proof_of_cex_s8_return_wit_1 : cex_s8_return_wit_1.
Axiom proof_of_cex_s8_partial_solve_wit_1_pure : cex_s8_partial_solve_wit_1_pure.
Axiom proof_of_cex_s8_partial_solve_wit_1 : cex_s8_partial_solve_wit_1.
Axiom proof_of_cex_s8_partial_solve_wit_2_pure : cex_s8_partial_solve_wit_2_pure.
Axiom proof_of_cex_s8_partial_solve_wit_2 : cex_s8_partial_solve_wit_2.
Axiom proof_of_cex_s8_partial_solve_wit_3_pure : cex_s8_partial_solve_wit_3_pure.
Axiom proof_of_cex_s8_partial_solve_wit_3 : cex_s8_partial_solve_wit_3.
Axiom proof_of_equivalent_s8_return_wit_1 : equivalent_s8_return_wit_1.
Axiom proof_of_equivalent_s8_partial_solve_wit_1_pure : equivalent_s8_partial_solve_wit_1_pure.
Axiom proof_of_equivalent_s8_partial_solve_wit_1 : equivalent_s8_partial_solve_wit_1.
Axiom proof_of_equivalent_s8_partial_solve_wit_2_pure : equivalent_s8_partial_solve_wit_2_pure.
Axiom proof_of_equivalent_s8_partial_solve_wit_2 : equivalent_s8_partial_solve_wit_2.
Axiom proof_of_equivalent_s8_partial_solve_wit_3_pure : equivalent_s8_partial_solve_wit_3_pure.
Axiom proof_of_equivalent_s8_partial_solve_wit_3 : equivalent_s8_partial_solve_wit_3.

End VC_Correct.
