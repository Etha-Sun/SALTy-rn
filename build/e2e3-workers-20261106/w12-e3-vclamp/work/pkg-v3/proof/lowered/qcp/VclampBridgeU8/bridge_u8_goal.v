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
From VclampBridgeU8 Require Import bytes_u8_strategy_goal.
From VclampBridgeU8 Require Import bytes_u8_strategy_proof.

(*----- Function compare_outputs_u8 -----*)

Definition compare_outputs_u8_safety_wit_1 := 
forall (n_pre: Z) (right_pre: Z) (left_pre: Z) (Y: (@list Z)) (X: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : ((Zlength (X)) = n_pre)) (PreH4 : ((Zlength (Y)) = n_pre)) ,
  ((( &( "i" ) )) # UInt64  |->_)
  **  ((( &( "left" ) )) # Ptr  |-> left_pre)
  **  ((( &( "right" ) )) # Ptr  |-> right_pre)
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  (UCharArray.full left_pre n_pre X )
  **  (UCharArray.full right_pre n_pre Y )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition compare_outputs_u8_safety_wit_2 := 
forall (n_pre: Z) (right_pre: Z) (left_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : ((Znth i X 0) <> (Znth i Y 0))) (PreH2 : (0 <= n_pre)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : ((Zlength (X)) = n_pre)) (PreH7 : ((Zlength (Y)) = n_pre)) (PreH8 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  (UCharArray.full right_pre n_pre Y )
  **  (UCharArray.full left_pre n_pre X )
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "left" ) )) # Ptr  |-> left_pre)
  **  ((( &( "right" ) )) # Ptr  |-> right_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition compare_outputs_u8_safety_wit_3 := 
forall (n_pre: Z) (right_pre: Z) (left_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : ((Znth i X 0) = (Znth i Y 0))) (PreH2 : (0 <= n_pre)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : ((Zlength (X)) = n_pre)) (PreH7 : ((Zlength (Y)) = n_pre)) (PreH8 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  (UCharArray.full right_pre n_pre Y )
  **  (UCharArray.full left_pre n_pre X )
  **  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "left" ) )) # Ptr  |-> left_pre)
  **  ((( &( "right" ) )) # Ptr  |-> right_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition compare_outputs_u8_safety_wit_4 := 
forall (n_pre: Z) (right_pre: Z) (left_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (X)) = n_pre)) (PreH5 : ((Zlength (Y)) = n_pre)) (PreH6 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "left" ) )) # Ptr  |-> left_pre)
  **  ((( &( "right" ) )) # Ptr  |-> right_pre)
  **  (UCharArray.full left_pre n_pre X )
  **  (UCharArray.full right_pre n_pre Y )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition compare_outputs_u8_entail_wit_1 := 
(
forall (n_pre: Z) (right_pre: Z) (left_pre: Z) (Y: (@list Z)) (X: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : ((Zlength (X)) = n_pre)) (PreH4 : ((Zlength (Y)) = n_pre)) ,
  (UCharArray.full left_pre n_pre X )
  **  (UCharArray.full right_pre n_pre Y )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ ((Zlength (X)) = n_pre) ” 
  &&  “ ((Zlength (Y)) = n_pre) ” 
  &&  “ ((sublist (0) (0) (X)) = (sublist (0) (0) (Y))) ”
  &&  (UCharArray.full left_pre n_pre X )
  **  (UCharArray.full right_pre n_pre Y )
) \/
(
forall (n_pre: Z) (Y: (@list Z)) (X: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : ((Zlength (X)) = n_pre)) (PreH4 : ((Zlength (Y)) = n_pre)) ,
  TT && emp 
|--
  “ ((sublist (0) (0) (X)) = (sublist (0) (0) (Y))) ”
  &&  emp
).

Definition compare_outputs_u8_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (Y: (@list Z)) (X: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT64_MAX)) (PreH3 : ((Zlength (X)) = n_pre)) (PreH4 : ((Zlength (Y)) = n_pre)) ,
  ((sublist (0) (0) (X)) = (sublist (0) (0) (Y)))
.

Definition compare_outputs_u8_entail_wit_2 := 
(
forall (n_pre: Z) (right_pre: Z) (left_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : ((Znth i X 0) = (Znth i Y 0))) (PreH2 : (0 <= n_pre)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : ((Zlength (X)) = n_pre)) (PreH7 : ((Zlength (Y)) = n_pre)) (PreH8 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  (UCharArray.full right_pre n_pre Y )
  **  (UCharArray.full left_pre n_pre X )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ ((Zlength (X)) = n_pre) ” 
  &&  “ ((Zlength (Y)) = n_pre) ” 
  &&  “ ((sublist (0) ((i + 1 )) (X)) = (sublist (0) ((i + 1 )) (Y))) ”
  &&  (UCharArray.full left_pre n_pre X )
  **  (UCharArray.full right_pre n_pre Y )
) \/
(
forall (n_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : ((Znth i X 0) = (Znth i Y 0))) (PreH2 : (0 <= n_pre)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : ((Zlength (X)) = n_pre)) (PreH7 : ((Zlength (Y)) = n_pre)) (PreH8 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  TT && emp 
|--
  “ ((sublist (0) ((i + 1 )) (X)) = (sublist (0) ((i + 1 )) (Y))) ”
  &&  emp
).

Definition compare_outputs_u8_entail_wit_2_split_goal_1 := 
forall (n_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : ((Znth i X 0) = (Znth i Y 0))) (PreH2 : (0 <= n_pre)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : ((Zlength (X)) = n_pre)) (PreH7 : ((Zlength (Y)) = n_pre)) (PreH8 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  ((sublist (0) ((i + 1 )) (X)) = (sublist (0) ((i + 1 )) (Y)))
.

Definition compare_outputs_u8_return_wit_1 := 
(
forall (n_pre: Z) (right_pre: Z) (left_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (X)) = n_pre)) (PreH5 : ((Zlength (Y)) = n_pre)) (PreH6 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  (UCharArray.full left_pre n_pre X )
  **  (UCharArray.full right_pre n_pre Y )
|--
  “ (1 = (cmp_ret (X) (Y))) ”
  &&  (UCharArray.full left_pre n_pre X )
  **  (UCharArray.full right_pre n_pre Y )
) \/
(
forall (n_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (X)) = n_pre)) (PreH5 : ((Zlength (Y)) = n_pre)) (PreH6 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  TT && emp 
|--
  “ (1 = (cmp_ret (X) (Y))) ”
  &&  emp
).

Definition compare_outputs_u8_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (X)) = n_pre)) (PreH5 : ((Zlength (Y)) = n_pre)) (PreH6 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  (1 = (cmp_ret (X) (Y)))
.

Definition compare_outputs_u8_return_wit_2 := 
(
forall (n_pre: Z) (right_pre: Z) (left_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : ((Znth i X 0) <> (Znth i Y 0))) (PreH2 : (0 <= n_pre)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : ((Zlength (X)) = n_pre)) (PreH7 : ((Zlength (Y)) = n_pre)) (PreH8 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  (UCharArray.full right_pre n_pre Y )
  **  (UCharArray.full left_pre n_pre X )
|--
  “ (0 = (cmp_ret (X) (Y))) ”
  &&  (UCharArray.full left_pre n_pre X )
  **  (UCharArray.full right_pre n_pre Y )
) \/
(
forall (n_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : ((Znth i X 0) <> (Znth i Y 0))) (PreH2 : (0 <= n_pre)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : ((Zlength (X)) = n_pre)) (PreH7 : ((Zlength (Y)) = n_pre)) (PreH8 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  TT && emp 
|--
  “ (0 = (cmp_ret (X) (Y))) ”
  &&  emp
).

Definition compare_outputs_u8_return_wit_2_split_goal_1 := 
forall (n_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : ((Znth i X 0) <> (Znth i Y 0))) (PreH2 : (0 <= n_pre)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : ((Zlength (X)) = n_pre)) (PreH7 : ((Zlength (Y)) = n_pre)) (PreH8 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  (0 = (cmp_ret (X) (Y)))
.

Definition compare_outputs_u8_partial_solve_wit_1 := 
forall (n_pre: Z) (right_pre: Z) (left_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (X)) = n_pre)) (PreH5 : ((Zlength (Y)) = n_pre)) (PreH6 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  (UCharArray.full left_pre n_pre X )
  **  (UCharArray.full right_pre n_pre Y )
|--
  “ (0 <= n_pre) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ ((Zlength (X)) = n_pre) ” 
  &&  “ ((Zlength (Y)) = n_pre) ” 
  &&  “ ((sublist (0) (i) (X)) = (sublist (0) (i) (Y))) ”
  &&  (((left_pre + (i * sizeof(UCHAR)))) # UChar  |-> (Znth i X 0))
  **  (UCharArray.missing_i left_pre i 0 n_pre X )
  **  (UCharArray.full right_pre n_pre Y )
.

Definition compare_outputs_u8_partial_solve_wit_2 := 
forall (n_pre: Z) (right_pre: Z) (left_pre: Z) (Y: (@list Z)) (X: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((Zlength (X)) = n_pre)) (PreH6 : ((Zlength (Y)) = n_pre)) (PreH7 : ((sublist (0) (i) (X)) = (sublist (0) (i) (Y)))) ,
  (UCharArray.full left_pre n_pre X )
  **  (UCharArray.full right_pre n_pre Y )
|--
  “ (0 <= n_pre) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ ((Zlength (X)) = n_pre) ” 
  &&  “ ((Zlength (Y)) = n_pre) ” 
  &&  “ ((sublist (0) (i) (X)) = (sublist (0) (i) (Y))) ”
  &&  (((right_pre + (i * sizeof(UCHAR)))) # UChar  |-> (Znth i Y 0))
  **  (UCharArray.missing_i right_pre i 0 n_pre Y )
  **  (UCharArray.full left_pre n_pre X )
.

(*----- Function cex_u8 -----*)

Definition cex_u8_return_wit_1 := 
(
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (retval: Z) (PreH1 : (retval = (cmp_ret ((a_out (lo) (hi) (batch_pre) (L) (batch_pre))) ((b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)))))) (PreH2 : (0 <= (batch_pre + 15 ))) (PreH3 : (0 <= batch_pre)) (PreH4 : (batch_pre = 1)) (PreH5 : (input_pre <> 0)) (PreH6 : (out_neon_pre <> 0)) (PreH7 : (out_avx2_pre <> 0)) (PreH8 : (params_pre <> 0)) (PreH9 : (0 <= hi)) (PreH10 : (hi < lo)) (PreH11 : (lo <= 255)) ,
  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  (UCharArray.full out_avx2_pre batch_pre (b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
|--
  EX (X: (@list Z))  (Y: (@list Z)) ,
  “ (retval = 0) ” 
  &&  “ (outputs_differ X Y ) ”
  &&  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.full out_neon_pre batch_pre X )
  **  (UCharArray.full out_avx2_pre batch_pre Y )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
) \/
(
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (retval: Z) (PreH1 : (retval = (cmp_ret ((a_out (lo) (hi) (batch_pre) (L) (batch_pre))) ((b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)))))) (PreH2 : (0 <= (batch_pre + 15 ))) (PreH3 : (0 <= batch_pre)) (PreH4 : (batch_pre = 1)) (PreH5 : (input_pre <> 0)) (PreH6 : (out_neon_pre <> 0)) (PreH7 : (out_avx2_pre <> 0)) (PreH8 : (params_pre <> 0)) (PreH9 : (0 <= hi)) (PreH10 : (hi < lo)) (PreH11 : (lo <= 255)) ,
  TT && emp 
|--
  “ (outputs_differ (a_out (lo) (hi) (1) (L) (1)) (b8u_out (lo) (hi) (1) (L) (1)) ) ” 
  &&  “ (retval = 0) ”
  &&  emp
).

Definition cex_u8_return_wit_1_split_goal_1 := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (retval: Z) (PreH1 : (retval = (cmp_ret ((a_out (lo) (hi) (batch_pre) (L) (batch_pre))) ((b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)))))) (PreH2 : (0 <= (batch_pre + 15 ))) (PreH3 : (0 <= batch_pre)) (PreH4 : (batch_pre = 1)) (PreH5 : (input_pre <> 0)) (PreH6 : (out_neon_pre <> 0)) (PreH7 : (out_avx2_pre <> 0)) (PreH8 : (params_pre <> 0)) (PreH9 : (0 <= hi)) (PreH10 : (hi < lo)) (PreH11 : (lo <= 255)) ,
  (outputs_differ (a_out (lo) (hi) (1) (L) (1)) (b8u_out (lo) (hi) (1) (L) (1)) )
.

Definition cex_u8_return_wit_1_split_goal_2 := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (retval: Z) (PreH1 : (retval = (cmp_ret ((a_out (lo) (hi) (batch_pre) (L) (batch_pre))) ((b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)))))) (PreH2 : (0 <= (batch_pre + 15 ))) (PreH3 : (0 <= batch_pre)) (PreH4 : (batch_pre = 1)) (PreH5 : (input_pre <> 0)) (PreH6 : (out_neon_pre <> 0)) (PreH7 : (out_avx2_pre <> 0)) (PreH8 : (params_pre <> 0)) (PreH9 : (0 <= hi)) (PreH10 : (hi < lo)) (PreH11 : (lo <= 255)) ,
  (retval = 0)
.

Definition cex_u8_partial_solve_wit_1_pure := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre = 1)) (PreH2 : (input_pre <> 0)) (PreH3 : (out_neon_pre <> 0)) (PreH4 : (out_avx2_pre <> 0)) (PreH5 : (params_pre <> 0)) (PreH6 : (0 <= hi)) (PreH7 : (hi < lo)) (PreH8 : (lo <= 255)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.undef_full out_neon_pre batch_pre )
  **  (UCharArray.undef_full out_avx2_pre batch_pre )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
|--
  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (0 <= lo) ” 
  &&  “ (lo <= 255) ” 
  &&  “ (0 <= hi) ” 
  &&  “ (hi <= 255) ”
.

Definition cex_u8_partial_solve_wit_1_aux := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre = 1)) (PreH2 : (input_pre <> 0)) (PreH3 : (out_neon_pre <> 0)) (PreH4 : (out_avx2_pre <> 0)) (PreH5 : (params_pre <> 0)) (PreH6 : (0 <= hi)) (PreH7 : (hi < lo)) (PreH8 : (lo <= 255)) ,
  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.undef_full out_neon_pre batch_pre )
  **  (UCharArray.undef_full out_avx2_pre batch_pre )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
|--
  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (0 <= lo) ” 
  &&  “ (lo <= 255) ” 
  &&  “ (0 <= hi) ” 
  &&  “ (hi <= 255) ” 
  &&  “ (batch_pre = 1) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_avx2_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (0 <= hi) ” 
  &&  “ (hi < lo) ” 
  &&  “ (lo <= 255) ”
  &&  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.undef_full out_neon_pre batch_pre )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.undef_full out_avx2_pre batch_pre )
.

Definition cex_u8_partial_solve_wit_1 := cex_u8_partial_solve_wit_1_pure -> cex_u8_partial_solve_wit_1_aux.

Definition cex_u8_partial_solve_wit_2_pure := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre = 1)) (PreH2 : (input_pre <> 0)) (PreH3 : (out_neon_pre <> 0)) (PreH4 : (out_avx2_pre <> 0)) (PreH5 : (params_pre <> 0)) (PreH6 : (0 <= hi)) (PreH7 : (hi < lo)) (PreH8 : (lo <= 255)) ,
  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (UCharArray.undef_full out_avx2_pre batch_pre )
|--
  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_avx2_pre <> 0) ” 
  &&  “ (0 <= lo) ” 
  &&  “ (lo <= 255) ” 
  &&  “ (0 <= hi) ” 
  &&  “ (hi <= 255) ”
.

Definition cex_u8_partial_solve_wit_2_aux := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre = 1)) (PreH2 : (input_pre <> 0)) (PreH3 : (out_neon_pre <> 0)) (PreH4 : (out_avx2_pre <> 0)) (PreH5 : (params_pre <> 0)) (PreH6 : (0 <= hi)) (PreH7 : (hi < lo)) (PreH8 : (lo <= 255)) ,
  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.undef_full out_avx2_pre batch_pre )
|--
  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_avx2_pre <> 0) ” 
  &&  “ (0 <= lo) ” 
  &&  “ (lo <= 255) ” 
  &&  “ (0 <= hi) ” 
  &&  “ (hi <= 255) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre = 1) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_avx2_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (0 <= hi) ” 
  &&  “ (hi < lo) ” 
  &&  “ (lo <= 255) ”
  &&  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.undef_full out_avx2_pre batch_pre )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
.

Definition cex_u8_partial_solve_wit_2 := cex_u8_partial_solve_wit_2_pure -> cex_u8_partial_solve_wit_2_aux.

Definition cex_u8_partial_solve_wit_3_pure := 
(
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (0 <= batch_pre)) (PreH2 : (batch_pre = 1)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_avx2_pre <> 0)) (PreH6 : (params_pre <> 0)) (PreH7 : (0 <= hi)) (PreH8 : (hi < lo)) (PreH9 : (lo <= 255)) ,
  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.full out_avx2_pre batch_pre (b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ ((Zlength ((a_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ” 
  &&  “ ((Zlength ((b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ” 
  &&  “ ((Zlength ((b8u_out (lo) (hi) (1) (L) (1)))) = 1) ” 
  &&  “ ((Zlength ((a_out (lo) (hi) (1) (L) (1)))) = 1) ”
) \/
(
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (hi <= UINT_MAX)) (PreH4 : (lo <= UINT_MAX)) (PreH5 : (hi >= 0)) (PreH6 : (lo >= 0)) (PreH7 : (0 <= (batch_pre + 15 ))) (PreH8 : (0 <= batch_pre)) (PreH9 : (batch_pre = 1)) (PreH10 : (input_pre <> 0)) (PreH11 : (out_neon_pre <> 0)) (PreH12 : (out_avx2_pre <> 0)) (PreH13 : (params_pre <> 0)) (PreH14 : (0 <= hi)) (PreH15 : (hi < lo)) (PreH16 : (lo <= 255)) ,
  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.full out_avx2_pre batch_pre (b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((Zlength ((a_out (lo) (hi) (1) (L) (1)))) = 1) ” 
  &&  “ ((Zlength ((b8u_out (lo) (hi) (1) (L) (1)))) = 1) ” 
  &&  “ ((Zlength ((b8u_out (lo) (hi) (1) (L) (1)))) = 1) ” 
  &&  “ ((Zlength ((a_out (lo) (hi) (1) (L) (1)))) = 1) ”
).

Definition cex_u8_partial_solve_wit_3_pure_split_goal_1 := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (hi <= UINT_MAX)) (PreH4 : (lo <= UINT_MAX)) (PreH5 : (hi >= 0)) (PreH6 : (lo >= 0)) (PreH7 : (0 <= (batch_pre + 15 ))) (PreH8 : (0 <= batch_pre)) (PreH9 : (batch_pre = 1)) (PreH10 : (input_pre <> 0)) (PreH11 : (out_neon_pre <> 0)) (PreH12 : (out_avx2_pre <> 0)) (PreH13 : (params_pre <> 0)) (PreH14 : (0 <= hi)) (PreH15 : (hi < lo)) (PreH16 : (lo <= 255)) ,
  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.full out_avx2_pre batch_pre (b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((Zlength ((a_out (lo) (hi) (1) (L) (1)))) = 1) ”
.

Definition cex_u8_partial_solve_wit_3_pure_split_goal_2 := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (hi <= UINT_MAX)) (PreH4 : (lo <= UINT_MAX)) (PreH5 : (hi >= 0)) (PreH6 : (lo >= 0)) (PreH7 : (0 <= (batch_pre + 15 ))) (PreH8 : (0 <= batch_pre)) (PreH9 : (batch_pre = 1)) (PreH10 : (input_pre <> 0)) (PreH11 : (out_neon_pre <> 0)) (PreH12 : (out_avx2_pre <> 0)) (PreH13 : (params_pre <> 0)) (PreH14 : (0 <= hi)) (PreH15 : (hi < lo)) (PreH16 : (lo <= 255)) ,
  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.full out_avx2_pre batch_pre (b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((Zlength ((b8u_out (lo) (hi) (1) (L) (1)))) = 1) ”
.

Definition cex_u8_partial_solve_wit_3_pure_split_goal_3 := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (hi <= UINT_MAX)) (PreH4 : (lo <= UINT_MAX)) (PreH5 : (hi >= 0)) (PreH6 : (lo >= 0)) (PreH7 : (0 <= (batch_pre + 15 ))) (PreH8 : (0 <= batch_pre)) (PreH9 : (batch_pre = 1)) (PreH10 : (input_pre <> 0)) (PreH11 : (out_neon_pre <> 0)) (PreH12 : (out_avx2_pre <> 0)) (PreH13 : (params_pre <> 0)) (PreH14 : (0 <= hi)) (PreH15 : (hi < lo)) (PreH16 : (lo <= 255)) ,
  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.full out_avx2_pre batch_pre (b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((Zlength ((b8u_out (lo) (hi) (1) (L) (1)))) = 1) ”
.

Definition cex_u8_partial_solve_wit_3_pure_split_goal_4 := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (hi <= UINT_MAX)) (PreH4 : (lo <= UINT_MAX)) (PreH5 : (hi >= 0)) (PreH6 : (lo >= 0)) (PreH7 : (0 <= (batch_pre + 15 ))) (PreH8 : (0 <= batch_pre)) (PreH9 : (batch_pre = 1)) (PreH10 : (input_pre <> 0)) (PreH11 : (out_neon_pre <> 0)) (PreH12 : (out_avx2_pre <> 0)) (PreH13 : (params_pre <> 0)) (PreH14 : (0 <= hi)) (PreH15 : (hi < lo)) (PreH16 : (lo <= 255)) ,
  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.full out_avx2_pre batch_pre (b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((Zlength ((a_out (lo) (hi) (1) (L) (1)))) = 1) ”
.

Definition cex_u8_partial_solve_wit_3_aux := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (0 <= batch_pre)) (PreH2 : (batch_pre = 1)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_avx2_pre <> 0)) (PreH6 : (params_pre <> 0)) (PreH7 : (0 <= hi)) (PreH8 : (hi < lo)) (PreH9 : (lo <= 255)) ,
  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.full out_avx2_pre batch_pre (b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
|--
  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ ((Zlength ((a_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ” 
  &&  “ ((Zlength ((b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ” 
  &&  “ ((Zlength ((b8u_out (lo) (hi) (1) (L) (1)))) = 1) ” 
  &&  “ ((Zlength ((a_out (lo) (hi) (1) (L) (1)))) = 1) ” 
  &&  “ (0 <= (batch_pre + 15 )) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre = 1) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_avx2_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (0 <= hi) ” 
  &&  “ (hi < lo) ” 
  &&  “ (lo <= 255) ”
  &&  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  (UCharArray.full out_avx2_pre batch_pre (b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
.

Definition cex_u8_partial_solve_wit_3 := cex_u8_partial_solve_wit_3_pure -> cex_u8_partial_solve_wit_3_aux.

(*----- Function equivalent_u8 -----*)

Definition equivalent_u8_return_wit_1 := 
(
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (retval: Z) (PreH1 : (retval = (cmp_ret ((a_out (lo) (hi) (batch_pre) (L) (batch_pre))) ((b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)))))) (PreH2 : (0 <= (batch_pre + 15 ))) (PreH3 : (0 <= batch_pre)) (PreH4 : (0 < batch_pre)) (PreH5 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH6 : (input_pre <> 0)) (PreH7 : (out_neon_pre <> 0)) (PreH8 : (out_avx2_pre <> 0)) (PreH9 : (params_pre <> 0)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 255)) ,
  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  (UCharArray.full out_avx2_pre batch_pre (b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
|--
  EX (X: (@list Z))  (Y: (@list Z)) ,
  “ (retval = 1) ” 
  &&  “ (outputs_related X Y ) ”
  &&  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.full out_neon_pre batch_pre X )
  **  (UCharArray.full out_avx2_pre batch_pre Y )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
) \/
(
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (retval: Z) (PreH1 : (retval = (cmp_ret ((a_out (lo) (hi) (batch_pre) (L) (batch_pre))) ((b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)))))) (PreH2 : (0 <= (batch_pre + 15 ))) (PreH3 : (0 <= batch_pre)) (PreH4 : (0 < batch_pre)) (PreH5 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH6 : (input_pre <> 0)) (PreH7 : (out_neon_pre <> 0)) (PreH8 : (out_avx2_pre <> 0)) (PreH9 : (params_pre <> 0)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 255)) ,
  TT && emp 
|--
  “ (outputs_related (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) (b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)) ) ” 
  &&  “ (retval = 1) ”
  &&  emp
).

Definition equivalent_u8_return_wit_1_split_goal_1 := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (retval: Z) (PreH1 : (retval = (cmp_ret ((a_out (lo) (hi) (batch_pre) (L) (batch_pre))) ((b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)))))) (PreH2 : (0 <= (batch_pre + 15 ))) (PreH3 : (0 <= batch_pre)) (PreH4 : (0 < batch_pre)) (PreH5 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH6 : (input_pre <> 0)) (PreH7 : (out_neon_pre <> 0)) (PreH8 : (out_avx2_pre <> 0)) (PreH9 : (params_pre <> 0)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 255)) ,
  (outputs_related (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) (b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
.

Definition equivalent_u8_return_wit_1_split_goal_2 := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (retval: Z) (PreH1 : (retval = (cmp_ret ((a_out (lo) (hi) (batch_pre) (L) (batch_pre))) ((b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)))))) (PreH2 : (0 <= (batch_pre + 15 ))) (PreH3 : (0 <= batch_pre)) (PreH4 : (0 < batch_pre)) (PreH5 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH6 : (input_pre <> 0)) (PreH7 : (out_neon_pre <> 0)) (PreH8 : (out_avx2_pre <> 0)) (PreH9 : (params_pre <> 0)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 255)) ,
  (retval = 1)
.

Definition equivalent_u8_partial_solve_wit_1_pure := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (0 < batch_pre)) (PreH2 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_avx2_pre <> 0)) (PreH6 : (params_pre <> 0)) (PreH7 : (0 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= 255)) ,
  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.undef_full out_neon_pre batch_pre )
  **  (UCharArray.undef_full out_avx2_pre batch_pre )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
|--
  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (0 <= lo) ” 
  &&  “ (lo <= 255) ” 
  &&  “ (0 <= hi) ” 
  &&  “ (hi <= 255) ”
.

Definition equivalent_u8_partial_solve_wit_1_aux := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (0 < batch_pre)) (PreH2 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_avx2_pre <> 0)) (PreH6 : (params_pre <> 0)) (PreH7 : (0 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= 255)) ,
  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.undef_full out_neon_pre batch_pre )
  **  (UCharArray.undef_full out_avx2_pre batch_pre )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
|--
  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (0 <= lo) ” 
  &&  “ (lo <= 255) ” 
  &&  “ (0 <= hi) ” 
  &&  “ (hi <= 255) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_avx2_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (0 <= lo) ” 
  &&  “ (lo <= hi) ” 
  &&  “ (hi <= 255) ”
  &&  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.undef_full out_neon_pre batch_pre )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.undef_full out_avx2_pre batch_pre )
.

Definition equivalent_u8_partial_solve_wit_1 := equivalent_u8_partial_solve_wit_1_pure -> equivalent_u8_partial_solve_wit_1_aux.

Definition equivalent_u8_partial_solve_wit_2_pure := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (0 < batch_pre)) (PreH2 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_avx2_pre <> 0)) (PreH6 : (params_pre <> 0)) (PreH7 : (0 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= 255)) ,
  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (UCharArray.undef_full out_avx2_pre batch_pre )
|--
  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_avx2_pre <> 0) ” 
  &&  “ (0 <= lo) ” 
  &&  “ (lo <= 255) ” 
  &&  “ (0 <= hi) ” 
  &&  “ (hi <= 255) ”
.

Definition equivalent_u8_partial_solve_wit_2_aux := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (0 < batch_pre)) (PreH2 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH3 : (input_pre <> 0)) (PreH4 : (out_neon_pre <> 0)) (PreH5 : (out_avx2_pre <> 0)) (PreH6 : (params_pre <> 0)) (PreH7 : (0 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= 255)) ,
  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.undef_full out_avx2_pre batch_pre )
|--
  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_avx2_pre <> 0) ” 
  &&  “ (0 <= lo) ” 
  &&  “ (lo <= 255) ” 
  &&  “ (0 <= hi) ” 
  &&  “ (hi <= 255) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_avx2_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (0 <= lo) ” 
  &&  “ (lo <= hi) ” 
  &&  “ (hi <= 255) ”
  &&  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.undef_full out_avx2_pre batch_pre )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
.

Definition equivalent_u8_partial_solve_wit_2 := equivalent_u8_partial_solve_wit_2_pure -> equivalent_u8_partial_solve_wit_2_aux.

Definition equivalent_u8_partial_solve_wit_3_pure := 
(
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (0 <= batch_pre)) (PreH2 : (0 < batch_pre)) (PreH3 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (out_neon_pre <> 0)) (PreH6 : (out_avx2_pre <> 0)) (PreH7 : (params_pre <> 0)) (PreH8 : (0 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= 255)) ,
  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.full out_avx2_pre batch_pre (b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ ((Zlength ((b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ” 
  &&  “ ((Zlength ((a_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ”
) \/
(
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (hi <= UINT_MAX)) (PreH4 : (lo <= UINT_MAX)) (PreH5 : (hi >= 0)) (PreH6 : (lo >= 0)) (PreH7 : (0 <= (batch_pre + 15 ))) (PreH8 : (0 <= batch_pre)) (PreH9 : (0 < batch_pre)) (PreH10 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH11 : (input_pre <> 0)) (PreH12 : (out_neon_pre <> 0)) (PreH13 : (out_avx2_pre <> 0)) (PreH14 : (params_pre <> 0)) (PreH15 : (0 <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 255)) ,
  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.full out_avx2_pre batch_pre (b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((Zlength ((a_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ” 
  &&  “ ((Zlength ((b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ”
).

Definition equivalent_u8_partial_solve_wit_3_pure_split_goal_1 := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (hi <= UINT_MAX)) (PreH4 : (lo <= UINT_MAX)) (PreH5 : (hi >= 0)) (PreH6 : (lo >= 0)) (PreH7 : (0 <= (batch_pre + 15 ))) (PreH8 : (0 <= batch_pre)) (PreH9 : (0 < batch_pre)) (PreH10 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH11 : (input_pre <> 0)) (PreH12 : (out_neon_pre <> 0)) (PreH13 : (out_avx2_pre <> 0)) (PreH14 : (params_pre <> 0)) (PreH15 : (0 <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 255)) ,
  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.full out_avx2_pre batch_pre (b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((Zlength ((a_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ”
.

Definition equivalent_u8_partial_solve_wit_3_pure_split_goal_2 := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (batch_pre <= UINT64_MAX)) (PreH2 : (batch_pre >= 0)) (PreH3 : (hi <= UINT_MAX)) (PreH4 : (lo <= UINT_MAX)) (PreH5 : (hi >= 0)) (PreH6 : (lo >= 0)) (PreH7 : (0 <= (batch_pre + 15 ))) (PreH8 : (0 <= batch_pre)) (PreH9 : (0 < batch_pre)) (PreH10 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH11 : (input_pre <> 0)) (PreH12 : (out_neon_pre <> 0)) (PreH13 : (out_avx2_pre <> 0)) (PreH14 : (params_pre <> 0)) (PreH15 : (0 <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 255)) ,
  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.full out_avx2_pre batch_pre (b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((( &( "batch" ) )) # UInt64  |-> batch_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "out_neon" ) )) # Ptr  |-> out_neon_pre)
  **  ((( &( "out_avx2" ) )) # Ptr  |-> out_avx2_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((Zlength ((b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ”
.

Definition equivalent_u8_partial_solve_wit_3_aux := 
forall (params_pre: Z) (out_avx2_pre: Z) (out_neon_pre: Z) (input_pre: Z) (batch_pre: Z) (hi: Z) (lo: Z) (L: (@list Z)) (PreH1 : (0 <= batch_pre)) (PreH2 : (0 < batch_pre)) (PreH3 : ((batch_pre + 15 ) <= INT64_MAX)) (PreH4 : (input_pre <> 0)) (PreH5 : (out_neon_pre <> 0)) (PreH6 : (out_avx2_pre <> 0)) (PreH7 : (params_pre <> 0)) (PreH8 : (0 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= 255)) ,
  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  (UCharArray.full out_avx2_pre batch_pre (b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
|--
  “ (0 <= batch_pre) ” 
  &&  “ (batch_pre <= INT64_MAX) ” 
  &&  “ ((Zlength ((b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ” 
  &&  “ ((Zlength ((a_out (lo) (hi) (batch_pre) (L) (batch_pre)))) = batch_pre) ” 
  &&  “ (0 <= (batch_pre + 15 )) ” 
  &&  “ (0 <= batch_pre) ” 
  &&  “ (0 < batch_pre) ” 
  &&  “ ((batch_pre + 15 ) <= INT64_MAX) ” 
  &&  “ (input_pre <> 0) ” 
  &&  “ (out_neon_pre <> 0) ” 
  &&  “ (out_avx2_pre <> 0) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (0 <= lo) ” 
  &&  “ (lo <= hi) ” 
  &&  “ (hi <= 255) ”
  &&  (UCharArray.full out_neon_pre batch_pre (a_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  (UCharArray.full out_avx2_pre batch_pre (b8u_out (lo) (hi) (batch_pre) (L) (batch_pre)) )
  **  (UCharArray.full input_pre (batch_pre + 15 ) L )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
.

Definition equivalent_u8_partial_solve_wit_3 := equivalent_u8_partial_solve_wit_3_pure -> equivalent_u8_partial_solve_wit_3_aux.

Module Type VC_Correct.

Include bytes_u8_Strategy_Correct.

Axiom proof_of_compare_outputs_u8_safety_wit_1 : compare_outputs_u8_safety_wit_1.
Axiom proof_of_compare_outputs_u8_safety_wit_2 : compare_outputs_u8_safety_wit_2.
Axiom proof_of_compare_outputs_u8_safety_wit_3 : compare_outputs_u8_safety_wit_3.
Axiom proof_of_compare_outputs_u8_safety_wit_4 : compare_outputs_u8_safety_wit_4.
Axiom proof_of_compare_outputs_u8_entail_wit_1 : compare_outputs_u8_entail_wit_1.
Axiom proof_of_compare_outputs_u8_entail_wit_2 : compare_outputs_u8_entail_wit_2.
Axiom proof_of_compare_outputs_u8_return_wit_1 : compare_outputs_u8_return_wit_1.
Axiom proof_of_compare_outputs_u8_return_wit_2 : compare_outputs_u8_return_wit_2.
Axiom proof_of_compare_outputs_u8_partial_solve_wit_1 : compare_outputs_u8_partial_solve_wit_1.
Axiom proof_of_compare_outputs_u8_partial_solve_wit_2 : compare_outputs_u8_partial_solve_wit_2.
Axiom proof_of_cex_u8_return_wit_1 : cex_u8_return_wit_1.
Axiom proof_of_cex_u8_partial_solve_wit_1_pure : cex_u8_partial_solve_wit_1_pure.
Axiom proof_of_cex_u8_partial_solve_wit_1 : cex_u8_partial_solve_wit_1.
Axiom proof_of_cex_u8_partial_solve_wit_2_pure : cex_u8_partial_solve_wit_2_pure.
Axiom proof_of_cex_u8_partial_solve_wit_2 : cex_u8_partial_solve_wit_2.
Axiom proof_of_cex_u8_partial_solve_wit_3_pure : cex_u8_partial_solve_wit_3_pure.
Axiom proof_of_cex_u8_partial_solve_wit_3 : cex_u8_partial_solve_wit_3.
Axiom proof_of_equivalent_u8_return_wit_1 : equivalent_u8_return_wit_1.
Axiom proof_of_equivalent_u8_partial_solve_wit_1_pure : equivalent_u8_partial_solve_wit_1_pure.
Axiom proof_of_equivalent_u8_partial_solve_wit_1 : equivalent_u8_partial_solve_wit_1.
Axiom proof_of_equivalent_u8_partial_solve_wit_2_pure : equivalent_u8_partial_solve_wit_2_pure.
Axiom proof_of_equivalent_u8_partial_solve_wit_2 : equivalent_u8_partial_solve_wit_2.
Axiom proof_of_equivalent_u8_partial_solve_wit_3_pure : equivalent_u8_partial_solve_wit_3_pure.
Axiom proof_of_equivalent_u8_partial_solve_wit_3 : equivalent_u8_partial_solve_wit_3.

End VC_Correct.
