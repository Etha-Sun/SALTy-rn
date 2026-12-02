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
Require Import VektoRvv.RvvModel.
Require Import NeonLib.NeonLib.
Require Import C03Gemm.OutputState.
Require Import NeonLib.NeonLib.
Require Import FloatIndirect.InputMapping C03Gemm.RowsHeap IgemmCursor.
Require Import C03Gemm.KernelSpec C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress IgemmModel.
Require Import RvvVector RvvOriginalVector IgemmConditions.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.

(*----- Function merge_scope_probe -----*)

Definition merge_scope_probe_safety_wit_1 := 
forall (P: Z) (N: Z) (MergeV: Z) (i: Z) (PreH1 : (0 < i)) (PreH2 : (0 <= i)) (PreH3 : (i <= N)) (PreH4 : (MergeV = (N - i ))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "p" ) )) # Ptr  |-> P)
  **  ((P) # Int  |-> MergeV)
|--
  “ ((MergeV + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (MergeV + 1 )) ”
.

Definition merge_scope_probe_safety_wit_2 := 
forall (P: Z) (N: Z) (MergeV: Z) (i: Z) (PreH1 : (0 < i)) (PreH2 : (0 <= i)) (PreH3 : (i <= N)) (PreH4 : (MergeV = (N - i ))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "p" ) )) # Ptr  |-> P)
  **  ((P) # Int  |-> MergeV)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_scope_probe_safety_wit_3 := 
forall (P: Z) (N: Z) (MergeV: Z) (i: Z) (PreH1 : (0 < i)) (PreH2 : (0 <= i)) (PreH3 : (i <= N)) (PreH4 : (MergeV = (N - i ))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "p" ) )) # Ptr  |-> P)
  **  ((P) # Int  |-> (MergeV + 1 ))
|--
  “ ((i - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition merge_scope_probe_safety_wit_4 := 
forall (P: Z) (N: Z) (MergeV: Z) (i: Z) (PreH1 : (0 < i)) (PreH2 : (0 <= i)) (PreH3 : (i <= N)) (PreH4 : (MergeV = (N - i ))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "p" ) )) # Ptr  |-> P)
  **  ((P) # Int  |-> (MergeV + 1 ))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_scope_probe_safety_wit_5 := 
forall (P: Z) (N: Z) (MergeV: Z) (i: Z) (V: Z) (i_2: Z) (PreH1 : (0 <= i_2)) (PreH2 : (i_2 <= N)) (PreH3 : (V = (N - i_2 ))) (PreH4 : (0 < i)) (PreH5 : (0 <= i)) (PreH6 : (i <= N)) (PreH7 : (MergeV = (N - i ))) ,
  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "p" ) )) # Ptr  |-> P)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((P) # Int  |-> V)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition merge_scope_probe_entail_wit_1 := 
forall (p_pre: Z) (n_pre: Z) (P: Z) (N: Z) (PreH1 : (n_pre = N)) (PreH2 : (p_pre = P)) (PreH3 : (0 < N)) (PreH4 : (N <= 8)) (PreH5 : (0 < P)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((P) # Int  |-> 0)
|--
  EX (MergeV: Z) ,
  “ (0 < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= N) ” 
  &&  “ (MergeV = (N - n_pre )) ”
  &&  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "p" ) )) # Ptr  |-> P)
  **  ((P) # Int  |-> MergeV)
.

Definition merge_scope_probe_entail_wit_2 := 
(
forall (P: Z) (N: Z) (MergeV: Z) (i_2: Z) (V: Z) (i: Z) (PreH1 : (i <> 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= N)) (PreH4 : (V = (N - i ))) (PreH5 : (0 < i_2)) (PreH6 : (0 <= i_2)) (PreH7 : (i_2 <= N)) (PreH8 : (MergeV = (N - i_2 ))) ,
  ((P) # Int  |-> V)
|--
  “ (0 < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= N) ” 
  &&  “ (MergeV = (N - i )) ”
  &&  ((P) # Int  |-> MergeV)
) \/
(
forall (N: Z) (MergeV: Z) (i_2: Z) (V: Z) (i: Z) (PreH1 : (i <> 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= N)) (PreH4 : (V = (N - i ))) (PreH5 : (0 < i_2)) (PreH6 : (0 <= i_2)) (PreH7 : (i_2 <= N)) (PreH8 : (MergeV = (N - i_2 ))) ,
  TT && emp 
|--
  “ ((N - i_2 ) = (N - i )) ” 
  &&  “ ((N - i ) = (N - i_2 )) ”
  &&  emp
).

Definition merge_scope_probe_entail_wit_2_split_goal_1 := 
forall (N: Z) (MergeV: Z) (i_2: Z) (V: Z) (i: Z) (PreH1 : (i <> 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= N)) (PreH4 : (V = (N - i ))) (PreH5 : (0 < i_2)) (PreH6 : (0 <= i_2)) (PreH7 : (i_2 <= N)) (PreH8 : (MergeV = (N - i_2 ))) ,
  ((N - i_2 ) = (N - i ))
.

Definition merge_scope_probe_entail_wit_2_split_goal_2 := 
forall (N: Z) (MergeV: Z) (i_2: Z) (V: Z) (i: Z) (PreH1 : (i <> 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= N)) (PreH4 : (V = (N - i ))) (PreH5 : (0 < i_2)) (PreH6 : (0 <= i_2)) (PreH7 : (i_2 <= N)) (PreH8 : (MergeV = (N - i_2 ))) ,
  ((N - i ) = (N - i_2 ))
.

Definition merge_scope_probe_entail_wit_3 := 
forall (P: Z) (N: Z) (MergeV: Z) (i: Z) (PreH1 : (0 < i)) (PreH2 : (0 <= i)) (PreH3 : (i <= N)) (PreH4 : (MergeV = (N - i ))) ,
  ((P) # Int  |-> (MergeV + 1 ))
|--
  EX (V: Z) ,
  “ (0 <= (i - 1 )) ” 
  &&  “ ((i - 1 ) <= N) ” 
  &&  “ (V = (N - (i - 1 ) )) ” 
  &&  “ (0 < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= N) ” 
  &&  “ (MergeV = (N - i )) ”
  &&  ((P) # Int  |-> V)
.

Definition merge_scope_probe_return_wit_1 := 
forall (P: Z) (N: Z) (MergeV: Z) (i: Z) (V: Z) (i_2: Z) (PreH1 : (i_2 = 0)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= N)) (PreH4 : (V = (N - i_2 ))) (PreH5 : (0 < i)) (PreH6 : (0 <= i)) (PreH7 : (i <= N)) (PreH8 : (MergeV = (N - i ))) ,
  ((P) # Int  |-> V)
|--
  ((P) # Int  |-> N)
.

Module Type VC_Correct.

Include exact_array_Strategy_Correct.
Include neon_array_Strategy_Correct.

Axiom proof_of_merge_scope_probe_safety_wit_1 : merge_scope_probe_safety_wit_1.
Axiom proof_of_merge_scope_probe_safety_wit_2 : merge_scope_probe_safety_wit_2.
Axiom proof_of_merge_scope_probe_safety_wit_3 : merge_scope_probe_safety_wit_3.
Axiom proof_of_merge_scope_probe_safety_wit_4 : merge_scope_probe_safety_wit_4.
Axiom proof_of_merge_scope_probe_safety_wit_5 : merge_scope_probe_safety_wit_5.
Axiom proof_of_merge_scope_probe_entail_wit_1 : merge_scope_probe_entail_wit_1.
Axiom proof_of_merge_scope_probe_entail_wit_2 : merge_scope_probe_entail_wit_2.
Axiom proof_of_merge_scope_probe_entail_wit_3 : merge_scope_probe_entail_wit_3.
Axiom proof_of_merge_scope_probe_return_wit_1 : merge_scope_probe_return_wit_1.

End VC_Correct.
