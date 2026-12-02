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
forall (p_pre: Z) (n_pre: Z) (P: Z) (N: Z) (MergeV: Z) (MergeI: Z) (PreH1 : (0 < MergeI)) (PreH2 : (0 <= MergeI)) (PreH3 : (MergeI <= N)) (PreH4 : (MergeV = (N - MergeI ))) (PreH5 : (n_pre = N)) (PreH6 : (p_pre = P)) (PreH7 : (0 < N)) (PreH8 : (N <= 8)) (PreH9 : (0 < P)) ,
  ((( &( "i" ) )) # Int  |-> MergeI)
  **  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "p" ) )) # Ptr  |-> P)
  **  ((P) # Int  |-> MergeV)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_scope_probe_safety_wit_2 := 
forall (p_pre: Z) (n_pre: Z) (P: Z) (N: Z) (MergeV: Z) (MergeI: Z) (PreH1 : (0 < MergeI)) (PreH2 : (0 <= MergeI)) (PreH3 : (MergeI <= N)) (PreH4 : (MergeV = (N - MergeI ))) (PreH5 : (n_pre = N)) (PreH6 : (p_pre = P)) (PreH7 : (0 < N)) (PreH8 : (N <= 8)) (PreH9 : (0 < P)) ,
  ((( &( "i" ) )) # Int  |-> MergeI)
  **  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "p" ) )) # Ptr  |-> P)
  **  ((P) # Int  |-> MergeV)
|--
  “ ((MergeV + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (MergeV + 1 )) ”
.

Definition merge_scope_probe_safety_wit_3 := 
forall (p_pre: Z) (n_pre: Z) (P: Z) (N: Z) (MergeV: Z) (MergeI: Z) (PreH1 : (0 < MergeI)) (PreH2 : (0 <= MergeI)) (PreH3 : (MergeI <= N)) (PreH4 : (MergeV = (N - MergeI ))) (PreH5 : (n_pre = N)) (PreH6 : (p_pre = P)) (PreH7 : (0 < N)) (PreH8 : (N <= 8)) (PreH9 : (0 < P)) ,
  ((( &( "i" ) )) # Int  |-> MergeI)
  **  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "p" ) )) # Ptr  |-> P)
  **  ((P) # Int  |-> MergeV)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_scope_probe_safety_wit_4 := 
forall (p_pre: Z) (n_pre: Z) (P: Z) (N: Z) (MergeV: Z) (MergeI: Z) (PreH1 : (0 < MergeI)) (PreH2 : (0 <= MergeI)) (PreH3 : (MergeI <= N)) (PreH4 : (MergeV = (N - MergeI ))) (PreH5 : (n_pre = N)) (PreH6 : (p_pre = P)) (PreH7 : (0 < N)) (PreH8 : (N <= 8)) (PreH9 : (0 < P)) ,
  ((( &( "i" ) )) # Int  |-> MergeI)
  **  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "p" ) )) # Ptr  |-> P)
  **  ((P) # Int  |-> (MergeV + 1 ))
|--
  “ ((MergeI - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (MergeI - 1 )) ”
.

Definition merge_scope_probe_safety_wit_5 := 
forall (p_pre: Z) (n_pre: Z) (P: Z) (N: Z) (MergeV: Z) (MergeI: Z) (PreH1 : (0 < MergeI)) (PreH2 : (0 <= MergeI)) (PreH3 : (MergeI <= N)) (PreH4 : (MergeV = (N - MergeI ))) (PreH5 : (n_pre = N)) (PreH6 : (p_pre = P)) (PreH7 : (0 < N)) (PreH8 : (N <= 8)) (PreH9 : (0 < P)) ,
  ((( &( "i" ) )) # Int  |-> MergeI)
  **  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "p" ) )) # Ptr  |-> P)
  **  ((P) # Int  |-> (MergeV + 1 ))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_scope_probe_safety_wit_6 := 
forall (p_pre: Z) (n_pre: Z) (P: Z) (N: Z) (MergeV: Z) (MergeI: Z) (PreH1 : (0 < MergeI)) (PreH2 : (0 <= MergeI)) (PreH3 : (MergeI <= N)) (PreH4 : (MergeV = (N - MergeI ))) (PreH5 : (n_pre = N)) (PreH6 : (p_pre = P)) (PreH7 : (0 < N)) (PreH8 : (N <= 8)) (PreH9 : (0 < P)) ,
  ((( &( "i" ) )) # Int  |-> (MergeI - 1 ))
  **  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "p" ) )) # Ptr  |-> P)
  **  ((P) # Int  |-> (MergeV + 1 ))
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
  &&  “ (n_pre = N) ” 
  &&  “ (p_pre = P) ” 
  &&  “ (0 < N) ” 
  &&  “ (N <= 8) ” 
  &&  “ (0 < P) ”
  &&  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "p" ) )) # Ptr  |-> P)
  **  ((P) # Int  |-> MergeV)
.

Definition merge_scope_probe_entail_wit_2 := 
forall (p_pre: Z) (n_pre: Z) (P: Z) (N: Z) (MergeV_2: Z) (MergeI: Z) (PreH1 : ((MergeI - 1 ) <> 0)) (PreH2 : (0 < MergeI)) (PreH3 : (0 <= MergeI)) (PreH4 : (MergeI <= N)) (PreH5 : (MergeV_2 = (N - MergeI ))) (PreH6 : (n_pre = N)) (PreH7 : (p_pre = P)) (PreH8 : (0 < N)) (PreH9 : (N <= 8)) (PreH10 : (0 < P)) ,
  ((P) # Int  |-> (MergeV_2 + 1 ))
|--
  EX (MergeV: Z) ,
  “ (0 < (MergeI - 1 )) ” 
  &&  “ (0 <= (MergeI - 1 )) ” 
  &&  “ ((MergeI - 1 ) <= N) ” 
  &&  “ (MergeV = (N - (MergeI - 1 ) )) ” 
  &&  “ (n_pre = N) ” 
  &&  “ (p_pre = P) ” 
  &&  “ (0 < N) ” 
  &&  “ (N <= 8) ” 
  &&  “ (0 < P) ”
  &&  ((P) # Int  |-> MergeV)
.

Definition merge_scope_probe_return_wit_1 := 
forall (p_pre: Z) (n_pre: Z) (P: Z) (N: Z) (MergeV: Z) (MergeI: Z) (PreH1 : ((MergeI - 1 ) = 0)) (PreH2 : (0 < MergeI)) (PreH3 : (0 <= MergeI)) (PreH4 : (MergeI <= N)) (PreH5 : (MergeV = (N - MergeI ))) (PreH6 : (n_pre = N)) (PreH7 : (p_pre = P)) (PreH8 : (0 < N)) (PreH9 : (N <= 8)) (PreH10 : (0 < P)) ,
  ((P) # Int  |-> (MergeV + 1 ))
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
Axiom proof_of_merge_scope_probe_safety_wit_6 : merge_scope_probe_safety_wit_6.
Axiom proof_of_merge_scope_probe_entail_wit_1 : merge_scope_probe_entail_wit_1.
Axiom proof_of_merge_scope_probe_entail_wit_2 : merge_scope_probe_entail_wit_2.
Axiom proof_of_merge_scope_probe_return_wit_1 : merge_scope_probe_return_wit_1.

End VC_Correct.
