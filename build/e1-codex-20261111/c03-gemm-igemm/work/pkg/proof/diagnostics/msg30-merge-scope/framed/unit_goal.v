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
forall (P: Z) (N: Z) (I: Z) (V: Z) (PreH1 : (0 < I)) (PreH2 : (0 <= I)) (PreH3 : (I <= N)) (PreH4 : (V = (N - I ))) ,
  ((( &( "i" ) )) # Int  |-> I)
  **  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "p" ) )) # Ptr  |-> P)
  **  ((P) # Int  |-> V)
|--
  “ ((V + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (V + 1 )) ”
.

Definition merge_scope_probe_safety_wit_2 := 
forall (P: Z) (N: Z) (I: Z) (V: Z) (PreH1 : (0 < I)) (PreH2 : (0 <= I)) (PreH3 : (I <= N)) (PreH4 : (V = (N - I ))) ,
  ((( &( "i" ) )) # Int  |-> I)
  **  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "p" ) )) # Ptr  |-> P)
  **  ((P) # Int  |-> V)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_scope_probe_safety_wit_3 := 
forall (P: Z) (N: Z) (I: Z) (V: Z) (PreH1 : (0 < I)) (PreH2 : (0 <= I)) (PreH3 : (I <= N)) (PreH4 : (V = (N - I ))) ,
  ((( &( "i" ) )) # Int  |-> I)
  **  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "p" ) )) # Ptr  |-> P)
  **  ((P) # Int  |-> (V + 1 ))
|--
  “ ((I - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (I - 1 )) ”
.

Definition merge_scope_probe_safety_wit_4 := 
forall (P: Z) (N: Z) (I: Z) (V: Z) (PreH1 : (0 < I)) (PreH2 : (0 <= I)) (PreH3 : (I <= N)) (PreH4 : (V = (N - I ))) ,
  ((( &( "i" ) )) # Int  |-> I)
  **  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "p" ) )) # Ptr  |-> P)
  **  ((P) # Int  |-> (V + 1 ))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_scope_probe_safety_wit_5 := 
forall (P: Z) (N: Z) (I: Z) (V: Z) (V_2: Z) (I_2: Z) (PreH1 : (0 <= I_2)) (PreH2 : (I_2 <= N)) (PreH3 : (V_2 = (N - I_2 ))) (PreH4 : (0 < I)) (PreH5 : (0 <= I)) (PreH6 : (I <= N)) (PreH7 : (V = (N - I ))) ,
  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "p" ) )) # Ptr  |-> P)
  **  ((( &( "i" ) )) # Int  |-> I_2)
  **  ((P) # Int  |-> V_2)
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
  EX (V: Z) ,
  “ (0 < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= N) ” 
  &&  “ (V = (N - n_pre )) ”
  &&  ((( &( "n" ) )) # Int  |-> N)
  **  ((( &( "p" ) )) # Ptr  |-> P)
  **  ((P) # Int  |-> V)
.

Definition merge_scope_probe_entail_wit_2 := 
(
forall (P: Z) (N: Z) (I_2: Z) (V: Z) (V_2: Z) (I: Z) (PreH1 : (I <> 0)) (PreH2 : (0 <= I)) (PreH3 : (I <= N)) (PreH4 : (V_2 = (N - I ))) (PreH5 : (0 < I_2)) (PreH6 : (0 <= I_2)) (PreH7 : (I_2 <= N)) (PreH8 : (V = (N - I_2 ))) ,
  ((P) # Int  |-> V_2)
|--
  “ (0 < I) ” 
  &&  “ (0 <= I) ” 
  &&  “ (I <= N) ” 
  &&  “ (V = (N - I )) ”
  &&  ((P) # Int  |-> V)
) \/
(
forall (N: Z) (I_2: Z) (V: Z) (V_2: Z) (I: Z) (PreH1 : (I <> 0)) (PreH2 : (0 <= I)) (PreH3 : (I <= N)) (PreH4 : (V_2 = (N - I ))) (PreH5 : (0 < I_2)) (PreH6 : (0 <= I_2)) (PreH7 : (I_2 <= N)) (PreH8 : (V = (N - I_2 ))) ,
  TT && emp 
|--
  “ ((N - I_2 ) = (N - I )) ” 
  &&  “ ((N - I ) = (N - I_2 )) ”
  &&  emp
).

Definition merge_scope_probe_entail_wit_2_split_goal_1 := 
forall (N: Z) (I_2: Z) (V: Z) (V_2: Z) (I: Z) (PreH1 : (I <> 0)) (PreH2 : (0 <= I)) (PreH3 : (I <= N)) (PreH4 : (V_2 = (N - I ))) (PreH5 : (0 < I_2)) (PreH6 : (0 <= I_2)) (PreH7 : (I_2 <= N)) (PreH8 : (V = (N - I_2 ))) ,
  ((N - I_2 ) = (N - I ))
.

Definition merge_scope_probe_entail_wit_2_split_goal_2 := 
forall (N: Z) (I_2: Z) (V: Z) (V_2: Z) (I: Z) (PreH1 : (I <> 0)) (PreH2 : (0 <= I)) (PreH3 : (I <= N)) (PreH4 : (V_2 = (N - I ))) (PreH5 : (0 < I_2)) (PreH6 : (0 <= I_2)) (PreH7 : (I_2 <= N)) (PreH8 : (V = (N - I_2 ))) ,
  ((N - I ) = (N - I_2 ))
.

Definition merge_scope_probe_entail_wit_3 := 
forall (P: Z) (N: Z) (I: Z) (V: Z) (PreH1 : (0 < I)) (PreH2 : (0 <= I)) (PreH3 : (I <= N)) (PreH4 : (V = (N - I ))) ,
  ((P) # Int  |-> (V + 1 ))
|--
  EX (V_2: Z) ,
  “ (0 <= (I - 1 )) ” 
  &&  “ ((I - 1 ) <= N) ” 
  &&  “ (V_2 = (N - (I - 1 ) )) ” 
  &&  “ (0 < I) ” 
  &&  “ (0 <= I) ” 
  &&  “ (I <= N) ” 
  &&  “ (V = (N - I )) ”
  &&  ((P) # Int  |-> V_2)
.

Definition merge_scope_probe_return_wit_1 := 
forall (P: Z) (N: Z) (I: Z) (V: Z) (V_2: Z) (I_2: Z) (PreH1 : (I_2 = 0)) (PreH2 : (0 <= I_2)) (PreH3 : (I_2 <= N)) (PreH4 : (V_2 = (N - I_2 ))) (PreH5 : (0 < I)) (PreH6 : (0 <= I)) (PreH7 : (I <= N)) (PreH8 : (V = (N - I ))) ,
  ((P) # Int  |-> V_2)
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
