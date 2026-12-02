From Coq Require Export ZArith Lia List String.
From SimpleC.SL Require Export Mem SeparationLogic.
From MaxPool Require Export C031 RvvKernel KernelBorrow NeonInput MixedInput CountMemory CorrectionFacts PassFacts.
From NeonLib Require Export NeonLib.
From KernelNeon Require Export Types.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Ltac k_intro := lazymatch goal with |- _ |-- _=>idtac| |- forall _,_=>intro;k_intro end.
Ltac k_pure :=
 try change INT_MAX with(2147483647:Z) in *;
 try change INT_MIN with(-2147483648:Z) in *;
 unfold derivable1,andp,coq_prop;intros;repeat split;first[assumption|lia].
