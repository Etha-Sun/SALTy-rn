From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Model Require Import MemoryModel.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Lemma qs8_character_multiple : forall n,n mod sizeof(CHAR)=0.
Proof. intro. rewrite sizeof_char. apply Z.mod_1_r. Qed.
Lemma qs8_input_windows : forall MM pa pb n,
 qs8_rd_inputs MM pa pb n <-> rd_window MM pa(n+7)/\rd_window MM pb(n+7).
Proof. reflexivity. Qed.
Print Assumptions qs8_character_multiple.
Print Assumptions qs8_input_windows.
