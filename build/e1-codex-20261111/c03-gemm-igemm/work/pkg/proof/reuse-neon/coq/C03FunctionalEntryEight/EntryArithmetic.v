From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import IntLib Mem SeparationLogic.
Import Snaive_C_Rules64.
From C03DetArith Require Import CArithmetic.
Local Open Scope Z_scope.
Lemma entry_offset_bound : forall base stride rows tail i,
 0<base ->0<=stride ->0<=tail ->0<=i<rows ->
 base+(rows-1)*stride+tail<=18446744073709551615 ->
 0<=base+i*stride<=18446744073709551615.
Proof. intros. nia. Qed.
Lemma entry_unwrap : forall base stride rows tail i,
 0<base ->0<=stride ->0<=tail ->0<=i<rows ->
 base+(rows-1)*stride+tail<=18446744073709551615 ->
 unsigned_last_nbits (base+i*stride) 64=base+i*stride.
Proof. intros. apply u64_small. eapply entry_offset_bound;eassumption. Qed.
Set Printing All.
Print Assumptions entry_offset_bound.
Print Assumptions entry_unwrap.
