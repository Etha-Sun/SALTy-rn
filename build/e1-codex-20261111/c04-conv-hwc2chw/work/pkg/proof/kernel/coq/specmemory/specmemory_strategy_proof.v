From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From C04Spec Require Import Model.
From C04Rvv Require Import OutputRead.
From specmemory Require Import specmemory_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma lend_read_sound : specmemory_strategy1.
Proof.
 pre_process_default;change(@sizeof_front_end_type FET_float)with 4 in *.
 assert(HM:NoDup W /\ In(base+4*i)W /\ O(base+4*i)=Some a)by(unfold output_readable in *;assumption).
 destruct HM as[Hnd[HP HE]].
 replace(base+4*i)with(base+i*4)in HP,HE by ring.
 sep_apply(lend_output_read W O(base+i*4)a Hnd HP HE).
 split_pure_spatial.
 - cancel;Intros_r v;apply_sepcon_adjoint;entailer!;subst v;cancel.
 - entailer!.
Qed.
Lemma return_read_sound : specmemory_strategy2.
Proof. pre_process_default;apply return_output_read. Qed.
Module Checked : specmemory_Strategy_Correct.
 Definition specmemory_strategy1_correctness := lend_read_sound.
 Definition specmemory_strategy2_correctness := return_read_sound.
End Checked.
Print Assumptions Checked.specmemory_strategy1_correctness.
Print Assumptions Checked.specmemory_strategy2_correctness.
