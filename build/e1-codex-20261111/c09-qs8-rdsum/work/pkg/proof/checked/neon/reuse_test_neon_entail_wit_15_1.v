From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib.
Require Import KernelMemoryFacts NeonControlFacts NeonPointerFacts NeonIterationFacts NeonKernelFacts NeonGroupFacts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix e1_inputs e1_zero UIntArray.full IntArray.full UShortArray.full UCharArray.full CharArray.full.
Require Import NeonInitFacts.
Lemma proof_of_test_neon_entail_wit_15_1 : test_neon_entail_wit_15_1.
Proof. unfold test_neon_entail_wit_15_1;left;intros.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;rewrite ?local_field_address.
assert(Rpos:0<r).
{ destruct(Z.eq_dec r 0)as[E|E];[match goal with H:num_batches=e1_ceil252 r |- _=>rewrite E,e1_ceil252_zero in H;lia end|lia]. }
assert(RV:0<retval<=252)by lia.
assert(Ret:retval=e1_min252 r).
{ unfold e1_min252;destruct(Z_le_gt_dec r 252);[rewrite Z.min_l by lia|rewrite Z.min_r by lia];lia. }
rewrite Ret in *.
rewrite e1_done_initial by lia;rewrite !neon_v16_zero.
repeat rewrite Z.sub_diag in *. repeat rewrite Z.add_0_r in *. repeat rewrite Z.add_0_l in *.
assert(Progress:Z.rem(rows_pre-r)252=0).
{ match goal with H:e1_progress rows_pre r |- _=>
 unfold e1_progress in H;destruct H as[E|E];[lia|];rewrite Z.rem_mod_nonneg by lia;exact E end. }
repeat match goal with H:e1_ptr_gate r ?p ?q |- _=>
 let E:=fresh in assert(E:p=q)by(unfold e1_ptr_gate in H;destruct H;lia);clear H end.
unfold e1_inner_gate.
andp_assoc_change. repeat(eapply coq_prop_andp_right;[|solve[intuition lia]]).
sepcon_assoc_change;cancel;entailer_with ltac:(intuition lia).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_15_1.
