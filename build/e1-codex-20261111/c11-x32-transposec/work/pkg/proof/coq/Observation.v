From Coq Require Import ZArith List Lia Bool.
From XtRvv Require Import NeonModel Memory RvvState.
From VektoRvv Require Import RvvModel.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.
Lemma result_length : forall I old w h si so,
 Zlength(xt_result I old w h si so)=Zlength old.
Proof. intros. unfold xt_result. apply xt_mpart_length. Qed.
Lemma result_idempotent : forall I old w h si so,
 xt_result I (xt_result I old w h si so) w h si so=xt_result I old w h si so.
Proof.
 intros. unfold xt_result,xt_mpart.
 rewrite xt_mgen_length by apply Zlength_nonneg.
 apply xt_opt_ext.
 - rewrite !xt_mgen_length by apply Zlength_nonneg. reflexivity.
 - intros k Hk. rewrite xt_mgen_length in Hk by apply Zlength_nonneg.
   rewrite !xt_mgen_nth by assumption.
   repeat match goal with |- context[if ?b then _ else _] => destruct b end;reflexivity.
Qed.
Lemma minimum_vl_valid : forall N,0<N -> vsl_ok N (fun a=>Z.min N a).
Proof.
 intros N HN a Ha. unfold vsetvl_rel.
 destruct(Z_le_gt_dec a N) as [E|E].
 - rewrite Z.min_r by lia. left;auto.
 - rewrite Z.min_l by lia. right. destruct(Z_lt_ge_dec a (2*N));[left|right];lia.
Qed.
Lemma concrete_call_witness : forall N,0<N ->
 xt_rdomain N 1 1 4 4 4096 8192 (fun a=>Z.min N a) [17;34] [None].
Proof.
 intros N HN. unfold xt_rdomain,xt_nin,xt_nout,xt_strideok.
 cbn. repeat split;try lia. apply minimum_vl_valid;assumption.
Qed.
Lemma concrete_observation : xt_result [17;34] [None] 1 1 4 4=[Some 17].
Proof. vm_compute. reflexivity. Qed.
Print Assumptions result_idempotent.
Print Assumptions concrete_call_witness.
