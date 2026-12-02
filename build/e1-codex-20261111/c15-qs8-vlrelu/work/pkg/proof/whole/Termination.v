(* Control-flow progress; intrinsic/library calls are assumed to return. *)
From Coq Require Import ZArith Lia.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Theorem vsl_progress : forall N vf a,
 0<N -> vsl_ok N vf -> 0<a -> 1<=vf a<=a.
Proof.
 intros N vf a HN Hv Ha. specialize(Hv a Ha). unfold vsetvl_rel in Hv.
 destruct Hv as[[Hb ->]|[[Hlo[Hhi[Hhalf Hvl]]]|[Hb ->]]];lia.
Qed.
Theorem rvv_loop_measure : forall N vf a,
 0<N -> vsl_ok N vf -> 0<a ->
 (Z.to_nat(a-vf a)<Z.to_nat a)%nat /\ 0<=a-vf a.
Proof. intros. pose proof(vsl_progress N vf a H H0 H1). split;lia. Qed.
Theorem neon_loop_measure : forall a,8<=a ->
 (Z.to_nat(a-8)<Z.to_nat a)%nat /\ 0<=a-8.
Proof. intros;split;lia. Qed.
Print Assumptions rvv_loop_measure.
Print Assumptions neon_loop_measure.
