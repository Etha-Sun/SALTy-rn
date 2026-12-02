Require Import C03Msg35Support.GroupTail.
From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Lemma group_weight_bounds : forall n c emax k e q,
 0<c<=n ->0<=emax ->0<k ->0<=e<emax ->0<=q<k ->
 0<=(n-c)÷8*(emax*k+1)+1+e*k+q <(n+7)÷8*(emax*k+1).
Proof.
 intros n c emax k e q HC HE HK HEB HQ.
 pose proof(group_segment_bounds n c (emax*k) (1+e*k+q) HC ltac:(nia) ltac:(nia));lia.
Qed.
