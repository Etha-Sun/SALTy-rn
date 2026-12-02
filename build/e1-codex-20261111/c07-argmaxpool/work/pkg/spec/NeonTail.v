From Coq Require Import ZArith List Lia.
From ArgmaxPool Require Export NeonPoolEnv.
Local Open Scope Z_scope.
Lemma a_tail2_bounds : forall c,0<c<4 ->0<=a_tail2 c<=c /\(Z.land c 2<>0->2<=c) /\(Z.land c 1<>0->a_tail2 c+1=c) /\(Z.land c 1=0->a_tail2 c=c).
Proof.
 intros c HC. assert(c=1\/c=2\/c=3)by lia.
 destruct H as [H1 | [H2 | H3]]; subst c;unfold a_tail2;cbn;intuition lia.
Qed.
