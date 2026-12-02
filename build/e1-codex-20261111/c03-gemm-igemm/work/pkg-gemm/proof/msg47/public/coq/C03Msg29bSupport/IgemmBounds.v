From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Lemma remaining_panel_group_bounds : forall n c j depth,
 0<=c<=n ->0<=j ->8*(j+1)<=c ->0<=depth ->
 0<=((n-c)÷8+j)*(depth+1)<((n+7)÷8)*(depth+1).
Proof.
 intros n c j depth HC HJ HW HD.
 rewrite (Z.quot_div_nonneg (n-c) 8) by lia.
 rewrite (Z.quot_div_nonneg (n+7) 8) by lia.
 pose proof(Z.div_pos(n-c)8 ltac:(lia)ltac:(lia))as HP.
 pose proof(Z.div_mod(n-c)8 ltac:(lia))as EP.
 pose proof(Z.div_mod(n+7)8 ltac:(lia))as EN.
 pose proof(Z.mod_pos_bound(n-c)8 ltac:(lia))as RP.
 pose proof(Z.mod_pos_bound(n+7)8 ltac:(lia))as RN.
 assert((n-c)/8+j<(n+7)/8)by nia. nia.
Qed.
Print Assumptions remaining_panel_group_bounds.
