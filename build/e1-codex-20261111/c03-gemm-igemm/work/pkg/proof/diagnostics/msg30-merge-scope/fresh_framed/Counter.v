From Coq Require Import ZArith Lia.
Require Import C03Msg30ScopeFresh_Framed.unit_goal.
Local Open Scope Z_scope.
Lemma counter_1 : ~ C03Msg30ScopeFresh_Framed.unit_goal.merge_scope_probe_entail_wit_2_split_goal_1.
Proof. unfold C03Msg30ScopeFresh_Framed.unit_goal.merge_scope_probe_entail_wit_2_split_goal_1. intro H.
pose proof(H 2 2 0 1 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))as HE;lia. Qed.
Lemma counter_2 : ~ C03Msg30ScopeFresh_Framed.unit_goal.merge_scope_probe_entail_wit_2_split_goal_2.
Proof. unfold C03Msg30ScopeFresh_Framed.unit_goal.merge_scope_probe_entail_wit_2_split_goal_2. intro H.
pose proof(H 2 2 0 1 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))as HE;lia. Qed.
