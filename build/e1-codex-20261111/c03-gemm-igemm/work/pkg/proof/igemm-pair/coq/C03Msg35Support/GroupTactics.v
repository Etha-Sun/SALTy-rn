Require Import C03Msg35Support.ExtraTactics C03Msg35Support.GroupTail.
From Coq Require Import ZArith Lia.
From C03Gemm Require Import PackedHeap.
Local Open Scope Z_scope.
Ltac quotient_nonnegative := repeat multimatch goal with
| |- context[?n ÷ ?d] => fresh_fact (0 <= n ÷ d) ltac:(apply Z.quot_pos;lia)
| H:context[?n ÷ ?d] |- _ => fresh_fact (0 <= n ÷ d) ltac:(apply Z.quot_pos;lia)
end.
Ltac derive_groups := quotient_nonnegative;
repeat multimatch goal with
 H:packed_wf ?n ?depth ?w ?m, HC:?c<= ?n |- _ =>
 fresh_fact (0 <= (n-c)÷8*(depth+1) /\ (n-c)÷8*(depth+1)<(n+7)÷8*(depth+1))
 ltac:(pose proof(group_segment_bounds n c depth 0 ltac:(lia) ltac:(nia) ltac:(nia));lia)
end;
repeat multimatch goal with
 H:packed_wf ?n ?depth ?w ?m, HC:?c<= ?n,
 HE:0<= ?e < ?total,
 HQ:0<= ?q /\ ?q+?width<= ?k /\ ?eq |- _ =>
 let t:=constr:(1+e*k+q)in
 fresh_fact (0 <= (n-c)÷8*(depth+1)+t /\ (n-c)÷8*(depth+1)+t<(n+7)÷8*(depth+1))
 ltac:(apply group_segment_bounds;[lia|nia|nia])
end.
