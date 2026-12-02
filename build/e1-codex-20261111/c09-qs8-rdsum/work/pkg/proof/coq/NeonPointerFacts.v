From Coq Require Import ZArith Lia.
From Qs8Rdsum Require Import NeonState.
Require Import NeonControlFacts.
Local Open Scope Z_scope.
Lemma neon_group_live_or_done : forall r cb,
 0<cb<=e1_min252 r -> (e1_min252 r-cb)mod 7=0 ->
 (r<=252 /\ cb-7<=0) \/ 7<=cb.
Proof.
 intros r cb HC HS;destruct(Z_le_gt_dec 7 cb);[right;lia|].
 left;split;[|lia].
 destruct(Z_le_gt_dec r 252);[lia|].
 unfold e1_min252 in *;rewrite Z.min_r in * by lia.
 pose proof(Z.div_mod(252-cb)7 ltac:(lia))as E;rewrite HS in E;lia.
Qed.
Lemma neon_selected_advance : forall r cb j p a s zero,
 0<cb<=e1_min252 r -> (e1_min252 r-cb)mod 7=0 ->0<=j<=6 ->
 e1_selected cb j p(e1_u64(a+j*s))zero ->
 e1_inner_gate r(cb-7)(e1_u64(e1_u64 p+e1_u64(7*s)))(e1_u64(a+(j+7)*s)).
Proof.
 intros r cb j p a s zero HC HS Hj HP.
 destruct(neon_group_live_or_done r cb HC HS)as[Done|Live].
 - unfold e1_inner_gate;left;exact Done.
 - unfold e1_selected in HP;destruct HP as[[Hjlive E]|[Hjdead E]];[subst p|lia].
   unfold e1_inner_gate;right;unfold e1_u64.
   rewrite !unsigned_unsigned_add_l,!unsigned_unsigned_add_r by lia.
   f_equal;ring.
Qed.
Print Assumptions neon_group_live_or_done.
Print Assumptions neon_selected_advance.
