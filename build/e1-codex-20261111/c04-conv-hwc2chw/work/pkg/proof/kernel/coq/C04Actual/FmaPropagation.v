(* Derived properties of the pinned library's fused operation. *)
From Coq Require Import ZArith Bool Lia.
From NeonLib Require Import NeonLib NeonLibFacts.
From C04Actual Require Import FmaFacts.
Local Open Scope Z_scope.
Lemma fma_nan_left : forall a x y,
 0<=a<4294967296 -> 0<=x<4294967296 -> 0<=y<4294967296 ->
 isnan a=true -> isnan (nl_fma a x y)=true.
Proof.
 intros a x y Ha Hx Hy HNa; unfold nl_fma.
 destruct (issnan a) eqn:HSa; [apply isnan_quiet; assumption|].
 destruct (issnan x) eqn:HSx; [apply isnan_quiet; [assumption|apply snan_nan;assumption]|].
 destruct (issnan y) eqn:HSy; [apply isnan_quiet; [assumption|apply snan_nan;assumption]|].
 rewrite HNa; cbn [andb].
 destruct (isinf x && iszero y || iszero x && isinf y); [reflexivity|assumption].
Qed.
Lemma fma_acc_related : forall a b x y,
 0<=a<4294967296 -> 0<=b<4294967296 ->
 0<=x<4294967296 -> 0<=y<4294967296 ->
 bits_related a b -> bits_related (nl_fma a x y) (nl_fma b x y).
Proof.
 intros a b x y Ha Hb Hx Hy [He|[HNa HNb]].
 - subst b; left; reflexivity.
 - right; split; apply fma_nan_left; assumption.
Qed.
Lemma bits_related_trans : forall a b c,
 bits_related a b -> bits_related b c -> bits_related a c.
Proof. intros a b c [He|Ha] [He'|Hb]; subst; unfold bits_related in *; tauto. Qed.
Lemma fma_range : forall a x y,
 0<=a<4294967296 -> 0<=x<4294967296 -> 0<=y<4294967296 ->
 0<=nl_fma a x y<4294967296.
Proof.
 intros a x y Ha Hx Hy; unfold nl_fma.
 destruct (issnan a); [apply quiet_range;assumption|].
 destruct (issnan x); [apply quiet_range;assumption|].
 destruct (issnan y); [apply quiet_range;assumption|].
 destruct (isnan a && (isinf x && iszero y || iszero x && isinf y)); [unfold DEFNAN;lia|].
 destruct (isnan a); [assumption|].
 destruct (isnan x); [assumption|].
 destruct (isnan y); [assumption|].
 destruct (isinf x && iszero y || iszero x && isinf y); [unfold DEFNAN;lia|].
 destruct (isinf x || isinf y).
 - destruct (isinf a && negb (Bool.eqb (fsgn a) (xorb (fsgn x) (fsgn y)))); [unfold DEFNAN;lia|].
   destruct (xorb (fsgn x) (fsgn y)); lia.
 - destruct (isinf a); [assumption|].
   destruct (fin_me x), (fin_me y), (fin_me a); apply bits32_range.
Qed.
Print Assumptions fma_nan_left.
Print Assumptions fma_acc_related.
Print Assumptions bits_related_trans.
Print Assumptions fma_range.
