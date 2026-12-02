(* Clamp preserves NaN observation, including payload variation. *)
From Coq Require Import ZArith Bool Lia.
From NeonLib Require Import NeonLib NeonLibFacts.
From C04Actual Require Import FmaFacts.
Local Open Scope Z_scope.
Lemma procnan_range : forall a b r,
 0<=a<4294967296 -> 0<=b<4294967296 -> nl_procnan a b=Some r -> 0<=r<4294967296.
Proof.
 intros a b r Ha Hb HR; unfold nl_procnan in HR.
 destruct (issnan a); [inversion HR;subst;apply quiet_range;assumption|].
 destruct (issnan b); [inversion HR;subst;apply quiet_range;assumption|].
 destruct (isnan a); [inversion HR;subst;assumption|].
 destruct (isnan b); [inversion HR;subst;assumption|discriminate].
Qed.
Lemma procnan_nan_left : forall a b,
 0<=a<4294967296 -> 0<=b<4294967296 -> isnan a=true ->
 exists r, nl_procnan a b=Some r /\ isnan r=true.
Proof.
 intros a b Ha Hb HNa; unfold nl_procnan.
 destruct (issnan a) eqn:HSa; [exists (quiet a);split;[reflexivity|apply isnan_quiet;assumption]|].
 destruct (issnan b) eqn:HSb; [exists (quiet b);split;[reflexivity|apply isnan_quiet;[assumption|apply snan_nan;assumption]]|].
 rewrite HNa; exists a;auto.
Qed.
Lemma max_range : forall a b,
 0<=a<4294967296 -> 0<=b<4294967296 -> 0<=nl_fmax a b<4294967296.
Proof.
 intros a b Ha Hb; unfold nl_fmax; destruct (nl_procnan a b) as [r|] eqn:HR.
 - exact (procnan_range a b r Ha Hb HR).
 - destruct (fkey a <? fkey b), (fkey b <? fkey a), (fkey a =? 0), (fsgn a); assumption.
Qed.
Lemma min_range : forall a b,
 0<=a<4294967296 -> 0<=b<4294967296 -> 0<=nl_fmin a b<4294967296.
Proof.
 intros a b Ha Hb; unfold nl_fmin; destruct (nl_procnan a b) as [r|] eqn:HR.
 - exact (procnan_range a b r Ha Hb HR).
 - destruct (fkey a <? fkey b), (fkey b <? fkey a), (fkey a =? 0), (fsgn a); assumption.
Qed.
Lemma max_nan_left : forall a b,
 0<=a<4294967296 -> 0<=b<4294967296 -> isnan a=true -> isnan (nl_fmax a b)=true.
Proof. intros a b Ha Hb HNa; destruct (procnan_nan_left a b Ha Hb HNa) as [r [HR HN]]; unfold nl_fmax;rewrite HR;assumption. Qed.
Lemma min_nan_left : forall a b,
 0<=a<4294967296 -> 0<=b<4294967296 -> isnan a=true -> isnan (nl_fmin a b)=true.
Proof. intros a b Ha Hb HNa; destruct (procnan_nan_left a b Ha Hb HNa) as [r [HR HN]]; unfold nl_fmin;rewrite HR;assumption. Qed.
Lemma clamp_related : forall a b lo hi,
 0<=a<4294967296 -> 0<=b<4294967296 -> 0<=lo<4294967296 -> 0<=hi<4294967296 ->
 bits_related a b -> bits_related (nl_fmin (nl_fmax a lo) hi) (nl_fmin (nl_fmax b lo) hi).
Proof.
 intros a b lo hi Ha Hb Hlo Hhi [HE|[HNa HNb]].
 - subst b; left;reflexivity.
 - right;split; apply min_nan_left; try assumption; [apply max_range;assumption|apply max_nan_left;assumption|apply max_range;assumption|apply max_nan_left;assumption].
Qed.
Print Assumptions procnan_range.
Print Assumptions procnan_nan_left.
Print Assumptions max_range.
Print Assumptions min_range.
Print Assumptions clamp_related.
