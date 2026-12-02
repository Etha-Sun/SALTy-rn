From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts NeonLibV161Facts.
Import ListNotations.
Local Open Scope Z_scope.
Lemma c17_tuple_mixed_some : forall X V k, Zlength X=4 -> 0<=k<2 ->
 n_tuple_set_uint32x2x2_t_mixed (some_all X) V k = some_all (n_tuple_set_uint32x2x2_t X V k).
Proof.
 intros X V k H Hk. assert(k=0 \/ k=1)by lia. destruct H0;subst k;
 destruct X as [|a [|b [|c [|d [|e rest]]]]];
 unfold Zlength in H; simpl in H; try lia; reflexivity.
Qed.
Print Assumptions c17_tuple_mixed_some.
