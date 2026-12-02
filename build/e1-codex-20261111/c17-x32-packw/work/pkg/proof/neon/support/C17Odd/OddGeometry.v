From Coq Require Import ZArith List Lia Ring.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress.
Local Open Scope Z_scope.
Lemma c17_odd_inner : forall F W a p kc done,
 pw_odd_pre F W a p kc -> 0<=done<=kc ->
 pw_window F(a+4*done)(kc-done) /\ pw_write_window W(p+8*done)(2*(kc-done)).
Proof.
 intros F W a p kc done Hpre Hd.
 unfold pw_odd_pre in Hpre.
 destruct Hpre as[Hkc[Ha[Hp[Hae[Hpe[Haw[Hpw Hnd]]]]]]].
 split;[apply pw_window_shift with(cap:=kc);assumption||lia|].
 replace(p+8*done)with(p+4*(2*done))by ring.
 apply pw_write_window_shift with(cap:=2*kc);assumption||lia.
Qed.
Print Assumptions c17_odd_inner.
