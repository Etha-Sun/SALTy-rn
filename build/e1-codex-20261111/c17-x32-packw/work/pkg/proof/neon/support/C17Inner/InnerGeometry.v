From Coq Require Import ZArith List Lia Ring.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress.
Local Open Scope Z_scope.
Lemma c17_span_caps : forall W p k, pw_write_window W p(2*k) ->
 c17_store_cap W p k 0 (2*k) /\ c17_store_cap W p k 1 2 /\ c17_store_cap W(p+8)k 2 2.
Proof.
 intros W p k Hw. split;[unfold c17_store_cap;auto|]. split.
 - unfold c17_store_cap;intro H;apply(c17_write_window_prefix W p(2*k)2 Hw);lia.
 - unfold c17_store_cap;intro H. replace(p+8)with(p+4*2)by ring.
 apply pw_write_window_shift with(cap:=2*k);assumption||lia.
Qed.
Lemma c17_pair_inner : forall F W a b p kc done,
 pw_pair_pre F W a b p kc -> 0<=done<=kc ->
 pw_window F(a+4*done)(kc-done) /\ pw_window F(b+4*done)(kc-done) /\
 pw_write_window W(p+8*done)(2*(kc-done)).
Proof.
 intros F W a b p kc done Hpre Hd.
 unfold pw_pair_pre in Hpre.
 destruct Hpre as[Hkc[Ha[Hb[Hp[Hae[Hbe[Hpe[Haw[Hbw[Hpw Hnd]]]]]]]]]].
 split;[apply pw_window_shift with(cap:=kc);assumption||lia|]. split.
 - apply pw_window_shift with(cap:=kc);assumption||lia.
 - replace(p+8*done)with(p+4*(2*done))by ring.
 apply pw_write_window_shift with(cap:=2*kc);assumption||lia.
Qed.
Print Assumptions c17_span_caps.
Print Assumptions c17_pair_inner.
