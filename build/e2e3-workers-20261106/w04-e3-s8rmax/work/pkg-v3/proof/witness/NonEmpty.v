From Coq Require Import ZArith Lia.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem CommonAssertion ConAssertion SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope sets.

Definition good (s : model) : Prop := s_STS s == Sets.full /\ s_token s == ∅.

Lemma good_sep : forall (P Q : Assertion) (s1 s2 : model),
  P s1 -> Q s2 -> good s1 -> good s2 -> disjoint (s_mem s1) (s_mem s2) ->
  exists s, (P ** Q) s /\ good s /\ s_mem s = merge (s_mem s1) (s_mem s2).
Proof.
  intros P Q s1 s2 HP HQ [G1 G2] [G3 G4] D.
  exists (mk_Lstate (merge (s_mem s1) (s_mem s2)) Sets.full ∅).
  split; [|split; [split; simpl; reflexivity | reflexivity]].
  exists s1, s2. split; [|auto].
  unfold join, state_join. simpl. split; [apply disjoint_merge_mem_join; auto|].
  split; unfold TokenSet_join, STS_state_join.
  - rewrite G2, G4. sets_unfold. split; [intros; tauto|]. split; intros; tauto.
  - rewrite G1, G3. sets_unfold. intros; tauto.
Qed.

Lemma sc_good : forall p v, 0 <= p <= addr_max_unsigned -> -128 <= v <= 127 ->
  exists s, (p # Char |-> v) s /\ good s /\ s_mem s = single_byte_mem p v.
Proof.
  intros p v Hp Hv.
  exists (mk_Lstate (single_byte_mem p v) Sets.full ∅).
  split; [|split; [split; simpl; reflexivity | reflexivity]].
  assert (Hmax : Byte.max_signed = 127) by reflexivity.
  assert (Hmin : Byte.min_signed = -128) by reflexivity.
  unfold store_char. split.
  - simpl. rewrite Hmax, Hmin. repeat split; lia.
  - unfold store_byte. unfold mstore. exists v. split; [apply Byte.eqm_refl|].
    simpl. split; [reflexivity | split; [reflexivity | reflexivity]].
Qed.

Lemma emp_good : forall P : Prop, P -> exists s, (“ P ” && emp) s /\ good s /\ s_mem s = empty_mem.
Proof.
  intros P HP.
  exists empty_state.
  repeat split; try reflexivity; auto.
Qed.

Lemma emp_good2 : forall P Q : Prop, P -> Q -> exists s, (“ P ” && “ Q ” && emp) s /\ good s /\ s_mem s = empty_mem.
Proof.
  intros P Q HP HQ.
  exists empty_state.
  repeat split; try reflexivity; auto.
Qed.

Ltac disj := let x := fresh "x" in intro x; cbv [merge single_byte_mem empty_mem addr_eqb];
  repeat match goal with |- context [Z.eqb x ?c] => destruct (Z.eqb x c) eqn:? end;
  repeat match goal with H : (_ =? _) = true |- _ => apply Z.eqb_eq in H end;
  cbn; first [solve [trivial] | congruence].

Lemma w : exists s, (CharArray.full 1000 2 (7 :: (-9) :: nil) ** (2000 # Char |-> (-5)) ** (3000 # Char |-> (-5))) s.
Proof.
  unfold CharArray.full. unfold store_array. cbn [store_array_rec].
  unfold StoreCharAsElement.storeA, StoreCharAsElement.sizeA.
  rewrite !sizeof_char.
  assert (R : forall p, 0 <= p <= 3000 -> 0 <= p <= addr_max_unsigned).
  { intros p Hp. assert (3000 <= addr_max_unsigned) by (unfold addr_max_unsigned; unfold Arch64.addr_max_unsigned; vm_compute; discriminate). lia. }
  replace (1000 + 0 * 1) with 1000 by lia.
  replace (1000 + (0 + 1) * 1) with 1001 by lia.
  destruct (sc_good 1000 7) as [s1 [H1 [G1 M1]]]; [apply R; lia | lia |].
  destruct (sc_good 1001 (-9)) as [s2 [H2 [G2 M2]]]; [apply R; lia | lia |].
  destruct (emp_good2 (0 + 1 + 1 = 2) (@nil Z = @nil Z)) as [s3 [H3 [G3 M3]]]; [lia | reflexivity |].
  destruct (sc_good 2000 (-5)) as [s4 [H4 [G4 M4]]]; [apply R; lia | lia |].
  destruct (sc_good 3000 (-5)) as [s5 [H5 [G5 M5]]]; [apply R; lia | lia |].
  destruct (good_sep _ _ s2 s3 H2 H3 G2 G3 ltac:(rewrite M2, M3; disj)) as [s23 [H23 [G23 M23]]].
  destruct (good_sep _ _ s1 s23 H1 H23 G1 G23 ltac:(rewrite M1, M23, M2, M3; disj)) as [s123 [H123 [G123 M123]]].
  destruct (good_sep _ _ s123 s4 H123 H4 G123 G4 ltac:(rewrite M123, M4, M1, M23, M2, M3; disj)) as [s1234 [H1234 [G1234 M1234]]].
  destruct (good_sep _ _ s1234 s5 H1234 H5 G1234 G5 ltac:(rewrite M1234, M5, M123, M4, M1, M23, M2, M3; disj)) as [s12345 [H12345 [G12345 M12345]]].
  exists s12345. exact H12345.
Qed.

(* Concrete instance of the Require of spec.c::equivalent: n = 2, input at 1000 holding [7; -9],
   out_neon at 2000 and out_rvv at 3000, both holding Init = -5. *)
Theorem equivalent_pre_nonempty : equivalent_pre_satisfiable.
Proof.
  destruct w as [s Hs].
  exists 3000, 2000, 1000, 2, (-5), (7 :: (-9) :: nil), s.
  repeat split; try lia; exact Hs.
Qed.
