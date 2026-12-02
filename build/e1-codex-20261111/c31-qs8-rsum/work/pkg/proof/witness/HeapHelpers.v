From Coq Require Import ZArith Lia List.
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


From SimpleC.SL Require Import StoreAux.
Import ListNotations.
Lemma int_zero_bytes : forall p, aligned_4 p ->
 p # Char |-> 0 ** (p+1) # Char |-> 0 ** (p+2) # Char |-> 0 ** (p+3) # Char |-> 0
 |-- p # Int |-> 0.
Proof.
 intros p Hp;rewrite store_int_store_char.
 Exists 0 0 0 0.
 assert(Hm:merge_int 0 0 0 0 0)by(vm_compute;repeat split;reflexivity).
 entailer_with ltac:(unfold Int.min_signed,Int.max_signed;cbn;lia).
Qed.
Lemma char_zero_16_bytes : forall p,
 p # Char |-> 0 ** (p+1) # Char |-> 0 ** (p+2) # Char |-> 0 ** (p+3) # Char |-> 0 ** (p+4) # Char |-> 0 ** (p+5) # Char |-> 0 ** (p+6) # Char |-> 0 ** (p+7) # Char |-> 0 ** (p+8) # Char |-> 0 ** (p+9) # Char |-> 0 ** (p+10) # Char |-> 0 ** (p+11) # Char |-> 0 ** (p+12) # Char |-> 0 ** (p+13) # Char |-> 0 ** (p+14) # Char |-> 0 ** (p+15) # Char |-> 0
 |-- CharArray.full p 16 (repeat 0 16).
Proof.
 intros;unfold CharArray.full,store_array;cbn[store_array_rec repeat].
 unfold StoreCharAsElement.storeA,StoreCharAsElement.sizeA.
 rewrite sizeof_char.
 replace(p+(0)*1)with p by lia.
 replace(p+(0+1)*1)with (p+1) by lia.
 replace(p+(0+1+1)*1)with (p+2) by lia.
 replace(p+(0+1+1+1)*1)with (p+3) by lia.
 replace(p+(0+1+1+1+1)*1)with (p+4) by lia.
 replace(p+(0+1+1+1+1+1)*1)with (p+5) by lia.
 replace(p+(0+1+1+1+1+1+1)*1)with (p+6) by lia.
 replace(p+(0+1+1+1+1+1+1+1)*1)with (p+7) by lia.
 replace(p+(0+1+1+1+1+1+1+1+1)*1)with (p+8) by lia.
 replace(p+(0+1+1+1+1+1+1+1+1+1)*1)with (p+9) by lia.
 replace(p+(0+1+1+1+1+1+1+1+1+1+1)*1)with (p+10) by lia.
 replace(p+(0+1+1+1+1+1+1+1+1+1+1+1)*1)with (p+11) by lia.
 replace(p+(0+1+1+1+1+1+1+1+1+1+1+1+1)*1)with (p+12) by lia.
 replace(p+(0+1+1+1+1+1+1+1+1+1+1+1+1+1)*1)with (p+13) by lia.
 replace(p+(0+1+1+1+1+1+1+1+1+1+1+1+1+1+1)*1)with (p+14) by lia.
 replace(p+(0+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1)*1)with (p+15) by lia.
 entailer_with ltac:(lia).
Qed.
