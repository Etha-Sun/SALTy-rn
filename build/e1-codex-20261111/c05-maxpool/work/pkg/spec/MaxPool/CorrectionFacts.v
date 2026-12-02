From Coq Require Import ZArith List Lia.
From MaxPool Require Export CorrectionState.
From MaxPool Require Import KernelState KernelFacts NanProjection.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.

Lemma c05_group_division : forall group,
  group mod 9=0 -> 9*c05_group_number group=group.
Proof.
  intros group H;unfold c05_group_number.
  pose proof (Z.div_mod group 9 ltac:(lia));lia.
Qed.

Lemma c05_actual_index : forall K group tap,
  group mod 9=0 -> 0<=tap<9 ->
  (if tap <? c05_available (K-group) then group+tap else group)=
    mp_row_index K (c05_group_number group) tap.
Proof.
  intros K group tap Hg Htap;unfold mp_row_index.
  rewrite c05_group_division by exact Hg.
  unfold c05_available.
  destruct (Z.ltb_spec tap (Z.min (K-group) 9));
    destruct (Z.ltb_spec tap (K-group));try lia.
Qed.

Lemma c05_row_index_range : forall K group tap,
  0<=K -> 0<=group<mp_pointer_count K -> group mod 9=0 -> 0<=tap<9 ->
  0<=mp_row_index K (c05_group_number group) tap<mp_pointer_count K.
Proof.
  intros K group tap HK Hg Hmod Htap;unfold mp_row_index.
  rewrite c05_group_division by exact Hmod.
  unfold mp_pointer_count in *;destruct (Z.ltb_spec tap (K-group));lia.
Qed.

Lemma c05_row_window : forall F PT table offset K group tap vl,
  c05_correct_domain F PT table offset K vl ->
  0<=K -> 0<=group<mp_pointer_count K -> group mod 9=0 -> 0<=tap<9 ->
  mp_window F (c05_row_address PT table offset
    (mp_row_index K (c05_group_number group) tap)) vl.
Proof.
  intros F PT table offset K group tap vl [_ H] HK Hg Hmod Htap.
  unfold c05_row_address;apply (proj1 (H _ (c05_row_index_range K group tap HK Hg Hmod Htap))).
Qed.

Lemma c05_row_floats_words : forall F PT table offset K group tap vl,
  rv_vle_f32_list vl (c05_row_floats F PT table offset K group tap vl)=
    c05_row_words F PT table offset K group tap vl.
Proof. reflexivity. Qed.

Lemma c05_previous_length : forall F PT table offset K vl lo hi completed,
  0<=vl -> Zlength(c05_previous_words F PT table offset K vl lo hi completed)=vl.
Proof. intros;unfold c05_previous_words;apply Zlength_vgen;assumption. Qed.

Lemma c05_corrected_length : forall F PT table offset K vl lo hi numeric,
  0<=vl -> Zlength(c05_corrected_words F PT table offset K vl lo hi numeric)=vl.
Proof. intros;unfold c05_corrected_words;apply Zlength_vgen;assumption. Qed.

Lemma c05_previous_nth : forall F PT table offset K vl lo hi completed j,
  0<=j<vl -> Znth j (c05_previous_words F PT table offset K vl lo hi completed) 0=
    c05_previous_word F PT table offset K j lo hi completed.
Proof. intros;unfold c05_previous_words;rewrite Znth_vgen by assumption;reflexivity. Qed.

Lemma c05_corrected_nth : forall F PT table offset K vl lo hi numeric j,
  0<=j<vl -> Znth j (c05_corrected_words F PT table offset K vl lo hi numeric) 0=
    let previous:=c05_previous_word F PT table offset K j lo hi (c05_group_count K) in
    if previous=?0 then c05_numeric_word numeric j else previous.
Proof. intros;unfold c05_corrected_words,c05_numeric_word;rewrite Znth_vgen by assumption;reflexivity. Qed.

Lemma c05_first_range : forall group, c05_first group=0 \/ c05_first group=1.
Proof. intros;unfold c05_first;destruct (group=?0);auto. Qed.

Lemma c05_first_group : forall group,
  0<=group -> (c05_first group=1 <-> group=0).
Proof. intros;unfold c05_first;destruct (Z.eqb_spec group 0);lia. Qed.

Lemma c05_previous_next : forall F PT table offset K group (vl:Z) lo hi first j,
  0<=group -> group mod 9=0 -> first=c05_first group ->
  mp_restore_bits (c05_intermediate F PT table offset K (c05_group_number group) lo hi first j)
    (bits_of_fp32 hi) 0=
  c05_previous_word F PT table offset K j lo hi (S(Z.to_nat(c05_group_number group))).
Proof.
  intros F PT table offset K group vl lo hi first j Hg Hmod Hfirst.
  subst first;unfold c05_intermediate,c05_first,c05_group_number.
  assert (Hdiv:0<=group/9) by (apply Z.div_pos;lia).
  destruct (Z.eqb_spec group 0) as [E|E].
  - subst group;cbn;reflexivity.
  - assert (Hpos:0<group/9) by
      (pose proof (c05_group_division group Hmod);unfold c05_group_number in *;lia).
    destruct (Z.to_nat (group/9)) eqn:En.
    + assert (Ez:Z.of_nat (Z.to_nat(group/9))=0) by (rewrite En;reflexivity).
      rewrite Z2Nat.id in Ez by lia;lia.
    + cbn [c05_previous_word].
      assert (Ez:Z.of_nat (S n)=group/9) by (rewrite <-En,Z2Nat.id by lia;reflexivity).
      rewrite Ez;reflexivity.
Qed.
