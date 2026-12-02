(* Functional target of the actual ordinary mp_correct_nan body.
   This records its nine-input groups and two different first/later clamps.
   The numeric RVV fold is an input to this helper, not redefined here. *)
From Coq Require Import ZArith List Lia.
From MaxPool Require Export C031 MemoryWindows NanTreeSpec.
From MaxPool Require Import KernelState NanProjection.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.

Definition c05_correct_domain (F:MPFloatMap) (PT:MPPtrMap)
  (table offset K vl:Z) : Prop :=
  mp_ptr_window PT table (mp_pointer_count K) /\
  forall i, 0<=i<mp_pointer_count K ->
    mp_window F (mp_ptr_get PT (table+8*i)+offset) vl /\
    mp_c031_add (mp_ptr_get PT (table+8*i)) (offset+4*vl).

Definition c05_input_word (F:MPFloatMap) (PT:MPPtrMap)
  (table offset K group tap channel:Z) : Z :=
  bits_of_fp32 (mp_get F
    (mp_ptr_get PT (table+8*mp_row_index K group tap)+offset+4*channel)).

Definition c05_group_word (F:MPFloatMap) (PT:MPPtrMap)
  (table offset K group channel:Z) : Z :=
  mp_nan_tree_bits
    (c05_input_word F PT table offset K group 0 channel)
    (c05_input_word F PT table offset K group 1 channel)
    (c05_input_word F PT table offset K group 2 channel)
    (c05_input_word F PT table offset K group 3 channel)
    (c05_input_word F PT table offset K group 4 channel)
    (c05_input_word F PT table offset K group 5 channel)
    (c05_input_word F PT table offset K group 6 channel)
    (c05_input_word F PT table offset K group 7 channel)
    (c05_input_word F PT table offset K group 8 channel).

Fixpoint c05_previous_word (F:MPFloatMap) (PT:MPPtrMap)
  (table offset K channel:Z) (lo hi:fp32) (completed:nat) : Z :=
  match completed with
  | O=>0 (* Ghost default only; first==1 never reads the uninitialized array. *)
  | S n=>
    let group:=c05_group_word F PT table offset K (Z.of_nat n) channel in
    let lower:=match n with
      | O=>mp_restore_bits group (bits_of_fp32 lo) 0
      | S _=>mp_restore_bits (c05_previous_word F PT table offset K channel lo hi n) group 0
      end in
    mp_restore_bits lower (bits_of_fp32 hi) 0
  end.

Definition c05_group_count (K:Z) : nat := S (Z.to_nat (mp_extra_groups K)).
Definition c05_previous_words F PT table offset K vl lo hi completed : list Z :=
  RvvModel.vgen vl (fun j=>c05_previous_word F PT table offset K j lo hi completed).
Definition c05_corrected_words F PT table offset K vl lo hi (numeric:list fp32) : list Z :=
  let previous:=fun j=>c05_previous_word F PT table offset K j lo hi (c05_group_count K) in
  RvvModel.vgen vl (fun j=>
    if previous j =? 0 then bits_of_fp32 (Znth j numeric mp_zero) else previous j).
Definition c05_corrected_floats F PT table offset K vl lo hi numeric : list fp32 :=
  RvvModel.rv_vse_f32_list vl (c05_corrected_words F PT table offset K vl lo hi numeric).

Lemma c05_input_word_range : forall F PT table offset K group tap channel,
  0<=c05_input_word F PT table offset K group tap channel<4294967296.
Proof. intros;unfold c05_input_word;pose proof (mp_fp32_bits_range (mp_get F
  (mp_ptr_get PT (table+8*mp_row_index K group tap)+offset+4*channel)));lia. Qed.

Lemma c05_group_word_range : forall F PT table offset K group channel,
  0<=c05_group_word F PT table offset K group channel<4294967296.
Proof.
  intros;unfold c05_group_word,mp_nan_tree_bits.
  repeat apply mp_restore_bits_range32;try apply c05_input_word_range;lia.
Qed.

Lemma c05_previous_word_range : forall completed F PT table offset K channel lo hi,
  0<=c05_previous_word F PT table offset K channel lo hi completed<4294967296.
Proof.
  induction completed as [|n IH];intros;[cbn;lia|].
  cbn [c05_previous_word];apply mp_restore_bits_range32;
    try (pose proof (mp_fp32_bits_range hi);lia).
  - destruct n;apply mp_restore_bits_range32;
      try apply c05_group_word_range;try apply IH;
      try (pose proof (mp_fp32_bits_range lo);lia);lia.
Qed.
