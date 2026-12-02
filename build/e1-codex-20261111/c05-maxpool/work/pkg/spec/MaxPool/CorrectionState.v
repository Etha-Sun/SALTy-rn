(* Concrete scratch-array views for mp_correct_nan's actual loops. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From MaxPool Require Export CorrectionSpec.
From MaxPool Require Import KernelState NanProjection.
From VektoRvv Require Import RvvModel.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.

Definition c05_row_address (PT:MPPtrMap) (table offset index:Z) : Z :=
  mp_ptr_get PT (table+8*index)+offset.
Definition c05_table_cell (table index:Z) : Z := table+8*index.
Definition c05_group_number (group:Z) : Z := group/9.
Definition c05_first (group:Z) : Z := if group=?0 then 1 else 0.
Definition c05_available (remaining:Z) : Z := Z.min remaining 9.
Definition c05_group_total_z (K:Z) : Z := Z.of_nat (c05_group_count K).
Definition c05_completed_z (first group remaining:Z) : Z :=
  if first=?1 then 0 else if remaining=?0 then group/9+1 else group/9.
Definition c05_previous_words_z F PT table offset K vl lo hi completed : list Z :=
  c05_previous_words F PT table offset K vl lo hi (Z.to_nat completed).
Definition c05_completed_state (first group remaining:Z) : nat :=
  Z.to_nat (if first=?1 then 0 else if remaining=?0 then group/9+1 else group/9).
Definition c05_row_words F PT table offset K group tap vl : list Z :=
  rv_vle_f32_list vl (mp_values_n F
    (c05_row_address PT table offset (mp_row_index K group tap)) (Z.to_nat vl)).
Definition c05_row_floats F PT table offset K group tap vl : list fp32 :=
  mp_values_n F (c05_row_address PT table offset (mp_row_index K group tap)) (Z.to_nat vl).
Definition c05_row_rest F PT table offset K group tap vl : MPFloatMap :=
  mp_fpop_window F (c05_row_address PT table offset (mp_row_index K group tap)) (Z.to_nat vl).

Definition c05_lane_slot F PT table offset K group tap vl base : Assertion :=
  UIntArray.full (base+512*tap) vl (c05_row_words F PT table offset K group tap vl)**
    UIntArray.undef_full (base+512*tap+4*vl) (128-vl).

Fixpoint c05_lanes_range F PT table offset K group vl base loaded start (count:nat) : Assertion :=
  match count with
  | O=>emp
  | S n=>
    (if start <? loaded then c05_lane_slot F PT table offset K group start vl base
     else UIntArray.undef_full (base+512*start) 128)**
    c05_lanes_range F PT table offset K group vl base loaded (start+1) n
  end.
Definition c05_lanes F PT table offset K group vl base loaded : Assertion :=
  c05_lanes_range F PT table offset K group vl base loaded 0 9.
Definition c05_lanes_open F PT table offset K group vl base tap : Assertion :=
  c05_lanes_range F PT table offset K group vl base tap 0 (Z.to_nat tap)**
    UIntArray.undef_full (base+512*tap+4*vl) (128-vl)**
    c05_lanes_range F PT table offset K group vl base tap (tap+1) (Z.to_nat (8-tap)).

Fixpoint c05_lanes_read_frame_n F PT table offset K group vl base j tap (n:nat) : Assertion :=
  match n with
  | O=>emp
  | S rest=>
    UIntArray.missing_i (base+512*tap) j 0 vl
      (c05_row_words F PT table offset K group tap vl)**
    UIntArray.undef_full (base+512*tap+4*vl) (128-vl)**
    c05_lanes_read_frame_n F PT table offset K group vl base j (tap+1) rest
  end.
Definition c05_lanes_read_frame F PT table offset K group vl base j : Assertion :=
  c05_lanes_read_frame_n F PT table offset K group vl base j 0 9.

Definition c05_group_after_words F PT table offset K group vl lo hi : list Z :=
  c05_previous_words F PT table offset K vl lo hi (S(Z.to_nat group)).
Definition c05_update_prefix (before after:list Z) (done:Z) : list Z :=
  sublist 0 done after ++ sublist done (Zlength before) before.

Definition c05_previous_layout F PT table offset K group vl lo hi previous first done : Assertion :=
  let after:=c05_group_after_words F PT table offset K group vl lo hi in
  if first=?1 then
    UIntArray.full previous done (sublist 0 done after)**
      UIntArray.undef_full (previous+4*done) (128-done)
  else
    UIntArray.full previous vl (c05_update_prefix
      (c05_previous_words F PT table offset K vl lo hi (Z.to_nat group)) after done)**
      UIntArray.undef_full (previous+4*vl) (128-vl).

Definition c05_previous_open F PT table offset K group vl lo hi previous first j : Assertion :=
  let after:=c05_group_after_words F PT table offset K group vl lo hi in
  if first=?1 then
    UIntArray.full previous j (sublist 0 j after)**
      UIntArray.undef_full (previous+4*(j+1)) (127-j)
  else
    UIntArray.missing_i previous j 0 vl (c05_update_prefix
      (c05_previous_words F PT table offset K vl lo hi (Z.to_nat group)) after j)**
      UIntArray.undef_full (previous+4*vl) (128-vl).

Definition c05_previous_word_z F PT table offset K group (vl:Z) lo hi j : Z :=
  c05_previous_word F PT table offset K j lo hi (Z.to_nat group).
Definition c05_numeric_word (numeric:list fp32) (j:Z) : Z :=
  bits_of_fp32 (Znth j numeric mp_zero).
Definition c05_intermediate F PT table offset K group lo (hi:fp32) first j : Z :=
  if first=?1 then mp_restore_bits (c05_group_word F PT table offset K group j) (bits_of_fp32 lo) 0
  else mp_restore_bits (c05_previous_word F PT table offset K j lo hi (Z.to_nat group))
    (c05_group_word F PT table offset K group j) 0.
Definition c05_final_frame F PT table offset K vl lo hi Numeric previous numeric j : Assertion :=
  UIntArray.missing_i previous j 0 vl
    (c05_previous_words F PT table offset K vl lo hi (c05_group_count K))**
  UIntArray.undef_full (previous+4*vl) (128-vl)**
  UIntArray.missing_i numeric j 0 vl (c05_update_prefix
    (rv_vle_f32_list vl Numeric)
    (c05_corrected_words F PT table offset K vl lo hi Numeric) j)**
  UIntArray.undef_full (numeric+4*vl) (128-vl).

Definition c05_bounds_arrays (lower upper vl:Z) (lo hi:fp32) : Assertion :=
  UIntArray.full lower vl (rv_vfmv_v_f_list vl (bits32 lo))**
  UIntArray.undef_full (lower+4*vl) (128-vl)**
  UIntArray.full upper vl (rv_vfmv_v_f_list vl (bits32 hi))**
  UIntArray.undef_full (upper+4*vl) (128-vl).

Definition c05_bounds_open (lower upper vl:Z) (lo hi:fp32) (j:Z) : Assertion :=
  UIntArray.missing_i lower j 0 vl (rv_vfmv_v_f_list vl (bits32 lo))**
  UIntArray.undef_full (lower+4*vl) (128-vl)**
  UIntArray.missing_i upper j 0 vl (rv_vfmv_v_f_list vl (bits32 hi))**
  UIntArray.undef_full (upper+4*vl) (128-vl).

Lemma c05_row_words_nth : forall F PT table offset K group tap vl j,
  0<=j<vl -> Znth j (c05_row_words F PT table offset K group tap vl) 0=
    c05_input_word F PT table offset K group tap j.
Proof.
  intros F PT table offset K group tap vl j Hj.
  unfold c05_row_words,rv_vle_f32_list;rewrite Znth_vgen by exact Hj.
  rewrite mp_values_n_Znth by (rewrite Z2Nat.id by lia;exact Hj).
  unfold bits32,c05_input_word,c05_row_address;reflexivity.
Qed.

Lemma c05_row_words_length : forall F PT table offset K group tap vl,
  0<=vl -> Zlength(c05_row_words F PT table offset K group tap vl)=vl.
Proof. intros;unfold c05_row_words;apply Zlength_vle_f32;assumption. Qed.
