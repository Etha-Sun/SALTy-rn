From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From MaxPool Require Export CorrectionState.
From MaxPool Require Import CorrectionFacts CorrectionLists.
From VektoRvv Require Import RvvModel.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.

Lemma c05_undef_prefix_split : forall p n m,
  0<=n<=m ->
  UIntArray.undef_full p m --||--
    UIntArray.undef_full p n**UIntArray.undef_full (p+4*n) (m-n).
Proof.
  intros p n m Hnm.
  replace (p+4*n) with (p+n*sizeof(UINT)) by (change(sizeof(UINT))with 4;lia).
  split;[apply UIntArray.undef_full_split_to_undef_full|apply UIntArray.undef_full_merge_to_undef_full];assumption.
Qed.

Lemma c05_forget_prefix : forall p n m xs,
  0<=n<=m ->
  UIntArray.full p n xs**UIntArray.undef_full (p+4*n) (m-n) |--
    UIntArray.undef_full p m.
Proof.
  intros p n m xs Hnm;sep_apply UIntArray.full_to_undef_full.
  apply (proj2 (c05_undef_prefix_split p n m Hnm)).
Qed.

Lemma c05_previous_initial : forall F PT table offset K group vl lo hi previous,
  c05_previous_layout F PT table offset K group vl lo hi previous 1 0 --||--
    UIntArray.undef_full previous 128.
Proof.
  intros;unfold c05_previous_layout.
  change (UIntArray.full previous 0 nil**UIntArray.undef_full (previous+0) 128 --||--
    UIntArray.undef_full previous 128).
  rewrite UIntArray.full_empty,Z.add_0_r;split;entailer!.
Qed.

Lemma c05_lanes_unloaded : forall n F PT table offset K group vl base loaded start,
  loaded<=start ->
  c05_lanes_range F PT table offset K group vl base loaded start n --||--
    UIntArray.undef_full (base+512*start) (128*Z.of_nat n).
Proof.
  induction n as [|n IH];intros F PT table offset K group vl base loaded start Hstart.
  - cbn [c05_lanes_range];rewrite Z.mul_0_r;rewrite UIntArray.undef_full_empty;split;entailer!.
  - cbn [c05_lanes_range].
    assert (E:(start<?loaded)=false) by (apply Z.ltb_ge;lia);rewrite E.
    rewrite IH by lia.
    rewrite Nat2Z.inj_succ.
    replace (128*Z.succ(Z.of_nat n)) with (128+128*Z.of_nat n) by lia.
    rewrite (c05_undef_prefix_split (base+512*start) 128 (128+128*Z.of_nat n)) by lia.
    replace (128+128*Z.of_nat n-128) with (128*Z.of_nat n) by lia.
    replace (base+512*start+4*128) with (base+512*(start+1)) by lia.
    split;entailer!.
Qed.

Lemma c05_lanes_initial : forall F PT table offset K group vl base,
  UIntArray.undef_full base 1152 --||--
    c05_lanes F PT table offset K group vl base 0.
Proof.
  intros;unfold c05_lanes;rewrite c05_lanes_unloaded by lia.
  change (UIntArray.undef_full base 1152 --||-- UIntArray.undef_full (base+0) 1152).
  rewrite Z.add_0_r;split;entailer!.
Qed.

Lemma c05_lanes_range_split : forall n m F PT table offset K group vl base loaded start,
  c05_lanes_range F PT table offset K group vl base loaded start (n+m) --||--
    c05_lanes_range F PT table offset K group vl base loaded start n**
    c05_lanes_range F PT table offset K group vl base loaded (start+Z.of_nat n) m.
Proof.
  induction n as [|n IH];intros m F PT table offset K group vl base loaded start.
  - cbn [Nat.add c05_lanes_range];rewrite Z.add_0_r;split;entailer!.
  - cbn [Nat.add c05_lanes_range];rewrite IH,Nat2Z.inj_succ.
    replace (start+1+Z.of_nat n) with (start+Z.succ(Z.of_nat n)) by lia.
    split;entailer!.
Qed.

Lemma c05_lanes_slot_split : forall F PT table offset K group vl base loaded tap,
  0<=tap<9 ->
  c05_lanes F PT table offset K group vl base loaded --||--
    c05_lanes_range F PT table offset K group vl base loaded 0 (Z.to_nat tap)**
    (if tap <? loaded then c05_lane_slot F PT table offset K group tap vl base
     else UIntArray.undef_full (base+512*tap) 128)**
    c05_lanes_range F PT table offset K group vl base loaded (tap+1) (Z.to_nat(8-tap)).
Proof.
  intros F PT table offset K group vl base loaded tap Htap;unfold c05_lanes.
  replace 9%nat with (Z.to_nat tap+S(Z.to_nat(8-tap)))%nat by lia.
  rewrite c05_lanes_range_split.
  rewrite Z.add_0_l,Z2Nat.id by lia.
  cbn [c05_lanes_range];split;entailer!.
Qed.

Lemma c05_lanes_load_view : forall F PT table offset K group vl base tap,
  0<=tap<9 -> 0<=vl<=128 ->
  c05_lanes F PT table offset K group vl base tap --||--
    UIntArray.undef_full (base+512*tap) vl**
    c05_lanes_open F PT table offset K group vl base tap.
Proof.
  intros F PT table offset K group vl base tap Htap Hvl.
  rewrite c05_lanes_slot_split by exact Htap.
  assert (E:(tap<?tap)=false) by (apply Z.ltb_ge;lia);rewrite E.
  rewrite c05_undef_prefix_split by exact Hvl.
  unfold c05_lanes_open;split;entailer!.
Qed.

Lemma c05_lanes_range_ext : forall n F PT table offset K group vl base start loaded loaded',
  (forall i, start<=i<start+Z.of_nat n -> (i<?loaded)=(i<?loaded')) ->
  c05_lanes_range F PT table offset K group vl base loaded start n=
    c05_lanes_range F PT table offset K group vl base loaded' start n.
Proof.
  induction n as [|n IH];intros F PT table offset K group vl base start loaded loaded' Hsame.
  - reflexivity.
  - cbn [c05_lanes_range].
    rewrite (Hsame start) by (rewrite Nat2Z.inj_succ;lia).
    rewrite (IH F PT table offset K group vl base (start+1) loaded loaded');[reflexivity|].
    intros i Hi;apply Hsame;rewrite Nat2Z.inj_succ;lia.
Qed.

Lemma c05_lanes_load_back : forall F PT table offset K group vl base tap,
  0<=tap<9 ->
  UIntArray.full (base+512*tap) vl (c05_row_words F PT table offset K group tap vl)**
    c05_lanes_open F PT table offset K group vl base tap |--
    c05_lanes F PT table offset K group vl base (tap+1).
Proof.
  intros F PT table offset K group vl base tap Htap.
  rewrite c05_lanes_slot_split by exact Htap.
  assert (E:(tap<?tap+1)=true) by (apply Z.ltb_lt;lia);rewrite E.
  unfold c05_lanes_open,c05_lane_slot.
  rewrite (c05_lanes_range_ext (Z.to_nat tap) F PT table offset K group vl base 0 tap (tap+1)).
  2:{ intros i Hi;rewrite Z2Nat.id in Hi by lia.
      assert (E1:(i<?tap)=true) by (apply Z.ltb_lt;lia).
      assert (E2:(i<?tap+1)=true) by (apply Z.ltb_lt;lia);congruence. }
  rewrite (c05_lanes_range_ext (Z.to_nat(8-tap)) F PT table offset K group vl base (tap+1) tap (tap+1)).
  2:{ intros i Hi;assert (E1:(i<?tap)=false) by (apply Z.ltb_ge;lia).
      assert (E2:(i<?tap+1)=false) by (apply Z.ltb_ge;lia);congruence. }
  entailer!.
Qed.

Lemma c05_uint_read_view : forall p vl xs j,
  0<=j<vl ->
  UIntArray.full p vl xs --||--
    ((p+4*j) # UInt |-> Znth j xs 0)**UIntArray.missing_i p j 0 vl xs.
Proof.
  intros p vl xs j Hj;split.
  - sep_apply (UIntArray.full_split_to_missing_i p j vl xs 0);[|exact Hj].
    unfold StoreUIntAsElement.storeA,StoreUIntAsElement.sizeA.
    change (sizeof(UINT)) with 4;rewrite Z.mul_comm;entailer!.
  - replace (p+4*j) with (p+j*sizeof(UINT)) by (change(sizeof(UINT))with 4;lia).
    change ((StoreUIntAsElement.storeA p j (Znth j xs 0))**UIntArray.missing_i p j 0 vl xs |--
      UIntArray.full p vl xs).
    eapply derivable1_trans.
    + apply (UIntArray.missing_i_merge_to_full p j vl (Znth j xs 0) xs Hj).
    + rewrite replace_Znth_Znth;entailer!.
Qed.

Fixpoint c05_lane_reads_n F PT table offset K group (vl:Z) base j tap (n:nat) : Assertion :=
  match n with
  | O=>emp
  | S rest=>
    ((base+512*tap+4*j) # UInt |-> c05_input_word F PT table offset K group tap j)**
    c05_lane_reads_n F PT table offset K group vl base j (tap+1) rest
  end.

Lemma c05_lanes_read_view_n : forall n F PT table offset K group vl base j tap,
  0<=tap -> tap+Z.of_nat n<=9 -> 0<=j<vl ->
  c05_lanes_range F PT table offset K group vl base 9 tap n --||--
    c05_lanes_read_frame_n F PT table offset K group vl base j tap n**
    c05_lane_reads_n F PT table offset K group vl base j tap n.
Proof.
  induction n as [|n IH];intros F PT table offset K group vl base j tap Htap Hn Hj.
  - cbn [c05_lanes_range c05_lanes_read_frame_n c05_lane_reads_n];split;entailer!.
  - cbn [c05_lanes_range c05_lanes_read_frame_n c05_lane_reads_n].
    assert (E:(tap<?9)=true) by (apply Z.ltb_lt;rewrite Nat2Z.inj_succ in Hn;lia);rewrite E.
    unfold c05_lane_slot.
    rewrite c05_uint_read_view by exact Hj.
    rewrite c05_row_words_nth by exact Hj.
    rewrite (IH F PT table offset K group vl base j (tap+1) ltac:(lia)
      ltac:(rewrite Nat2Z.inj_succ in Hn;lia) Hj).
    split;entailer!.
Qed.

Lemma c05_lanes_read_view : forall F PT table offset K group vl base j,
  0<=j<vl ->
  c05_lanes F PT table offset K group vl base 9 --||--
    c05_lanes_read_frame F PT table offset K group vl base j**
    c05_lane_reads_n F PT table offset K group vl base j 0 9.
Proof.
  intros;unfold c05_lanes,c05_lanes_read_frame;apply c05_lanes_read_view_n;lia.
Qed.

Lemma c05_bounds_read_view : forall lower upper vl lo hi j,
  0<=j<vl ->
  c05_bounds_arrays lower upper vl lo hi --||--
    ((lower+4*j) # UInt |-> bits32 lo)**((upper+4*j) # UInt |-> bits32 hi)**
    c05_bounds_open lower upper vl lo hi j.
Proof.
  intros lower upper vl lo hi j Hj;unfold c05_bounds_arrays,c05_bounds_open.
  rewrite (c05_uint_read_view lower vl (rv_vfmv_v_f_list vl (bits32 lo)) j Hj).
  rewrite (c05_uint_read_view upper vl (rv_vfmv_v_f_list vl (bits32 hi)) j Hj).
  unfold rv_vfmv_v_f_list;rewrite !Znth_vgen by exact Hj;split;entailer!.
Qed.

Lemma c05_uint_undef_one : forall p,
  UIntArray.undef_full p 1 --||-- (p # UInt |->_).
Proof.
  intros;change ((((p+0) # UInt |->_)**(“ 1=1 ”&&emp)) --||-- (p # UInt |->_)).
  rewrite Z.add_0_r;split;entailer!.
Qed.

Lemma c05_previous_first_view : forall F PT table offset K group vl lo hi previous j,
  0<=j<vl -> vl<=128 ->
  c05_previous_layout F PT table offset K group vl lo hi previous 1 j --||--
    ((previous+4*j) # UInt |->_)**
    c05_previous_open F PT table offset K group vl lo hi previous 1 j.
Proof.
  intros F PT table offset K group vl lo hi previous j Hj Hvl.
  unfold c05_previous_layout,c05_previous_open.
  rewrite Z.eqb_refl.
  rewrite (c05_undef_prefix_split (previous+4*j) 1 (128-j)) by lia.
  rewrite c05_uint_undef_one.
  replace (previous+4*j+4*1) with (previous+4*(j+1)) by lia.
  replace (128-j-1) with (127-j) by lia.
  split;entailer!.
Qed.

Lemma c05_previous_later_view : forall F PT table offset K group vl lo hi previous j,
  0<=j<vl ->
  c05_previous_layout F PT table offset K group vl lo hi previous 0 j --||--
    ((previous+4*j) # UInt |-> c05_previous_word_z F PT table offset K group vl lo hi j)**
    c05_previous_open F PT table offset K group vl lo hi previous 0 j.
Proof.
  intros F PT table offset K group vl lo hi previous j Hj.
  unfold c05_previous_layout,c05_previous_open,c05_previous_word_z,c05_group_after_words.
  assert (Efirst:(0=?1)=false) by reflexivity;rewrite Efirst.
  rewrite (c05_uint_read_view _ _ _ j Hj).
  pose proof(c05_previous_length F PT table offset K vl lo hi (Z.to_nat group) ltac:(lia)) as Hb.
  pose proof(c05_previous_length F PT table offset K vl lo hi (S(Z.to_nat group)) ltac:(lia)) as Ha.
  rewrite c05_update_nth by lia.
  assert (E:(j<?j)=false) by (apply Z.ltb_ge;lia);rewrite E.
  rewrite c05_previous_nth by exact Hj.
  split;entailer!.
Qed.

Lemma c05_uint_full_one : forall p v,
  UIntArray.full p 1 (cons v nil) --||-- (p # UInt |-> v).
Proof.
  intros;rewrite UIntArray.full_unfold,UIntArray.seg_empty.
  unfold StoreUIntAsElement.storeA;rewrite Z.mul_0_l,Z.add_0_r;split;entailer!.
Qed.

Lemma c05_uint_write_view : forall p vl xs j v,
  0<=j<vl ->
  ((p+4*j) # UInt |->v)**UIntArray.missing_i p j 0 vl xs |--
    UIntArray.full p vl (replace_Znth j v xs).
Proof.
  intros p vl xs j v Hj.
  replace (p+4*j) with (p+j*sizeof(UINT)) by (change(sizeof(UINT))with 4;lia).
  apply (UIntArray.missing_i_merge_to_full p j vl v xs Hj).
Qed.

Lemma c05_uint_prefix_next : forall p xs j,
  0<=j<Zlength xs ->
  UIntArray.full p j (sublist 0 j xs)**((p+4*j) # UInt |->Znth j xs 0) |--
    UIntArray.full p (j+1) (sublist 0 (j+1) xs).
Proof.
  intros p xs j Hj;rewrite <-c05_uint_full_one.
  pose proof (UIntArray.full_merge_to_full p j (j+1) (sublist 0 j xs)
    (cons (Znth j xs 0) nil) ltac:(lia)) as Hmerge.
  change (sizeof(UINT)) with 4 in Hmerge.
  replace (j+1-j) with 1 in Hmerge by lia.
  rewrite (Z.mul_comm j 4) in Hmerge.
  eapply derivable1_trans;[exact Hmerge|].
  rewrite (sublist_split 0 (j+1) j xs ltac:(lia) ltac:(lia)),(sublist_single 0 j xs Hj).
  entailer!.
Qed.

Lemma c05_previous_write_back : forall F PT table offset K group vl lo hi previous first j,
  0<=j<vl ->
  ((previous+4*j) # UInt |-> Znth j (c05_group_after_words F PT table offset K group vl lo hi) 0)**
    c05_previous_open F PT table offset K group vl lo hi previous first j |--
    c05_previous_layout F PT table offset K group vl lo hi previous first (j+1).
Proof.
  intros F PT table offset K group vl lo hi previous first j Hj.
  unfold c05_previous_open,c05_previous_layout,c05_group_after_words.
  pose proof(c05_previous_length F PT table offset K vl lo hi (Z.to_nat group) ltac:(lia)) as Hb.
  pose proof(c05_previous_length F PT table offset K vl lo hi (S(Z.to_nat group)) ltac:(lia)) as Ha.
  destruct (first=?1).
  - eapply derivable1_trans with (y:=
      (UIntArray.full previous j (sublist 0 j (c05_previous_words F PT table offset K vl lo hi (S(Z.to_nat group))))**
       ((previous+4*j) # UInt |->Znth j (c05_previous_words F PT table offset K vl lo hi (S(Z.to_nat group))) 0))**
      UIntArray.undef_full (previous+4*(j+1)) (127-j)).
    + entailer!.
    + rewrite c05_uint_prefix_next by lia.
      replace (128-(j+1)) with (127-j) by lia;entailer!.
  - rewrite logic_equiv_sepcon_assoc.
    rewrite c05_uint_write_view by exact Hj.
    rewrite c05_update_next by lia;entailer!.
Qed.

Lemma c05_previous_z_total : forall F PT table offset K vl lo hi,
  c05_previous_words_z F PT table offset K vl lo hi (c05_group_total_z K)=
    c05_previous_words F PT table offset K vl lo hi (c05_group_count K).
Proof. intros;unfold c05_previous_words_z,c05_group_total_z;rewrite Nat2Z.id;reflexivity. Qed.

Lemma c05_previous_word_z_total : forall F PT table offset K vl lo hi j,
  c05_previous_word_z F PT table offset K (c05_group_total_z K) vl lo hi j=
    c05_previous_word F PT table offset K j lo hi (c05_group_count K).
Proof. intros;unfold c05_previous_word_z,c05_group_total_z;rewrite Nat2Z.id;reflexivity. Qed.

Lemma c05_final_read_view : forall F PT table offset K vl lo hi Numeric previous numeric j,
  0<=j<vl ->
  UIntArray.full previous vl (c05_previous_words_z F PT table offset K vl lo hi (c05_group_total_z K))**
    UIntArray.undef_full (previous+4*vl) (128-vl)**
    UIntArray.full numeric vl (c05_update_prefix (rv_vle_f32_list vl Numeric)
      (c05_corrected_words F PT table offset K vl lo hi Numeric) j)**
    UIntArray.undef_full (numeric+4*vl) (128-vl) --||--
  ((previous+4*j) # UInt |->c05_previous_word_z F PT table offset K (c05_group_total_z K) vl lo hi j)**
    ((numeric+4*j) # UInt |->c05_numeric_word Numeric j)**
    c05_final_frame F PT table offset K vl lo hi Numeric previous numeric j.
Proof.
  intros F PT table offset K vl lo hi Numeric previous numeric j Hj.
  rewrite c05_previous_z_total,c05_previous_word_z_total.
  rewrite (c05_uint_read_view previous vl _ j Hj),(c05_uint_read_view numeric vl _ j Hj).
  rewrite c05_previous_nth by exact Hj.
  pose proof(Zlength_vle_f32 vl Numeric ltac:(lia)) as Hb.
  pose proof(c05_corrected_length F PT table offset K vl lo hi Numeric ltac:(lia)) as Ha.
  rewrite c05_update_nth by lia.
  assert (E:(j<?j)=false) by (apply Z.ltb_ge;lia);rewrite E.
  unfold c05_final_frame,c05_numeric_word,rv_vle_f32_list.
  rewrite Znth_vgen by exact Hj.
  unfold bits32;assert (Ez:of32 0=mp_zero) by reflexivity;rewrite Ez.
  split;entailer!.
Qed.

Lemma c05_final_write_back : forall F PT table offset K vl lo hi Numeric previous numeric j v,
  0<=j<vl -> v=Znth j (c05_corrected_words F PT table offset K vl lo hi Numeric) 0 ->
  ((previous+4*j) # UInt |->c05_previous_word_z F PT table offset K (c05_group_total_z K) vl lo hi j)**
    ((numeric+4*j) # UInt |->v)**
    c05_final_frame F PT table offset K vl lo hi Numeric previous numeric j |--
  UIntArray.full previous vl (c05_previous_words_z F PT table offset K vl lo hi (c05_group_total_z K))**
    UIntArray.undef_full (previous+4*vl) (128-vl)**
    UIntArray.full numeric vl (c05_update_prefix (rv_vle_f32_list vl Numeric)
      (c05_corrected_words F PT table offset K vl lo hi Numeric) (j+1))**
    UIntArray.undef_full (numeric+4*vl) (128-vl).
Proof.
  intros F PT table offset K vl lo hi Numeric previous numeric j v Hj Hv;subst v.
  rewrite c05_previous_z_total,c05_previous_word_z_total;unfold c05_final_frame.
  pose proof(Zlength_vle_f32 vl Numeric ltac:(lia)) as Hb.
  pose proof(c05_corrected_length F PT table offset K vl lo hi Numeric ltac:(lia)) as Ha.
  eapply derivable1_trans with (y:=
    (((numeric+4*j) # UInt |->Znth j (c05_corrected_words F PT table offset K vl lo hi Numeric) 0)**
     UIntArray.missing_i numeric j 0 vl (c05_update_prefix (rv_vle_f32_list vl Numeric)
       (c05_corrected_words F PT table offset K vl lo hi Numeric) j))**
    (((previous+4*j) # UInt |->c05_previous_word F PT table offset K j lo hi (c05_group_count K))**
     UIntArray.missing_i previous j 0 vl (c05_previous_words F PT table offset K vl lo hi (c05_group_count K))**
     UIntArray.undef_full (previous+4*vl) (128-vl)**UIntArray.undef_full (numeric+4*vl) (128-vl))).
  - entailer!.
  - rewrite c05_uint_write_view by exact Hj.
    rewrite c05_update_next by lia.
    rewrite (c05_uint_read_view previous vl _ j Hj).
    rewrite c05_previous_nth by exact Hj;entailer!.
Qed.
