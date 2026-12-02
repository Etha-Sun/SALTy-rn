(* Numeric data-flow model of the unchanged optimized RVV main loop.
   Uses only the pinned unified RVV operation definitions. *)
From Coq Require Import ZArith List Lia.
From MaxPool Require Import KernelState KernelFacts MemoryWindows Bits.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.

Definition mp_rvv_input_word F PT table offset row channel : Z :=
  bits32(mp_get F (mp_u64(mp_ptr_get PT(table+8*row)+offset)+4*channel)).
Fixpoint mp_rvv_extra F PT table offset channel (count:nat) : Z :=
  match count with
  | O=>mp_rvv_input_word F PT table offset 0 channel
  | S n=>rv_fmax (mp_rvv_extra F PT table offset channel n)
      (mp_rvv_input_word F PT table offset (1+Z.of_nat n) channel)
  end.
Definition mp_rvv_acc_word F PT table offset channel processed : Z :=
  mp_rvv_extra F PT table offset channel (Z.to_nat(processed-1)).
Definition mp_rvv_acc_list F PT table offset channel vl processed : list Z :=
  vgen vl(fun j=>mp_rvv_acc_word F PT table offset(channel+j)processed).
Definition mp_rvv_acc_rel F PT table offset channel vl processed (V:list Z) : Prop :=
  forall j,0<=j<vl ->Znth j V 0=mp_rvv_acc_word F PT table offset(channel+j)processed.
Definition mp_rvv_clamped_word F PT table offset K channel lo hi : Z :=
  rv_fmin (rv_fmax (mp_rvv_acc_word F PT table offset channel (Z.max 1 K)) (bits32 lo)) (bits32 hi).
Definition mp_final_partial F PT old table offset output K done lo hi : MPOutput :=
  mp_write old output done(fun j=>mp_result_lane F PT table offset K j lo hi).

Lemma mp_rvv_input_word_range : forall F PT table offset row channel,
  0<=mp_rvv_input_word F PT table offset row channel<4294967296.
Proof. intros;unfold mp_rvv_input_word,bits32;pose proof(mp_fp32_bits_range (mp_get F
  (mp_u64(mp_ptr_get PT(table+8*row)+offset)+4*channel)));lia. Qed.

Lemma mp_rvv_fmax_range : forall a b,
  0<=a<4294967296 ->0<=b<4294967296 ->0<=rv_fmax a b<4294967296.
Proof.
  intros a b Ha Hb;unfold rv_fmax,cnan_bits.
  destruct(isnan32 a), (isnan32 b);try lia.
  destruct(Binary.Bcompare 24 128 (of32 a)(of32 b))as[c|];
    try destruct c;try destruct(sign32 a);lia.
Qed.

Lemma mp_rvv_fmin_range : forall a b,
  0<=a<4294967296 ->0<=b<4294967296 ->0<=rv_fmin a b<4294967296.
Proof.
  intros a b Ha Hb;unfold rv_fmin,cnan_bits.
  destruct(isnan32 a), (isnan32 b);try lia.
  destruct(Binary.Bcompare 24 128 (of32 a)(of32 b))as[c|];
    try destruct c;try destruct(sign32 a);lia.
Qed.

Lemma mp_rvv_extra_range : forall n F PT table offset channel,
  0<=mp_rvv_extra F PT table offset channel n<4294967296.
Proof.
  induction n;intros;cbn[mp_rvv_extra];[apply mp_rvv_input_word_range|].
  apply mp_rvv_fmax_range;[apply IHn|apply mp_rvv_input_word_range].
Qed.

Lemma mp_rvv_acc_one : forall F PT table offset channel,
  mp_rvv_acc_word F PT table offset channel 1=mp_rvv_input_word F PT table offset 0 channel.
Proof. reflexivity. Qed.

Lemma mp_rvv_acc_step : forall F PT table offset channel processed,
  1<=processed ->
  mp_rvv_acc_word F PT table offset channel(processed+1)=
    rv_fmax (mp_rvv_acc_word F PT table offset channel processed)
      (mp_rvv_input_word F PT table offset processed channel).
Proof.
  intros F PT table offset channel processed Hp;unfold mp_rvv_acc_word.
  replace (Z.to_nat(processed+1-1))with(S(Z.to_nat(processed-1)))by lia.
  cbn[mp_rvv_extra];rewrite Z2Nat.id by lia.
  replace (1+(processed-1))with processed by lia;reflexivity.
Qed.

Lemma mp_rvv_acc_step4 : forall F PT table offset channel processed,
  1<=processed ->
  mp_rvv_acc_word F PT table offset channel(processed+4)=
    rv_fmax (rv_fmax (rv_fmax (rv_fmax
      (mp_rvv_acc_word F PT table offset channel processed)
      (mp_rvv_input_word F PT table offset processed channel))
      (mp_rvv_input_word F PT table offset(processed+1)channel))
      (mp_rvv_input_word F PT table offset(processed+2)channel))
      (mp_rvv_input_word F PT table offset(processed+3)channel).
Proof.
  intros F PT table offset channel processed Hp.
  replace(processed+4)with((processed+3)+1)by lia.
  rewrite mp_rvv_acc_step by lia.
  replace(processed+3)with((processed+2)+1)at 1 by lia.
  rewrite mp_rvv_acc_step by lia.
  replace(processed+2)with((processed+1)+1)at 1 by lia.
  rewrite !mp_rvv_acc_step by lia;reflexivity.
Qed.

Lemma mp_rvv_acc_list_length : forall F PT table offset channel vl processed,
  0<=vl ->Zlength(mp_rvv_acc_list F PT table offset channel vl processed)=vl.
Proof. intros;unfold mp_rvv_acc_list;apply Zlength_vgen;assumption. Qed.

Lemma mp_rvv_acc_list_rel : forall F PT table offset channel vl processed,
  mp_rvv_acc_rel F PT table offset channel vl processed
    (mp_rvv_acc_list F PT table offset channel vl processed).
Proof. intros;unfold mp_rvv_acc_rel,mp_rvv_acc_list;intros;rewrite Znth_vgen by assumption;reflexivity. Qed.

Definition mp_rvv_clamp_rel F PT table offset K channel vl lo hi (V:list Z):Prop :=
 forall j,0<=j<vl ->Znth j V 0=mp_rvv_clamped_word F PT table offset K(channel+j)lo hi.
Definition mp_rvv_numeric_floats F PT table offset K channel vl lo hi :list fp32 :=
 map of32 (vgen vl(fun j=>mp_rvv_clamped_word F PT table offset K(channel+j)lo hi)).
