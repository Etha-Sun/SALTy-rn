From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From ArgmaxPool Require Export PoolEnv PoolFacts PrefixFacts.
From ArgmaxPool Require Import EncodingOrder BitPool VectorLanes.
Module N:=NeonLib. Module R:=RvvModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Definition a_row E base j := if j <? env_rows E-base then base+j else base.
Definition a_rows E base := Z.min (env_rows E)(base+9).
Definition a_output E pix base done := fst(pass_prefix E pix base done).
Definition a_index E pix base done := snd(pass_prefix E pix base done).
Definition a_regs E pix base ch n active V I : Prop :=
 regs_match E pix ch (Z.min(env_rows E)(base+n)) active V I.
Definition a_rep x := N.n_vdupq_n_u32 x.
Lemma a_row_valid : forall E base j,0<=base<env_rows E->0<=j->0<=a_row E base j<env_rows E.
Proof. intros;unfold a_row;destruct(Z.ltb_spec j (env_rows E-base));lia. Qed.
Lemma a_row_zero : forall E base,0<=base<env_rows E ->a_row E base 0=base.
Proof. intros;unfold a_row;destruct(Z.ltb_spec 0 (env_rows E-base));lia. Qed.
Lemma mixed_input_row_match : forall E pix row ch active V,
 pool_valid E ->0<=pix<env_pixels E ->0<=row<env_rows E ->0<=ch ->0<=active<=4 ->ch+active<=env_channels E ->
 N.n_vld1q_f32_mix_rel(row_ix E pix row+ch)(env_F E)V ->row_match E pix row ch active V.
Proof.
 intros E pix row ch active V HV HP HR HC HA HB Hload j Hj.
 destruct(pool_valid_row E pix row HV HP HR)as[Haddr[HI[HE HS]]].
 destruct(HS(ch+j)ltac:(lia))as[f Hf].
 unfold row_bits,row_float. rewrite Hf.
 eapply ld1q_f32_mix_lane;try lia;try eassumption.
 replace(row_ix E pix row+ch+j)with(row_ix E pix row+(ch+j))by lia;exact Hf.
Qed.

Definition a_counter_ok E k V := k=0 \/V=a_rep(env_rows E-k).
Definition a_prev_ptr base p := if base =? 0 then 0 else p.
Definition a_loop_output E pix k := if k =? 0 then prefix_output E pix (env_channels E) else a_output E pix (env_rows E-k)0.
Definition a_loop_index E pix k := if k =? 0 then prefix_index E pix (env_channels E) else a_index E pix (env_rows E-k)0.
Definition a_v8_store base done p : Assertion := if done =? 0 then UIntArray.undef_full p 4 else UIntArray.full p 4(a_rep(base+8)).

Definition a_tail2 c := if Z.land c 2 =? 0 then 0 else 2.
Definition a_half V c := if Z.land c 2 =? 0 then N.n_vget_low_f32 V else N.n_vget_high_f32 V.

Definition a_min := Z.min.
