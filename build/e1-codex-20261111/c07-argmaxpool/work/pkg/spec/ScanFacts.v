From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
From ArgmaxPool Require Export PoolEnv PoolFacts.
From ArgmaxPool Require Import VectorLanes.
Module R:=RvvModel. Module N:=NeonLib.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma pool_u32_add : forall x d,
 unsigned_last_nbits(pool_u32 x+d)32=pool_u32(x+d).
Proof. intros;unfold pool_u32,R.u32,unsigned_last_nbits;change(((x mod 4294967296)+d)mod 4294967296=(x+d)mod 4294967296);apply Z.add_mod_idemp_l;lia. Qed.
Lemma rvv_store_values : forall E pix ch r vl V I,
 0<=vl ->regs_match E pix ch r vl V I ->
 R.rv_vse_f32_list vl V=result_values E pix r ch vl.
Proof.
 intros E pix ch r vl V I HL HR.
 apply list_eq_Znth with(d:=N.of32 0).
 - unfold R.rv_vse_f32_list;rewrite length_rvv_vgen,result_values_length by lia;reflexivity.
 - intros j Hj. unfold R.rv_vse_f32_list in Hj. rewrite length_rvv_vgen in Hj by lia.
   unfold R.rv_vse_f32_list,R.vgen,result_values.
   rewrite !nth_zgen by lia. replace(0+j)with j by lia.
   pose proof(f_equal fst (HR j Hj))as H. cbn [fst]in H.
   change(R.of32 (N.lane j V)=N.of32(fst(pool_value E pix (ch+j) r))).
   rewrite H. reflexivity.
Qed.
Lemma rvv_store_indices : forall E pix ch r vl V I,
 0<=vl ->regs_match E pix ch r vl V I ->
 R.rv_vse_u32_list vl I=result_indices E pix r ch vl.
Proof.
 intros E pix ch r vl V I HL HR.
 apply list_eq_Znth with(d:=0).
 - unfold R.rv_vse_u32_list;rewrite length_rvv_vgen,result_indices_length by lia;reflexivity.
 - intros j Hj. unfold R.rv_vse_u32_list in Hj. rewrite length_rvv_vgen in Hj by lia.
   unfold R.rv_vse_u32_list,R.vgen,result_indices.
   rewrite !nth_zgen by lia. replace(0+j)with j by lia.
   exact(f_equal snd(HR j Hj)).
Qed.
