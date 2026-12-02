From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Export PoolEnv PoolFacts CursorFacts PrefixFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma initial_cursors : forall E,pool_valid E ->
 table_at E 0=env_input E /\offset_at E 0=env_offset E /\
 output_at E 0=env_output E /\index_at E 0=env_index E.
Proof.
 intros E HV. pose proof(pool_native_values E HV)as HN.
 unfold native_values in HN. rewrite Forall_forall in HN.
 unfold table_at,offset_at,output_at,index_at.
 rewrite !Z.mul_0_l,!Z.add_0_r.
 repeat split;apply u64_id;apply HN;cbn;tauto.
Qed.
Lemma initial_prefix : forall E,pool_valid E ->prefix_output E 0 0=env_O E /\prefix_index E 0 0=env_I E.
Proof.
 intros E HV. assert(HP:0<env_pixels E)by(unfold pool_valid in HV;tauto).
 exact(prefix_zero E 0 HV ltac:(lia)).
Qed.
