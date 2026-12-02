From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model.
From C04Join Require Import OutputMemory OutputWindowsAll.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Module N := NeonLib.NeonLib.
Definition out_loan_one W O p : Assertion :=
 “ (NoDup W /\ In p W) ” && c04_output (remove Z.eq_dec p W) O.
Definition put_store_lane (O:OutState) (p:Z) (V:list Z) (imm:Z) :=
 c04_output_put O p (N.of32 (N.lane imm V)).
Lemma lend_window_one : forall W O p n,
 output_window W p n -> 1<=n ->
 out_data W O |-- FloatArray.undef_full p 1 ** out_loan_one W O p.
Proof.
 intros W O p n [Hnd Hw] Hn.
 assert (Hp:In p W) by (replace p with (p+4*0) by ring; apply Hw; lia).
 sep_apply (output_lend_one W O p Hnd Hp).
 unfold FloatArray.undef_full, store_undef_array.
 replace (Z.to_nat 1) with 1%nat by reflexivity.
 cbn [store_undef_array_rec]. unfold StoreFloatAsElement.undefstoreA.
 rewrite sizeof_float. replace (p+0*4) with p by lia.
 unfold out_loan_one. entailer!.
Qed.
Lemma return_store_lane : forall W O p V imm,
 out_loan_one W O p ** FloatArray.full p 1 (N.n_vst1q_lane_f32 V imm) |--
 out_data W (put_store_lane O p V imm).
Proof.
 intros. unfold out_loan_one. Intros.
 match goal with H:NoDup W /\ In p W |- _ => destruct H as [Hnd Hp] end.
 unfold put_store_lane. rewrite output_model.
 change (c04_output (remove Z.eq_dec p W) O **
 FloatArray.full p 1 [N.of32 (N.lane imm V)] |--
 c04_output W (c04_output_put O p (N.of32 (N.lane imm V)))).
 unfold FloatArray.full, store_array.
 replace (Z.to_nat 1) with 1%nat by reflexivity.
 cbn [store_array_rec]. unfold StoreFloatAsElement.storeA.
 rewrite sizeof_float. replace (p+0*4) with p by lia.
 sep_apply (c04_output_writeback W O p (N.of32 (N.lane imm V)) Hnd Hp).
 entailer!.
Qed.
Print Assumptions lend_window_one.
Print Assumptions return_store_lane.
