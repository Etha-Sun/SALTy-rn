(* Signed-32 mask observations retain the complete original input domain. *)
From Coq Require Import ZArith List Lia Bool.
From VektoRvv Require Import RvvModel.
From C04Spec Require Import Model.
From C04Rvv Require Import ActiveFacts.
Local Open Scope Z_scope.
Lemma signed_u32 : forall z,RvvModel.s32(u32 z)=Model.s32 z.
Proof. intros;unfold RvvModel.s32,Model.s32,u32;rewrite Z.mod_mod by lia;reflexivity. Qed.
Lemma signed_model : forall z,RvvModel.s32 z=Model.s32 z.
Proof. reflexivity. Qed.
Lemma active_sge : forall n A s T a,active_eq n A a ->
 active_eq n(rv_vmsge_vx_list n A s++T)(fun j=>rv_sge32(a j)s).
Proof.
 intros n A s T a HA j HJ;unfold rv_vmsge_vx_list,vmap1.
 rewrite(active_tail n _ T j HJ),HA by assumption;reflexivity.
Qed.
Lemma active_slt : forall n A s T a,active_eq n A a ->
 active_eq n(rv_vmslt_vx_list n A s++T)(fun j=>rv_slt32(a j)s).
Proof.
 intros n A s T a HA j HJ;unfold rv_vmslt_vx_list,vmap1.
 rewrite(active_tail n _ T j HJ),HA by assumption;reflexivity.
Qed.
Lemma active_mand : forall n A B T a b,active_eq n A a ->active_eq n B b ->
 active_eq n(rv_vmand_list n A B++T)(fun j=>b2z(negb(a j=?0)&&negb(b j=?0))).
Proof.
 intros n A B T a b HA HB j HJ;unfold rv_vmand_list,vmap2.
 rewrite(active_tail n _ T j HJ),HA,HB by assumption;reflexivity.
Qed.
Lemma mask_sample : forall width col,
 b2z(negb(rv_sge32(u32 col)0=?0)&&negb(rv_slt32(u32 col)width=?0))=
 if b_mask width col then 1 else 0.
Proof.
 intros;unfold rv_sge32,rv_slt32;rewrite !signed_u32,signed_model.
 change (b2z(negb(b2z(0<=?Model.s32 col)=?0)&&negb(b2z(Model.s32 col<?Model.s32 width)=?0))=
 if b_mask width col then 1 else 0).
 unfold b_mask,b2z;destruct(0<=?Model.s32 col);destruct(Model.s32 col<?Model.s32 width);reflexivity.
Qed.
Print Assumptions signed_u32.
Print Assumptions signed_model.
Print Assumptions active_sge.
Print Assumptions active_slt.
Print Assumptions active_mand.
Print Assumptions mask_sample.
