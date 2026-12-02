(* Active-lane normalization for the original signed masks and index offsets. *)
From Coq Require Import ZArith Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From C04Spec Require Import Model.
From C04Rvv Require Import ActiveFacts MaskFacts MaskCast InputFacts.
Local Open Scope Z_scope.
Lemma active_ext : forall n A f g,active_eq n A f ->(forall j,0<=j<n ->f j=g j) ->active_eq n A g.
Proof. intros n A f g HA HE j HJ;rewrite HA,HE by assumption;reflexivity. Qed.
Lemma active_index_add : forall vl I T x d,
 active_eq vl I(fun j=>u32(2*(x+j)-1)) ->
 active_eq vl(rv_vadd_vx_i32_list vl I d++T)(fun j=>u32(2*(x+j)+d-1)).
Proof.
 intros vl I T x d HI j HJ.
 rewrite(active_add vl I d T(fun j=>u32(2*(x+j)-1))HI j HJ).
 unfold rv_add32,u32;rewrite Z.add_mod_idemp_l by lia;f_equal;ring.
Qed.
Lemma mask_sample_cast : forall n col,
 b2z(negb(rv_sge32(u32 col)0=?0)&&negb(rv_slt32(u32 col)(Model.s32 n)=?0))=
 if b_mask n col then 1 else 0.
Proof.
 intros n col;replace(rv_slt32(u32 col)(Model.s32 n))with(rv_slt32(u32 col)n).
 - apply mask_sample.
 - unfold rv_slt32,RvvModel.s32;rewrite signed_model_mod;reflexivity.
Qed.
Lemma active_mask_pair : forall vl G L T n x d,
 active_eq vl G(fun j=>rv_sge32(u32(2*(x+j)+d-1))0) ->
 active_eq vl L(fun j=>rv_slt32(u32(2*(x+j)+d-1))(Model.s32 n)) ->
 active_eq vl(rv_vmand_list vl G L++T)(fun j=>if b_mask n(2*(x+j)+d-1)then 1 else 0).
Proof.
 intros vl G L T n x d HG HL j HJ.
 rewrite(active_mand vl G L T _ _ HG HL j HJ);apply mask_sample_cast.
Qed.
Print Assumptions active_ext.
Print Assumptions active_index_add.
Print Assumptions mask_sample_cast.
Print Assumptions active_mask_pair.
