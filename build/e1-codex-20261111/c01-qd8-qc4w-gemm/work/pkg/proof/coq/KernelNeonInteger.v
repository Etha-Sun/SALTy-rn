From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Require Export KernelNeon.
Require Import VektoRvv.RvvModel NeonLib.NeonLib IntegerBridge.
Local Open Scope Z_scope.
Lemma acc_prefix_range : forall d p zp lane A,
 0<=acc_prefix d p zp lane A<4294967296.
Proof.
 intros;unfold acc_prefix;induction (Z.to_nat d);cbn [acc_nat].
 - unfold rv_mul32,u32;apply Z.mod_pos_bound;lia.
 - unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia.
Qed.
Lemma neon_dup_zero_point : forall zp,
 n_vld1q_dup_s32(win_get 0 1 (one_z zp))=rep 4 (w32 zp).
Proof. intros;reflexivity. Qed.
Lemma neon_dup_input_scale : forall inv,
 n_vld1q_dup_f32(win_get 0 1 (one_f inv))=n_vdupq_n_f32 inv.
Proof. intros;reflexivity. Qed.
Lemma mul32_word_scalar : forall a x,
 rv_mul32 a (u32 x)=rv_mul32 a x.
Proof.
 intros;unfold rv_mul32,u32.
 rewrite (Z.mul_mod a (x mod 4294967296) 4294967296) by lia.
 rewrite Z.mod_mod by lia;rewrite <-Z.mul_mod by lia;reflexivity.
Qed.
Lemma neon_initial_acc : forall group p zp A,
 0<=group ->
 n_vmulq_s32 (n_vld1q_s32(win_get (4*group) 4 (sums p)))
  (n_vld1q_dup_s32(win_get 0 1 (one_z zp)))=
 neon_acc_group 0 group p zp A.
Proof.
 intros;rewrite neon_dup_zero_point.
 unfold n_vmulq_s32,n_vld1q_s32,map2,rep,neon_acc_group,lane.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite Zlength_ngen,VektoRvv.RvvModel.Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_ngen in Hj by lia.
   repeat rewrite Znth_ngen by lia.
   unfold win_get;rewrite Znth_sublist by lia.
   unfold acc_prefix;cbn [Z.to_nat acc_nat].
   change (rv_mul32 (u32(Znth (j+4*group) (sums p) 0)) (u32 zp)=
    rv_mul32 (u32(Znth (4*group+j) (sums p) 0)) zp).
   rewrite mul32_word_scalar;replace (j+4*group) with (4*group+j) by ring;reflexivity.
Qed.
Print Assumptions acc_prefix_range.
Print Assumptions neon_dup_zero_point.
Print Assumptions neon_dup_input_scale.
Print Assumptions mul32_word_scalar.
Print Assumptions neon_initial_acc.
