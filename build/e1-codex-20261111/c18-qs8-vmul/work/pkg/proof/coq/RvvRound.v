From Coq Require Import ZArith Reals Lia Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Lemma qs8_rne_div_bound : forall z d,0<d ->
 -d<=2*(d*rne_zdiv z d-z)<=d.
Proof.
 intros z d Hd. pose proof(Z.div_mod z d ltac:(lia)) as E.
 pose proof(Z.mod_pos_bound z d Hd) as Hr.
 unfold rne_zdiv. destruct(Z.compare (2*(z mod d))d)eqn:H.
 - apply Z.compare_eq_iff in H. destruct(Z.even(z/d));nia.
 - pose proof(proj1(Z.compare_lt_iff _ _) H) as HL. nia.
 - pose proof(proj1(Z.compare_gt_iff _ _) H) as HG. nia.
Qed.
Lemma qs8_rne_div_real : forall z d,0<d ->
 (Rabs(IZR(rne_zdiv z d)-IZR z/IZR d)<=/2)%R.
Proof.
 intros z d Hd. pose proof(qs8_rne_div_bound z d Hd) as H.
 apply Rabs_le. assert(Hdr:(0<IZR d)%R) by(apply IZR_lt;lia).
 destruct H as[H1 H2]. apply IZR_le in H1. apply IZR_le in H2.
 repeat rewrite ?minus_IZR,?mult_IZR in H1,H2. change(IZR(-d)) with (IZR(Z.opp d)) in H1. rewrite opp_IZR in H1.
 split;apply (Rmult_le_reg_r (IZR d));try assumption;field_simplify;nra.
Qed.
Lemma qs8_f2z_nearest : forall f:fp32,Binary.is_finite 24 128 f=true ->
 (Rabs(IZR(f2z_rne f)-Binary.B2R 24 128 f)<=/2)%R.
Proof.
 intros f Hf. destruct f as[s|s|s pl Hp|s m e Hb];try discriminate.
 - cbn. rewrite Rminus_0_r,Rabs_R0. lra.
 - unfold f2z_rne,Binary.B2R,B2R,F2R. cbn [Fnum Fexp].
   destruct e as[|p|p].
   + cbn. rewrite Rmult_1_r,Rminus_diag_eq by reflexivity. rewrite Rabs_R0;lra.
   + change(Rabs(IZR(cond_Zopp s(Zpos m)*Z.pow_pos 2 p)-IZR(cond_Zopp s(Zpos m))*IZR(Z.pow_pos 2 p))<=/2)%R.
     rewrite mult_IZR,Rminus_diag_eq by reflexivity. rewrite Rabs_R0;lra.
   + change(Rabs(IZR(rne_zdiv(cond_Zopp s(Zpos m))(Z.pow_pos 2 p))-IZR(cond_Zopp s(Zpos m))/IZR(Z.pow_pos 2 p))<=/2)%R.
     apply qs8_rne_div_real. change(0<2^(Zpos p)). apply Z.pow_pos_nonneg;lia.
Qed.
Print Assumptions qs8_f2z_nearest.
