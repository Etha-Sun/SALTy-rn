From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
From C30 Require Import Spec NeonFacts Memory Fast MixedFacts.
From NeonLib Require Import NeonMixedU8.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Ltac c30_range := intros;cbn beta;repeat match goal with |- context[if ?b then _ else _]=>destruct b end;apply c30_clamp_range;lia.
Ltac c30_mixed_models :=
 repeat match goal with H:n_vld1_u8_mix_rel ?idx ?S ?R |- context[n_vmax_u8(n_vmin_u8 ?R (n_vget_low_u8(n_vdupq_n_u8 ?hi)))(n_vget_low_u8(n_vdupq_n_u8 ?lo))] =>
 rewrite (c30_neon8_any lo hi R) by (try lia;intros;eapply ld1_u8_mix_bounds;eauto)
 end.
Ltac c30_models := c30_mixed_models;
 repeat match goal with
 | |- context [n_vst1q_u8(n_vminq_u8(n_vmaxq_u8(n_vld1q_u8(win_get ?k 16 ?X))(n_vdupq_n_u8 ?lo))(n_vdupq_n_u8 ?hi))] =>
   fold (c30_neon16 lo hi k X);rewrite (c30_neon16_correct lo hi k X) by assumption||lia
 | |- context [n_vmax_u8(n_vmin_u8(n_vld1_u8(win_get ?k 8 ?X))(n_vget_low_u8(n_vdupq_n_u8 ?hi)))(n_vget_low_u8(n_vdupq_n_u8 ?lo))] =>
   fold (c30_neon8 lo hi k X);rewrite (c30_neon8_correct lo hi k X) by assumption||lia
 end;
 repeat rewrite c30_ext_gen by lia;
 rewrite ?c30_store8_gen,?c30_store1_gen;
 repeat rewrite c30_store32_gen by c30_range;
 repeat rewrite c30_store16_gen by c30_range.
Ltac c30_small := cbn beta;repeat match goal with |- context[if ?b then _ else _]=>destruct b eqn:?;try discriminate end;
 repeat match goal with H : (?a <? ?b) = true |- _ => apply Z.ltb_lt in H | H : (?a <? ?b) = false |- _ =>apply Z.ltb_ge in H end;
 try solve[exfalso;lia];
 repeat match goal with H:n_vld1_u8_mix_rel ?idx (u8_some_pre ?X ?u) ?R |- context[Znth ?j ?R 0] =>
 rewrite(c30_mixed_lane idx X u R j) by (assumption||lia)
 end;
 repeat first [reflexivity | lia | progress f_equal].
Ltac c30_merge := lazymatch goal with
 | |- ?P |-- ?Q => multimatch P with
 | context[UCharArray.full ?p ?k (c30_prefix ?lo ?hi ?k ?X)] => multimatch P with
 | context[UCharArray.full ?q ?n (vgen ?n ?G)] =>
   let HA:=fresh "HA" in assert(HA:q=p+k) by lia;
   let HG:=fresh "HG" in assert(HG:forall j,0<=j<n -> G j=c30_clamp lo hi (Znth (j+k) X 0)) by (intros;c30_small);
   fsep_apply(c30_output_extend_at p q k n lo hi X G ltac:(lia) ltac:(lia) HA HG)
 end end end.
Ltac c30_bits := repeat match goal with H:context[Z.land ?b ?c] |- _ =>
 let v:=eval vm_compute in (Z.land b c) in change (Z.land b c) with v in H end.
Ltac c30_resize := lazymatch goal with |- ?P |-- ?Q =>
 multimatch P with context[UCharArray.full ?p ?k (c30_prefix ?lo ?hi ?k ?X)] =>
 multimatch Q with context[UCharArray.full p ?m (c30_prefix lo hi ?m X)] =>
 let E:=fresh "Elength" in assert(E:k=m) by lia;rewrite E in *
 end end end.
Ltac c30_zero_undef := repeat lazymatch goal with |- ?P |-- _ => multimatch P with context[UCharArray.undef_full ?p ?n] =>
 let E:=fresh in assert(E:n=0) by lia;rewrite E;rewrite UCharArray.undef_full_empty
 end end.
Ltac c30_finish := try c30_resize;c30_zero_undef;c30_list_abs;csimpl;c30_forget;entailer!;try lia.
