From Coq Require Import ZArith List Lia.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib.
Require Import NeonKernelFacts.
Local Open Scope Z_scope.
Lemma neon_v32_zero : forall M b s col,
 e1_v32 M b s col 0 4=n_vdupq_n_s32 0.
Proof. reflexivity. Qed.
Lemma neon_v16_zero : forall M b s col start,
 e1_v16 M b s col start 0 8=n_vmovq_n_s16 0.
Proof. reflexivity. Qed.
Lemma neon_v16_low : forall M b s col start count,
 n_vget_low_s16(e1_v16 M b s col start count 8)=e1_v16 M b s col start count 4.
Proof.
 intros;unfold n_vget_low_s16.
 replace(ngen 4(fun j=>lane j(e1_v16 M b s col start count 8)))with
 (ngen 4(fun j=>lane(j+0)(e1_v16 M b s col start count 8))).
 - rewrite neon_v16_slice by lia;rewrite Z.add_0_r;reflexivity.
 - unfold ngen;apply map_ext;intro j;rewrite Z.add_0_r;reflexivity.
Qed.
Lemma neon_v16_high : forall M b s col start count,
 n_vget_high_s16(e1_v16 M b s col start count 8)=e1_v16 M b s(col+4)start count 4.
Proof. intros;unfold n_vget_high_s16;apply neon_v16_slice;lia. Qed.
Print Assumptions neon_v32_zero.
Print Assumptions neon_v16_zero.
Print Assumptions neon_v16_low.
Print Assumptions neon_v16_high.
