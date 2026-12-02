(* Proof-search helpers of the x8 SSE2 16x16 unit (grows with the VC tactics). *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Require Import VektoRvv.RvvModel.
Require Import XtLib.XtBaseE XtLib.XtDefs XtLib.XtLemmas XtLib.XtMemE XtLib.XtRvvStride XtLib.XtRvvMin XtLib.XtOuter XtLib.XtPhase XtLib.XtRvvUl XtLib.XtRvvAlt
  XtLib.XtRvvAuto XtLib.XtRvvAuto2 XtLib.XtRvvAuto3 XtLib.XtX86 XtLib.XtX86Chain XtLib.XtX86Net XtLib.XtX86Aux.
From XtLibG Require Import XtAvxAuto.
From XtLibG8 Require Import XtX8Net.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

From XtLib Require Import XtX86Col4.
Lemma xt_rd_land16 : forall n q, (q - 2) * (q - 16) = 0 -> 2 <= q -> q <= 16 -> Z.land n (- q) = xt_rd n q.
Proof.
  intros n q H H1 H2. unfold xt_rd.
  assert (q = 2 \/ q = 16) as [-> | ->] by nia.
  - exact (xt_land_neg_pow n 1 ltac:(lia)).
  - exact (xt_land_neg_pow n 4 ltac:(lia)).
Qed.

Lemma xt_mod_zero16 : forall B b, 0 <= b -> b < 16 -> 0 <= B -> b <= B -> Z.rem B 16 = 0 -> Z.rem (B - b) 16 = 0 -> b = 0.
Proof.
  intros B b H1 H2 H3 H4 H5 H6. rewrite Z.rem_mod_nonneg in H5 by lia. rewrite Z.rem_mod_nonneg in H6 by lia.
  pose proof (Z.div_mod B 16 ltac:(lia)) as D1. pose proof (Z.div_mod (B - b) 16 ltac:(lia)) as D2. rewrite H5 in D1. rewrite H6 in D2. lia.
Qed.

From XtLib Require Import XtRvvStride.
Lemma xt_last16_grp1 : forall g bw, 0 <= g -> 16 * g < bw -> 16 * (g + 1) <= xt_last16 1 bw.
Proof.
  intros g bw H1 H2. unfold xt_last16.
  pose proof (Z.div_mod (1 * bw + 15) 16 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (1 * bw + 15) 16 ltac:(lia)) as B. lia.
Qed.

From XtLibG8 Require Import XtX8Fp.
Ltac vc_sz ::= x8_unp; try (rewrite ?sizeof_ushort, ?sizeof_uchar, ?sizeof_uint, ?sizeof_double, ?sizeof_int64 in * ).

Lemma xt_ul_subl3 : forall a b c, unsigned_last_nbits (unsigned_last_nbits a 64 - b - c) 64 = unsigned_last_nbits (a - b - c) 64.
Proof. intros. unfold unsigned_last_nbits.
  replace (a mod 2 ^ 64 - b - c) with (a mod 2 ^ 64 - (b + c)) by lia. rewrite Zminus_mod_idemp_l. f_equal. lia. Qed.
Lemma xt_ul_subr3 : forall a b c, unsigned_last_nbits (a - unsigned_last_nbits b 64 - c) 64 = unsigned_last_nbits (a - b - c) 64.
Proof. intros. unfold unsigned_last_nbits.
  replace (a - b mod 2 ^ 64 - c) with ((a - c) - b mod 2 ^ 64) by lia. rewrite Zminus_mod_idemp_r. f_equal. lia. Qed.
Ltac vc_ulsub8 := repeat (rewrite xt_ul_subl in * || rewrite xt_ul_subr in * || rewrite xt_ul_subl3 in * || rewrite xt_ul_subr3 in *).

Lemma xt_rd16_eq : forall B, 0 <= B -> Z.rem B 16 = 0 -> xt_rd B 16 = B.
Proof.
  intros B H1 H2. rewrite Z.rem_mod_nonneg in H2 by lia. unfold xt_rd. rewrite H2. lia.
Qed.
Lemma xt_rd2_eq : forall B, 0 <= B -> Z.rem B 16 = 0 -> xt_rd B 2 = B.
Proof.
  intros B H1 H2. rewrite Z.rem_mod_nonneg in H2 by lia. unfold xt_rd.
  pose proof (Z.div_mod B 2 ltac:(lia)) as D. pose proof (Z.mod_pos_bound B 2 ltac:(lia)) as P. pose proof (Z.div_mod B 16 ltac:(lia)) as D2.
  rewrite H2 in D2. assert (B mod 2 = 0) by lia. lia.
Qed.

Lemma xt_ul_add4 : forall a b c d e, unsigned_last_nbits (unsigned_last_nbits a 64 + b + c + d + e) 64 = unsigned_last_nbits (a + b + c + d + e) 64.
Proof. intros. unfold unsigned_last_nbits. replace (a mod 2 ^ 64 + b + c + d + e) with (a mod 2 ^ 64 + (b + c + d + e)) by lia. rewrite Zplus_mod_idemp_l. f_equal. lia. Qed.
Ltac vc_ulin8 := repeat (rewrite xt_ul_addul in * || rewrite xt_ul_add1 in * || rewrite xt_ul_add2 in * || rewrite xt_ul_add3 in * || rewrite xt_ul_add4 in * || rewrite xt_ul_ul in *).
