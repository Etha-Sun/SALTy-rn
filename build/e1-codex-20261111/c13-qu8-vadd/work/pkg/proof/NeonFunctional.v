From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From C13 Require Import Quantized Casts LaneBridge ScalarBridge ListBridge.
Local Open Scope Z_scope.

Lemma c13_shift_low_byte : forall sh, 12<=sh<=30 ->
 N.s8 (N.w8 (N.w32 (-sh))) = -sh.
Proof.
 intros sh H.
 assert (E32:N.w32 (-sh)=4294967296-sh).
 { unfold N.w32. replace (-sh) with ((4294967296-sh)+(-1)*4294967296) by ring.
   rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
 rewrite E32.
 assert (E8:N.w8 (4294967296-sh)=256-sh).
 { unfold N.w8. replace (4294967296-sh) with ((256-sh)+16777215*256) by ring.
   rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
 rewrite E8. unfold N.s8.
 assert (256-sh <? 128 = false) as E by (apply Z.ltb_ge; lia).
 rewrite E. lia.
Qed.

Lemma c13_rounded_quotient_bound : forall x sh,
 -2147483648<=x<2147483648 -> 0<=sh ->
 -2147483648<=x/2^sh<2147483648.
Proof.
 intros x sh Hx Hs. assert (0<2^sh) by (apply Z.pow_pos_nonneg; lia).
 split.
 - apply Z.div_le_lower_bound; nia.
 - apply Z.div_lt_upper_bound; nia.
Qed.

Lemma c13_neon_rshl : forall acc sh,
 -1069547520<=acc<=1069547520 -> 12<=sh<=30 ->
 N.s32 (N.nl_rshl32 (N.w32 acc) (N.w32 (-sh))) =
 (acc+c13_round sh)/2^sh.
Proof.
 intros acc sh Ha Hs. unfold N.nl_rshl32.
 rewrite c13_shift_low_byte by lia.
 assert (0<=? -sh=false) as E by (apply Z.leb_gt; lia).
 rewrite E. rewrite (NF.s32_w32 acc) by lia.
 replace (- -sh) with sh by ring.
 replace (- -sh-1) with (sh-1) by ring.
 rewrite Z.shiftr_div_pow2 by lia. fold (c13_round sh).
 apply NF.s32_w32. apply c13_rounded_quotient_bound; [|lia].
 pose proof (c13_round_bounds sh Hs). lia.
Qed.

Lemma c13_neon_finish : forall acc sh oz,
 -1069547520<=acc<=1069547520 -> 12<=sh<=30 -> 0<=oz<=255 ->
 N.sat 0 255 (N.s16 (N.nl_qadd_s16
   (N.nl_qmovn_s32 (N.nl_rshl32 (N.w32 acc) (N.w32 (-sh)))) (N.w16 oz)))
 =R.clampZ 0 255 ((acc+c13_round sh)/2^sh+oz).
Proof.
 intros acc sh oz Ha Hs Ho. unfold N.nl_qadd_s16,N.nl_qmovn_s32.
 rewrite c13_neon_rshl by lia.
 rewrite (NF.s16_w16 oz) by lia.
 rewrite !NF.s16_w16 by (unfold N.sat; lia).
 unfold N.sat,R.clampZ. lia.
Qed.

Lemma c13_neon_madd_mod : forall x y z,
 N.w32 (N.w32 x+N.w32 y*z)=N.w32(x+y*z).
Proof.
 intros. unfold N.w32. rewrite Z.add_mod_idemp_l by lia.
 rewrite Z.add_mod by lia. rewrite Z.mul_mod_idemp_l by lia.
 rewrite <- Z.add_mod by lia. reflexivity.
Qed.
Lemma c13_neon_mul_mod : forall x y, N.w32(N.w32 x*y)=N.w32(x*y).
Proof. intros. unfold N.w32. apply Z.mul_mod_idemp_l. lia. Qed.
Lemma c13_neon_w16_idem : forall x, N.w16(N.w16 x)=N.w16 x.
Proof. intros. unfold N.w16. apply Z.mod_mod. lia. Qed.
Lemma c13_neon_acc : forall a b az bz ma mb,
 0<=a<=255 -> 0<=b<=255 -> 0<=az<=255 -> 0<=bz<=255 ->
 -2097152<=ma<=2097152 -> -2097152<=mb<=2097152 ->
 N.nl_mla32
   (N.nl_mul32 (N.nl_movl_s16 (N.w16 (N.w16 (a-az)))) (N.w32 ma))
   (N.nl_movl_s16 (N.w16 (N.w16 (b-bz)))) (N.w32 mb)
 =N.w32 ((a-az)*ma+(b-bz)*mb).
Proof.
 intros a b az bz ma mb Ha Hb Haz Hbz Hma Hmb.
 unfold N.nl_mla32,N.nl_mul32,N.nl_movl_s16.
 rewrite !c13_neon_w16_idem.
 rewrite (NF.s16_w16 (a-az)) by lia.
 rewrite (NF.s16_w16 (b-bz)) by lia.
 unfold N.w32. rewrite Z.add_mod_idemp_l by lia.
 rewrite Z.add_mod by lia.
 rewrite !Z.mul_mod_idemp_l, !Z.mul_mod_idemp_r by lia.
 rewrite <- Z.add_mod by lia. reflexivity.
Qed.

Print Assumptions c13_shift_low_byte.
Print Assumptions c13_rounded_quotient_bound.
Print Assumptions c13_neon_rshl.
Print Assumptions c13_neon_finish.
Print Assumptions c13_neon_madd_mod.
Print Assumptions c13_neon_mul_mod.
Print Assumptions c13_neon_w16_idem.
Print Assumptions c13_neon_acc.
