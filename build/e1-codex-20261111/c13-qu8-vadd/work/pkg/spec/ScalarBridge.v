From Coq Require Import ZArith Lia.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From C13 Require Import Quantized LaneBridge Casts.
Local Open Scope Z_scope.

Lemma c13_s16_u16 : forall x, -32768<=x<32768 -> R.s16 (R.u16 x)=x.
Proof.
 intros x H. rewrite signed16_reading_agrees.
 - change (N.s16 (N.w16 x)=x). apply NF.s16_w16; lia.
 - unfold R.u16. apply Z.mod_pos_bound; lia.
Qed.
Lemma c13_s32_u32 : forall x, -2147483648<=x<2147483648 -> R.s32 (R.u32 x)=x.
Proof.
 intros x H. rewrite signed32_reading_agrees.
 - change (N.s32 (N.w32 x)=x). apply NF.s32_w32; lia.
 - unfold R.u32. apply Z.mod_pos_bound; lia.
Qed.
Lemma c13_rdn : forall x sh, 12<=sh<=30 -> R.rv_round x (sh mod 32) 2=x/2^sh.
Proof.
 intros x sh H. rewrite Z.mod_small by lia. unfold R.rv_round.
 assert (sh =? 0 = false) as E by (apply Z.eqb_neq; lia).
 rewrite E. reflexivity.
Qed.

(* The exact signed-saturation and unsigned-narrowing composition used by
   Bopt_fixed. Its premises cover the scalar-init rectangle, not test samples. *)
Lemma c13_rvv_finish : forall acc sh oz,
 -2147483648<=acc<2147483648 -> 12<=sh<=30 -> 0<=oz<=255 ->
 R.rv_clipu16_8
   (R.u16 (Z.max
     (R.s16 (R.u16 (R.clampZ (-32768) 32767
       (R.s16 (R.rv_clip32_16 (R.u32 acc) sh 2) + R.s16 oz)))) 0)) 0 2
 = R.clampZ 0 255 (acc / 2^sh + oz).
Proof.
 intros acc sh oz Ha Hs Ho.
 unfold R.rv_clip32_16. rewrite c13_s32_u32 by lia.
 rewrite c13_rdn by lia.
 rewrite (c13_s16_u16 (R.clampZ (-32768) 32767 (acc/2^sh)))
   by (unfold R.clampZ; lia).
 assert (R.s16 oz=oz) as E.
 { unfold R.s16. rewrite Z.mod_small by lia.
   assert (oz <? 32768 = true) as Hlt by (apply Z.ltb_lt; lia).
   rewrite Hlt. reflexivity. }
 rewrite E. rewrite c13_s16_u16 by (unfold R.clampZ; lia).
 unfold R.rv_clipu16_8.
 change (R.u8 (R.clampZ 0 255
   (R.u16 (R.u16 (Z.max (R.clampZ (-32768) 32767
     (R.clampZ (-32768) 32767 (acc/2^sh)+oz)) 0))))
   =R.clampZ 0 255 (acc/2^sh+oz)).
 unfold R.u16. rewrite Z.mod_mod by lia.
 rewrite Z.mod_small by (unfold R.clampZ; lia).
 unfold R.u8. rewrite Z.mod_small by (unfold R.clampZ; lia).
 unfold R.clampZ. lia.
Qed.

Lemma c13_acc_round_bound : forall a b az bz ma mb sh,
 0<=a<=255 -> 0<=b<=255 -> 0<=az<=255 -> 0<=bz<=255 ->
 -2097152<=ma<=2097152 -> -2097152<=mb<=2097152 -> 12<=sh<=30 ->
 -2147483648 <= (a-az)*ma+(b-bz)*mb+c13_round sh < 2147483648.
Proof.
 intros. pose proof (c13_acc_bound a b az bz ma mb ltac:(lia) ltac:(lia)
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 pose proof (c13_round_bounds sh ltac:(lia)). lia.
Qed.

Print Assumptions c13_s16_u16.
Print Assumptions c13_s32_u32.
Print Assumptions c13_rdn.
Print Assumptions c13_rvv_finish.
Print Assumptions c13_acc_round_bound.
