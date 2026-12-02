From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Require Export KernelNeonInteger.
Require Import VektoRvv.RvvModel NeonLib.NeonLib IntegerBridge.
Local Open Scope Z_scope.
Lemma mask_high_byte_range : forall b,0<=Z.land b 240<256.
Proof.
 intro b.
 assert(HM:Z.land b 240 mod 256=Z.land b 240).
 { change (Z.land b 240 mod 2^8=Z.land b 240).
   rewrite <-(Z.land_ones (Z.land b 240) 8 ltac:(lia)).
   change (Z.land (Z.land b 240) 255=Z.land b 240).
   rewrite <-Z.land_assoc;reflexivity. }
 pose proof(Z.mod_pos_bound (Z.land b 240) 256 ltac:(lia));rewrite HM in *;assumption.
Qed.
Lemma neon_mac_any_range : forall a b x,0<=nl_mlal_s16 a b x<4294967296.
Proof. intros;unfold nl_mlal_s16,w32;apply Z.mod_pos_bound;lia. Qed.
Lemma neon_low_mac : forall acc packed act,
 0<=acc<4294967296 ->
 nl_mlal_s16 acc (nl_movl_s8(nl_shl8 (u8 packed) 4)) (nl_movl_s8(u8 act))=
 rv_wadd32_16 acc (rv_wmul8_16 (rv_sll8 (u8 packed) 4) (u8 act)).
Proof.
 intros;rewrite both_unpack_low.
 apply neon_mac_is_rvv_widening;try assumption;try apply u8_range.
Qed.
Lemma neon_high_mac : forall acc packed act,
 0<=acc<4294967296 ->
 nl_mlal_s16 acc (nl_movl_s8(nl_and (u8 packed) 240)) (nl_movl_s8(u8 act))=
 rv_wadd32_16 acc (rv_wmul8_16 (rv_and8 (u8 packed) (-16)) (u8 act)).
Proof.
 intros;unfold nl_and;rewrite both_unpack_high.
 apply neon_mac_is_rvv_widening;try assumption;try apply u8_range.
 change (0<=Z.land (u8 packed) 240<256);apply mask_high_byte_range.
Qed.
Lemma acc_one_step : forall d p zp lane A,
 0<=d ->acc_prefix (d+1) p zp lane A=
 rv_wadd32_16 (acc_prefix d p zp lane A)
 (rv_wmul8_16 (byte_weight p d lane) (u8(Znth d A 0))).
Proof.
 intros;unfold acc_prefix.
 replace (Z.to_nat(d+1)) with (S(Z.to_nat d)) by lia.
 cbn [acc_nat];rewrite Z2Nat.id by lia;reflexivity.
Qed.
Lemma even_base_pair_index : forall d n lane,
 d mod 2=0 ->16*((d+n)/2)+lane=8*d+16*(n/2)+lane.
Proof.
 intros;pose proof(Z.div_mod d 2 ltac:(lia));rewrite H in *.
 replace (d+n) with (n+(d/2)*2) by lia.
 rewrite Z.div_add by lia;nia.
Qed.
Print Assumptions mask_high_byte_range.
Print Assumptions neon_low_mac.
Print Assumptions neon_high_mac.
Print Assumptions acc_one_step.
Print Assumptions even_base_pair_index.
