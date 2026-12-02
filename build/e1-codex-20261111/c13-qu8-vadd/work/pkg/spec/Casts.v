From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import IntLib.
From C13 Require Import Quantized.
Local Open Scope Z_scope.

Lemma c13_round_bounds : forall sh, 12<=sh<=30 -> 0<c13_round sh<=536870912.
Proof.
 intros sh H. unfold c13_round. split.
 - apply Z.pow_pos_nonneg; lia.
 - change (2^(sh-1)<=2^29). apply Z.pow_le_mono_r; lia.
Qed.

Lemma c13_shift_decoder : forall sh, 12<=sh<=30 ->
 signed_last_nbits (Z.shiftl 1 (sh-1)) 32=c13_round sh.
Proof.
 intros sh H. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mul_1_l.
 pose proof (c13_round_bounds sh H).
 unfold c13_round in *. apply signed_last_nbits_eq; [lia | ].
 change (-2147483648 <= 2^(sh-1) < 2147483648). lia.
Qed.

Lemma c13_bias_decoder : forall az bz ma mb,
 0<=az<=255 -> 0<=bz<=255 -> -2097152<=ma<=2097152 -> -2097152<=mb<=2097152 ->
 signed_last_nbits (unsigned_last_nbits (unsigned_last_nbits (-az) 32 * ma) 32 - bz*mb) 32 = -(az*ma+bz*mb).
Proof.
 intros az bz ma mb Haz Hbz Hma Hmb. unfold unsigned_last_nbits.
 rewrite Z.mul_mod_idemp_l by (compute; congruence).
 unfold signed_last_nbits at 1.
 rewrite Zminus_mod_idemp_l by (compute; congruence).
 fold (signed_last_nbits (-az*ma-bz*mb) 32).
 replace (-az*ma-bz*mb) with (-(az*ma+bz*mb)) by ring.
 apply signed_last_nbits_eq; [lia | ].
 change (-2147483648 <= -(az*ma+bz*mb) < 2147483648). nia.
Qed.

Lemma c13_bias_decoder_casts : forall az bz ma mb,
 0<=az<=255 -> 0<=bz<=255 -> -2097152<=ma<=2097152 -> -2097152<=mb<=2097152 ->
 signed_last_nbits
   (unsigned_last_nbits (unsigned_last_nbits (-az) 32 * unsigned_last_nbits ma 32) 32
    - unsigned_last_nbits (bz * unsigned_last_nbits mb 32) 32) 32
 = -(az*ma+bz*mb).
Proof.
 intros az bz ma mb Haz Hbz Hma Hmb.
 unfold unsigned_last_nbits.
 rewrite !Z.mul_mod_idemp_r by (compute; congruence).
 unfold signed_last_nbits at 1.
 rewrite !Zminus_mod_idemp_r by (compute; congruence).
 change (signed_last_nbits
   (unsigned_last_nbits (unsigned_last_nbits (-az) 32 * ma) 32-bz*mb) 32
   = -(az*ma+bz*mb)).
 apply c13_bias_decoder; assumption.
Qed.

Print Assumptions c13_round_bounds.
Print Assumptions c13_shift_decoder.
Print Assumptions c13_bias_decoder.
Print Assumptions c13_bias_decoder_casts.
