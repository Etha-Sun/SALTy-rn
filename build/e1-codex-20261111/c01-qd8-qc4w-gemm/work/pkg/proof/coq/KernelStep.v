From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Require Export VectorModel.
Local Open Scope Z_scope.
Lemma acc_two_step : forall k p zp lane A,
 0<=k ->
 acc_prefix (k+2) p zp lane A =
 VektoRvv.RvvModel.rv_wadd32_16
 (VektoRvv.RvvModel.rv_wadd32_16 (acc_prefix k p zp lane A)
  (VektoRvv.RvvModel.rv_wmul8_16 (byte_weight p k lane)
    (VektoRvv.RvvModel.u8 (Znth k A 0))))
 (VektoRvv.RvvModel.rv_wmul8_16 (byte_weight p (k+1) lane)
    (VektoRvv.RvvModel.u8 (Znth (k+1) A 0))).
Proof.
 intros;unfold acc_prefix.
 replace (Z.to_nat(k+2)) with (S(S(Z.to_nat k))) by lia.
 cbn [acc_nat]. rewrite Nat2Z.inj_succ,Z2Nat.id by lia.
 replace (Z.succ k) with (k+1) by lia;reflexivity.
Qed.
Lemma loaded_pair_current : forall kc k,
 0<=k<kc ->kc mod 2=0 ->k mod 2=0 ->
 loaded_pair kc k=k/2.
Proof.
 intros kc k Hk Hkc He.
 unfold loaded_pair.
 pose proof (Z.div_mod kc 2 ltac:(lia)).
 pose proof (Z.div_mod k 2 ltac:(lia)).
 apply Z.min_l. apply Z.div_le_mono;lia.
Qed.
Print Assumptions acc_two_step.
Print Assumptions loaded_pair_current.
