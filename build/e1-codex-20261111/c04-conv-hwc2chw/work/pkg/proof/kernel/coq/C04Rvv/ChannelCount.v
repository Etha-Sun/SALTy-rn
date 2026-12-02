(* The original weights footprint bounds the original size_t channel count. *)
From Coq Require Import ZArith Lia.
From C04Spec Require Import Model.
Local Open Scope Z_scope.
Lemma original_channel_count : forall F input zero weights params h n top start finish cn,
 input_domain F input zero weights params h n top start finish cn ->0<=cn<2^64.
Proof.
 intros F input zero weights params h n top start finish cn HD.
 unfold input_domain in HD.
 destruct HD as[HH[HN[HC[HT[HS[HY[HI[HZ[HW HP]]]]]]]]].
 unfold footprint in HW;destruct HW as[HB[HCnt HLimit]].
 pose proof(Z.div_mod(cn+3)4 ltac:(lia))as HE.
 pose proof(Z.mod_pos_bound(cn+3)4 ltac:(lia))as HM.
 split;lia.
Qed.
Print Assumptions original_channel_count.
