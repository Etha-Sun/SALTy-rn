From Coq Require Import ZArith Lia.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Definition private_vf2 (a:Z) := Z.min a 8.
Definition private_vf4 (a:Z) := Z.min a 16.
Lemma min_vsl47 : forall n, 0<n -> vsl_ok n (fun a=>Z.min a n).
Proof.
 intros n Hn a Ha;unfold vsetvl_rel.
 destruct(Z_le_dec a n);[left;rewrite Z.min_l by lia;auto|].
 rewrite Z.min_r by lia.
 destruct(Z_lt_dec a (2*n));[right;left|right;right];repeat split;lia.
Qed.
Lemma private_vf2_ok : vsl_ok 8 private_vf2.
Proof. apply min_vsl47;lia. Qed.
Lemma private_vf4_ok : vsl_ok 16 private_vf4.
Proof. apply min_vsl47;lia. Qed.
Print Assumptions private_vf2_ok.
Print Assumptions private_vf4_ok.
