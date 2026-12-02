From Coq Require Import ZArith Lia.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
(* The NEON body never calls vf. These witnesses instantiate its unused
   internal ghost functions without constraining the public RVV vf parameters. *)
Definition canonical_vl8 (a:Z) := Z.min a 8.
Definition canonical_vl16 (a:Z) := Z.min a 16.
Lemma canonical_vsl_ok : forall N,0<N -> vsl_ok N (fun a=>Z.min a N).
Proof.
 unfold vsl_ok,vsetvl_rel;intros N HN a HA.
 destruct(Z_le_gt_dec a N).
 - left;rewrite Z.min_l by lia;auto.
 - rewrite Z.min_r by lia;right;destruct(Z_lt_ge_dec a (2*N)).
   + left;repeat split;lia.
   + right;split;lia.
Qed.
Lemma canonical_vsl8 : vsl_ok 8 canonical_vl8.
Proof. apply canonical_vsl_ok;lia. Qed.
Lemma canonical_vsl16 : vsl_ok 16 canonical_vl16.
Proof. apply canonical_vsl_ok;lia. Qed.
Set Printing All.
Print Assumptions canonical_vsl_ok.
Print Assumptions canonical_vsl8.
Print Assumptions canonical_vsl16.
