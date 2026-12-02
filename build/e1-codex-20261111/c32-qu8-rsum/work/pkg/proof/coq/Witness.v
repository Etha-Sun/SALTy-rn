From Coq Require Import ZArith Lia.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Theorem admissible_vf_exists : forall N,0<N -> exists vf,vsl_ok N vf.
Proof. intros N HN;exists (fun a=>Z.min a N);apply vsl0_positive,vsl0_nonempty;assumption. Qed.
Print Assumptions admissible_vf_exists.
