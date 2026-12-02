(* Concrete QCP byte-state evidence: storage ownership is not initialization.
   This is not a new intrinsic contract or a C-to-model theorem. *)
From Coq Require Import ZArith.
From SimpleC.SL Require Import Mem.
Open Scope Z_scope.
Lemma noninit_storage_has_permission : forall p,
  single_Noninit_mem p p <> Noperm.
Proof. intros p; unfold single_Noninit_mem; rewrite addr_eqb_refl; discriminate. Qed.
Lemma noninit_storage_has_no_initialized_value : forall p b,
  single_Noninit_mem p p <> value b.
Proof. intros p b; unfold single_Noninit_mem; rewrite addr_eqb_refl; discriminate. Qed.
Theorem allocated_storage_does_not_imply_initialized_value :
  ~ (forall (m : mem) p, m p <> Noperm -> exists b, m p = value b).
Proof.
  intros H.
  destruct (H (single_Noninit_mem 16) 16 (noninit_storage_has_permission 16)) as [b Hb].
  exact (noninit_storage_has_no_initialized_value 16 b Hb).
Qed.
Print Assumptions noninit_storage_has_permission.
Print Assumptions noninit_storage_has_no_initialized_value.
Print Assumptions allocated_storage_does_not_imply_initialized_value.
