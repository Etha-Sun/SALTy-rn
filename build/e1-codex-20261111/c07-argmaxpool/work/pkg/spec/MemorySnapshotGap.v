(* The concrete QCP undefined-byte assertion does not retain a previous value.
   This uses the memory model itself; it is not an intrinsic contract. *)
From Coq Require Import ZArith.
From SimpleC.SL Require Import Mem SeparationLogic.
Open Scope Z_scope.
Lemma undefined_byte_allows_noninitialized : forall p,
  CRules64.mstore_noninit p (single_Noninit_mem p).
Proof. intro p; unfold CRules64.mstore_noninit; left; reflexivity. Qed.
Theorem undefined_byte_cannot_restore_snapshot :
  ~ (forall p v st, CRules64.mstore_noninit p st -> CRules64.mstore p v st).
Proof.
  intro H. destruct (H 16 0 (single_Noninit_mem 16)
    (undefined_byte_allows_noninitialized 16)) as [b [_ E]].
  pose proof (f_equal (fun m : mem => m 16) E) as F.
  unfold single_Noninit_mem, single_byte_mem in F.
  rewrite addr_eqb_refl in F. discriminate F.
Qed.
Print Assumptions undefined_byte_allows_noninitialized.
Print Assumptions undefined_byte_cannot_restore_snapshot.
