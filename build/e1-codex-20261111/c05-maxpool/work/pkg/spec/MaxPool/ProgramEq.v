From Coq Require Import ZArith FunctionalExtensionality.
From MaxPool Require Export TraceLookup.
Local Open Scope Z_scope.

Lemma mp_run_writes_idempotent : forall xs old,
  mp_run_writes (mp_run_writes old xs) xs=mp_run_writes old xs.
Proof.
  intros xs old;apply functional_extensionality;intro p.
  repeat rewrite mp_run_lookup;destruct (mp_trace_lookup xs p);reflexivity.
Qed.

Lemma mp_complete_idempotent : forall F PT old pixels K channels table offset stride inc output outinc lo hi,
  mp_complete F PT (mp_complete F PT old pixels K channels table offset stride inc output outinc lo hi)
    pixels K channels table offset stride inc output outinc lo hi=
  mp_complete F PT old pixels K channels table offset stride inc output outinc lo hi.
Proof. intros;repeat rewrite mp_complete_as_trace;apply mp_run_writes_idempotent. Qed.

Print Assumptions mp_run_writes_idempotent.
Print Assumptions mp_complete_idempotent.
