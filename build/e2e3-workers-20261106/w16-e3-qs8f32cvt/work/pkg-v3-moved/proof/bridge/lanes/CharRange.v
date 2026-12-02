(* The elements of a CharArray are int8 values: the range constraint of store_char, lifted to the array predicate. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma char_full_range_p : forall x m l i, 0 <= i < m ->
  CharArray.full x m l |-- “ -128 <= Znth i l 0 /\ Znth i l 0 <= 127 ”.
Proof.
  intros x m l i Hi.
  sep_apply (CharArray.full_split_to_missing_i x i m l 0).
  - prop_apply (store_char_range (x + i * sizeof(CHAR)) (Znth i l 0)).
    Intros_p Hr.
    unfold Byte.min_signed, Byte.max_signed, Byte.half_modulus, Byte.modulus in Hr.
    simpl in Hr.
    unfold derivable1, coq_prop. intros s _.
    cbv [Byte.wordsize Byte.zwordsize] in Hr. simpl in Hr. lia.
  - lia.
Qed.

Lemma char_full_range : forall x m l,
  CharArray.full x m l |-- “ forall i, 0 <= i < m -> -128 <= Znth i l 0 /\ Znth i l 0 <= 127 ”.
Proof.
  intros x m l.
  unfold derivable1, coq_prop. intros s Hs i Hi.
  exact (char_full_range_p x m l i Hi s Hs).
Qed.
