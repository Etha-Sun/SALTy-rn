From Coq Require Import ZArith Lia.
From AUXLib Require Import ListLib.
From FloatIndirect Require Import InputMapping.
Local Open Scope Z_scope.
Lemma mapping_entry_positive K z off es refs blocks j:
 input_mapping K z off es refs blocks ->0<=j<Zlength refs ->0<Znth j es 0.
Proof.
 intros [_ HM] Hj;specialize(HM j Hj).
 destruct HM as[HD _];unfold select_domain in HD;lia.
Qed.
