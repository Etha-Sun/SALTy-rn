From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Require Import C03Msg40Reads.ArrayReads.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma read_open_at : forall p addr i n L, addr=p+4*i ->0<=i<n ->
 FloatArray.full p n L |--
 addr#Float |->(Znth i L fp32_zero) ** FloatArray.missing_i p i 0 n L.
Proof. intros;subst addr;apply read_open;assumption. Qed.
Lemma read_close_at : forall p addr i n L, addr=p+4*i ->0<=i<n ->
 addr#Float |->(Znth i L fp32_zero) ** FloatArray.missing_i p i 0 n L |--
 FloatArray.full p n L.
Proof. intros;subst addr;apply read_close;assumption. Qed.
Print Assumptions read_open_at.
Print Assumptions read_close_at.
