From Coq Require Import ZArith List Lia.
From Qs8Rdsum Require Import MemoryModel.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.
Definition e1_row_address (base stride row col:Z) := base+row*stride+col.
Fixpoint e1_sum_rows (M:RDMap)(base stride col:Z)(n:nat):Z :=
 match n with O=>0 | S k=>e1_sum_rows M base stride col k+rd_get M(e1_row_address base stride (Z.of_nat k) col) end.
Definition e1_results (M:RDMap)(base rows channels stride:Z)(init:list Z) :=
 map (fun j=>Znth (Z.of_nat j) init 0 + e1_sum_rows M base stride (Z.of_nat j) (Z.to_nat rows)) (seq 0 (Z.to_nat channels)).
Definition e1_inputs(M:RDMap)(base rows channels stride:Z):Prop :=
 forall r c:Z, 0<=r<rows -> 0<=c<channels+7 -> rd_present M(e1_row_address base stride r c).
Definition e1_zero(M:RDMap)(zero rows channels:Z):Prop :=
 rows mod 7=0 \/ (0<zero /\ rd_window M zero (Z.max 8 (Z.min 32 channels)) /\
 forall i:Z,0<=i<Z.max 8 (Z.min 32 channels) -> rd_get M(zero+i)=0).
Definition e1_C005(rows:Z)(init:list Z):Prop :=
 rows<=16777216 /\ Forall (fun z=> -2147483648<=z-128*rows /\ z+127*rows<=2147483647) init.
Lemma e1_results_length : forall M base rows channels stride init,0<=channels ->
 Zlength(e1_results M base rows channels stride init)=channels.
Proof. intros;unfold e1_results;rewrite Zlength_correct,length_map,length_seq,Z2Nat.id by lia;reflexivity. Qed.
Print Assumptions e1_results_length.
