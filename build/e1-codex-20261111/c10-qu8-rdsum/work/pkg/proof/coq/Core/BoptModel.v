From Coq Require Import ZArith List.
From AUXLib Require Import ListLib.
From Qu8Rdsum Require Export ProgramModel ArrayWindow.
Local Open Scope Z_scope.
Definition b_u64 (x:Z):Z := x mod 18446744073709551616.
Definition b_reg32 (M:RDMap)(base stride col done vl:Z):list Z :=
 map (fun j => rs_u32 (rd_column M base done stride (col + Z.of_nat j))) (seq 0 (Z.to_nat vl)).
Definition b_reg16 (M:RDMap)(base stride col start done vl:Z):list Z :=
 map (fun j => rs_u16 (rd_column M (base + start*stride) done stride (col+Z.of_nat j))) (seq 0 (Z.to_nat vl)).
Definition b_partial (M:RDMap)(base rows channels stride done:Z)(Init:list Z):list Z :=
 firstn (Z.to_nat done) (rd_results M base rows channels stride Init) ++ skipn (Z.to_nat done) Init.
Definition b_gate (r k ptr expected:Z):Prop := r<=k \/ ptr=expected.
