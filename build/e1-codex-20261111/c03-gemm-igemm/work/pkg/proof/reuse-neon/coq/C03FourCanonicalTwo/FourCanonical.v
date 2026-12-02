From Coq Require Import ZArith.
From AUXLib Require Import ListLib.
Ltac canonical_mul_four := repeat multimatch goal with
 | |-context[Z.mul (Znth ?i ?xs ?d) 4] => rewrite (Z.mul_comm (Znth i xs d) 4)
 end.
