From Coq Require Import ZArith.
Local Open Scope Z_scope.
Definition n_min (a b:Z):Z := Z.min a b.
Definition n_doz (a b:Z):Z := Z.max (a-b) 0.
