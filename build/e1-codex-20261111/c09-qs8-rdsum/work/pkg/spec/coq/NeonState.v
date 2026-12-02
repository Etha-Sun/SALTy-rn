From Coq Require Import ZArith List.
From Qs8Rdsum Require Export RvvState.
Local Open Scope Z_scope.
Definition e1_min252(r:Z):Z := Z.min r 252.
Definition e1_ceil252(r:Z):Z := r/252+(if r mod 252 =? 0 then 0 else 1).
Definition e1_done(r cb:Z):Z := Z.min(e1_min252 r)(e1_min252 r-cb).
Definition e1_u64(x:Z):Z := unsigned_last_nbits x 64.
Definition e1_ptr_gate(live p expected:Z):Prop := live<=0 \/ p=expected.
Definition e1_inner_gate(r cb p expected:Z):Prop := (r<=252 /\ cb<=0) \/ p=expected.
Definition e1_progress(rows r:Z):Prop := r=0 \/ (rows-r) mod 252=0.
Definition e1_selected(cb j p expected zero:Z):Prop :=
 (j<cb /\ p=expected) \/ (cb<=j /\ p=zero).
