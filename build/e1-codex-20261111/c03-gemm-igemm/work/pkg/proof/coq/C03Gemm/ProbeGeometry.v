(* Fold non-linear address capacities during QCP matching. This is only a
   transparent abbreviation of the existing memory-stage precondition. *)
From Coq Require Import ZArith.
From C03Gemm Require Import RowsHeap.
Local Open Scope Z_scope.
Definition probe_geometry (mr n kc sa sc ba bw bc bp:Z) : Prop :=
 sa>=kc /\ sa mod 4=0 /\ sc>=4*n /\ sc mod 4=0 /\
 0<ba /\ 0<bw /\ 0<bc /\ 0<bp /\
 ba+(mr-1)*sa+kc<=18446744073709551615 /\
 bc+(mr-1)*sc+4*n<=18446744073709551615 /\
 bw+32*((n+7)/8)*(kc/4+1)<=18446744073709551615.
