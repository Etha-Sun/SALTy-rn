From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From Qs8Rsum Require Import Model.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Definition rs_rwide (L:list Z) (done:Z) (W:list Z) : Prop :=
 u32 (rs_sum W)=u32 (rs_prefix L done).
Definition rs_rnarrow (L:list Z) (start count it:Z) (A:list Z) : Prop :=
 rs_sum (map s16 A)=rs_sum (sublist start (start+count) L) /\
 Forall (fun a => -128*it<=s16 a<=127*it) A.
