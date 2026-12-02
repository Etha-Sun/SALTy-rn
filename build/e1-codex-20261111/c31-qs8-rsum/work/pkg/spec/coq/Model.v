From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib.
Import ListNotations.
Local Open Scope Z_scope.
Definition rs_sum (L:list Z) : Z := fold_right Z.add 0 L.
Definition rs_prefix (L:list Z) (n:Z) : Z := rs_sum (sublist 0 n L).
Definition rs_c004 (n init:Z) : Prop :=
 0<n /\ n<=16777216 /\ -2147483648<=init-128*n /\ init+127*n<=2147483647.
Definition rs_wide (L:list Z) (n:Z) (W:list Z) : Prop :=
 Zlength W=4 /\ w32 (rs_sum W)=w32 (rs_prefix L n).
Definition rs_narrow (L:list Z) (start len:Z) (A:list Z) : Prop :=
 Zlength A=8 /\ rs_sum (map s16 A)=rs_sum (sublist start (start+len) L) /\
 Forall (fun a => -16*len<=s16 a<=127*(len/8)) A /\
 Forall (fun a => 0<=a<65536) A.
Definition rs_mask : list Z := repeat 1 16 ++ repeat 0 16.
