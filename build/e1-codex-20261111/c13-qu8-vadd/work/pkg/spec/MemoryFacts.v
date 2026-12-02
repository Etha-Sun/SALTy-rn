From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From compcert.lib Require Import Integers.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Definition c13_bytes (L:list Z) := Forall (fun x=>0<=x<=255) L.

Lemma uchar_rec_values : forall l x lo hi,
 store_array_rec StoreUCharAsElement.storeA x lo hi l |--
 “ Forall (fun v => 0<=v<=255) l ”.
Proof.
 induction l as [|a l IH]; intros x lo hi.
 - cbn [store_array_rec]. entailer!.
 - cbn [store_array_rec]. prop_apply (IH x (lo+1) hi). Intros.
   unfold StoreUCharAsElement.storeA. prop_apply store_uchar_range. Intros.
   entailer!; (constructor; [change (0<=a<=255) in *; lia | assumption]).
Qed.
Lemma uchar_full_values : forall p n l,
 UCharArray.full p n l |-- “ Forall (fun v => 0<=v<=255) l ”.
Proof. intros. unfold UCharArray.full,store_array. apply uchar_rec_values. Qed.
Print Assumptions uchar_full_values.
