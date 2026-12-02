From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Model Require Import BorrowWindow.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Definition signed_bytes (L:list Z) := map (fun v=>signed_last_nbits v 8) L.
Lemma byte_undef_view : forall p n,
 CharArray.undef_full p n = UCharArray.undef_full p n.
Proof. reflexivity. Qed.
Lemma uchar_full_cons : forall p n a l,
 UCharArray.full p (1+n) (a::l) --||--
 p # UChar |-> a ** UCharArray.full (p+1) n l.
Proof.
 intros. rewrite UCharArray.full_unfold, UCharArray.seg_0_shift.
 unfold StoreUCharAsElement.storeA, StoreUCharAsElement.sizeA.
 rewrite sizeof_uchar.
 replace (p+0*1) with p by lia.
 replace (p+1*1) with (p+1) by lia.
 replace (1+n-1) with n by lia.
 unfold UCharArray.seg, UCharArray.full, store_array. reflexivity.
Qed.
Lemma unsigned_signed_bytes : forall L p,
 UCharArray.full p (Zlength L) L |-- CharArray.full p (Zlength L) (signed_bytes L).
Proof.
 intro L. induction L as [|a L IH]; intro p.
 - simpl. unfold signed_bytes. simpl. rewrite UCharArray.full_empty,CharArray.full_empty. entailer!.
 - replace (Zlength (a::L)) with (1+Zlength L) by (rewrite Zlength_cons; lia).
   unfold signed_bytes at 1. simpl map.
   rewrite uchar_full_cons, char_full_cons.
   sep_apply (store_uchar_cast p a).
   sep_apply (IH (p+1)). unfold signed_bytes. cancel.
Qed.
Lemma unsigned_signed_array : forall L p n,
 UCharArray.full p n L |-- CharArray.full p n (signed_bytes L).
Proof.
 intros L p n. prop_apply (UCharArray.full_Zlength p n L). Intros. replace n with (Zlength L) by assumption. apply unsigned_signed_bytes.
Qed.
Print Assumptions byte_undef_view.
Print Assumptions unsigned_signed_array.
