From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qlr Require Import Model.
Import Snaive_C_Rules64.
Import ListNotations.
Local Open Scope Z_scope. Local Open Scope sac.

Lemma uchar_rec_to_char : forall L p lo hi,
  store_array_rec StoreUCharAsElement.storeA p lo hi L |--
  store_array_rec StoreCharAsElement.storeA p lo hi (qlr_signedbytes L).
Proof.
  intros L. induction L as [|a L IH]; intros p lo hi.
  - simpl. entailer!.
  - change ((p+lo*sizeof(UCHAR)) # UChar |-> a **
       store_array_rec StoreUCharAsElement.storeA p (lo+1) hi L |--
       (p+lo*sizeof(CHAR)) # Char |-> signed_last_nbits a 8 **
       store_array_rec StoreCharAsElement.storeA p (lo+1) hi (qlr_signedbytes L)).
    sep_apply (store_uchar_cast (p+lo*sizeof(UCHAR)) a).
    sep_apply (IH p (lo+1) hi). entailer!.
Qed.

Lemma uchar_full_to_char : forall p n L,
  UCharArray.full p n L |-- CharArray.full p n (qlr_signedbytes L).
Proof. intros. apply uchar_rec_to_char. Qed.

Lemma qlr_values_zero : forall z pm nm o A,
  qlr_values 0 z pm nm o A = [].
Proof. reflexivity. Qed.

Lemma qlr_bits_zero : forall z pm nm o A,
  qlr_bits 0 z pm nm o A = [].
Proof. reflexivity. Qed.

Print Assumptions uchar_full_to_char.

Lemma char_rec_range : forall L p lo hi,
  store_array_rec StoreCharAsElement.storeA p lo hi L |--
  “ qlr_byte_list L ”.
Proof.
  intros L. induction L as [|a L IH]; intros p lo hi.
  - unfold qlr_byte_list. simpl. entailer!.
  - change ((p+lo*sizeof(CHAR)) # Char |-> a **
       store_array_rec StoreCharAsElement.storeA p (lo+1) hi L |--
       “ qlr_byte_list(a::L) ”).
    prop_apply (store_char_range (p+lo*sizeof(CHAR)) a).
    prop_apply (IH p (lo+1) hi).
    unfold qlr_byte_list. entailer!; constructor; auto; try lia.
Qed.

(* Therefore this pure type fact in the public contract excludes no state
   already admitted by CharArray.full. *)
Lemma char_full_range : forall p n L,
  CharArray.full p n L |-- “ qlr_byte_list L ”.
Proof. intros. apply char_rec_range. Qed.

Print Assumptions char_full_range.

From Coq Require Import String.
Local Open Scope string_scope.
Lemma local_alias_addr : forall (n ty f : string),
  eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (eval_addr_expr (RE_addr_of (LE_var n))) (FET_alias ty)) f)) =
  eval_addr_expr (RE_addr_of (LE_arrow_field (RE_addr_of (LE_var n)) f)).
Proof. intros n ty f. csimpl. reflexivity. Qed.
Print Assumptions local_alias_addr.

Lemma char_undef_uchar : forall p n,
 CharArray.undef_full p n |-- UCharArray.undef_full p n.
Proof. intros. entailer!. Qed.
Lemma char_split : forall p k n,0<=k<=n ->
 CharArray.undef_full p n |--
 CharArray.undef_full p k ** CharArray.undef_full(p+k)(n-k).
Proof.
 intros. pose proof(CharArray.undef_full_split_to_undef_full p k n H)as Hs.
 cbn [sizeof_front_end_type] in Hs. rewrite Z.mul_1_r in Hs. exact Hs.
Qed.
Lemma uchar_split : forall p k n,0<=k<=n ->
 UCharArray.undef_full p n |--
 UCharArray.undef_full p k ** UCharArray.undef_full(p+k)(n-k).
Proof.
 intros. pose proof(UCharArray.undef_full_split_to_undef_full p k n H)as Hs.
 cbn [sizeof_front_end_type] in Hs. rewrite Z.mul_1_r in Hs. exact Hs.
Qed.
Lemma char_split_uchar : forall p k n,0<=k<=n ->
 CharArray.undef_full p n |--
 UCharArray.undef_full p k ** CharArray.undef_full(p+k)(n-k).
Proof.
 intros. sep_apply (char_split p k n H).
 sep_apply (char_undef_uchar p k). entailer!.
Qed.
Print Assumptions char_split_uchar.
