From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma rs_array_Forall : forall (P:Z -> Prop) (S:Z -> Z -> Z -> Assertion),
 (forall p i a, S p i a |-- “P a”) ->
 forall L p lo hi, store_array_rec S p lo hi L |-- “Forall P L”.
Proof.
 intros P S HS L; induction L; intros; cbn [store_array_rec].
 - entailer!; constructor.
 - prop_apply (HS p lo a). prop_apply (IHL p (lo+1) hi).
   entailer!; constructor; assumption.
Qed.
Lemma rs_char_Forall : forall p n L, CharArray.full p n L |--
 “Forall (fun x => -128<=x<=127) L”.
Proof.
 intros; unfold CharArray.full, store_array.
 apply rs_array_Forall. intros.
 unfold store_char; entailer!; unfold Byte.min_signed, Byte.max_signed in *; simpl in *; lia.
Qed.
Lemma rs_ushort_Forall : forall p n L, UShortArray.full p n L |--
 “Forall (fun x => 0<=x<65536) L”.
Proof.
 intros; unfold UShortArray.full, store_array.
 apply rs_array_Forall. intros.
 unfold store_ushort; entailer!; simpl in *; lia.
Qed.
Lemma rs_uint_Forall : forall p n L, UIntArray.full p n L |--
 “Forall (fun x => 0<=x<4294967296) L”.
Proof.
 intros; unfold UIntArray.full, store_array.
 apply rs_array_Forall. intros.
 unfold store_uint; entailer!; unfold Int.max_unsigned in *; simpl in *; lia.
Qed.
Print Assumptions rs_char_Forall.
Print Assumptions rs_ushort_Forall.
Print Assumptions rs_uint_Forall.
