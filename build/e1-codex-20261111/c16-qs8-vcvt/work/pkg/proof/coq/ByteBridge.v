From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
Import ListNotations.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

(* Representation changes preserve the actual byte, with no address alignment
   premise. Bounds concern representable byte values, never clamp parameters. *)
Definition byte_unsigned (x:Z) := unsigned_last_nbits x 8.
Definition byte_signed (x:Z) := signed_last_nbits x 8.
Lemma byte_unsigned_range : forall x, 0 <= byte_unsigned x <= 255.
Proof. intros. pose proof (unsigned_Lastnbits_range x 8 ltac:(lia)). change (0 <= unsigned_last_nbits x 8 <= 255). change (0 <= unsigned_last_nbits x 8 < 256) in H. lia. Qed.
Lemma byte_signed_range : forall x, -128 <= byte_signed x <= 127.
Proof. intros. pose proof (signed_Lastnbits_range x 8 ltac:(lia)). change (-128 <= signed_last_nbits x 8 <= 127). change (-128 <= signed_last_nbits x 8 < 128) in H. lia. Qed.
Lemma byte_signed_unsigned : forall x, byte_signed (byte_unsigned x) = byte_signed x.
Proof. intros. apply signed_unsigned_revolutive; lia. Qed.
Lemma byte_unsigned_signed : forall x, byte_unsigned (byte_signed x) = byte_unsigned x.
Proof. intros. apply unsigned_signed_revolutive; lia. Qed.
Lemma byte_signed_id : forall x, -128 <= x <= 127 -> byte_signed x = x.
Proof. intros. apply signed_last_nbits_eq; [lia|]. change (-128 <= x < 128). lia. Qed.
Lemma byte_unsigned_id : forall x, 0 <= x <= 255 -> byte_unsigned x = x.
Proof. intros. apply unsigned_last_nbits_eq. change (0 <= x < 256). lia. Qed.
Lemma byte_roundtrip_signed : forall x, -128 <= x <= 127 -> byte_signed (byte_unsigned x) = x.
Proof. intros. rewrite byte_signed_unsigned. now apply byte_signed_id. Qed.
Lemma byte_roundtrip_unsigned : forall x, 0 <= x <= 255 -> byte_unsigned (byte_signed x) = x.
Proof. intros. rewrite byte_unsigned_signed. now apply byte_unsigned_id. Qed.
Lemma byte_map_roundtrip_signed : forall xs,
 Forall (fun x => -128 <= x <= 127) xs ->
 map byte_signed (map byte_unsigned xs) = xs.
Proof. intros xs H. induction H; simpl; [reflexivity|]. rewrite byte_roundtrip_signed by assumption. now rewrite IHForall. Qed.
Lemma byte_map_roundtrip_unsigned : forall xs,
 Forall (fun x => 0 <= x <= 255) xs ->
 map byte_unsigned (map byte_signed xs) = xs.
Proof. intros xs H. induction H; simpl; [reflexivity|]. rewrite byte_roundtrip_unsigned by assumption. now rewrite IHForall. Qed.
Lemma byte_undef_signed_unsigned : forall p,
 p # Char |->_ --||-- p # UChar |->_ .
Proof. intros. split; apply derivable1_refl. Qed.
Lemma byte_cell_signed_unsigned : forall p x,
 p # Char |-> x |-- p # UChar |-> byte_unsigned x.
Proof. intros. apply store_char_cast. Qed.
Lemma byte_cell_unsigned_signed : forall p x,
 p # UChar |-> x |-- p # Char |-> byte_signed x.
Proof. intros. apply store_uchar_cast. Qed.
Lemma byte_cell_signed_roundtrip : forall p x, -128<=x<=127 ->
 p # UChar |-> byte_unsigned x |-- p # Char |-> x.
Proof. intros. rewrite <- (byte_roundtrip_signed x H) at 2. apply byte_cell_unsigned_signed. Qed.
Lemma byte_array_rec_signed_unsigned : forall xs p lo hi,
 store_array_rec StoreCharAsElement.storeA p lo hi xs |--
 store_array_rec StoreUCharAsElement.storeA p lo hi (map byte_unsigned xs).
Proof.
 induction xs; intros; simpl; [apply derivable1_refl|].
 apply derivable1_sepcon_mono; [|apply IHxs].
 unfold StoreCharAsElement.storeA,StoreUCharAsElement.storeA.
 rewrite sizeof_char,sizeof_uchar. apply byte_cell_signed_unsigned.
Qed.
Lemma byte_array_rec_unsigned_signed : forall xs p lo hi,
 store_array_rec StoreUCharAsElement.storeA p lo hi xs |--
 store_array_rec StoreCharAsElement.storeA p lo hi (map byte_signed xs).
Proof.
 induction xs; intros; simpl; [apply derivable1_refl|].
 apply derivable1_sepcon_mono; [|apply IHxs].
 unfold StoreCharAsElement.storeA,StoreUCharAsElement.storeA.
 rewrite sizeof_char,sizeof_uchar. apply byte_cell_unsigned_signed.
Qed.
Lemma byte_array_signed_unsigned : forall p n xs,
 CharArray.full p n xs |-- UCharArray.full p n (map byte_unsigned xs).
Proof. intros. apply byte_array_rec_signed_unsigned. Qed.
Lemma byte_array_unsigned_signed : forall p n xs,
 UCharArray.full p n xs |-- CharArray.full p n (map byte_signed xs).
Proof. intros. apply byte_array_rec_unsigned_signed. Qed.
Lemma byte_array_signed_roundtrip : forall p n xs,
 Forall (fun x => -128 <= x <= 127) xs ->
 UCharArray.full p n (map byte_unsigned xs) |-- CharArray.full p n xs.
Proof. intros. rewrite <- (byte_map_roundtrip_signed xs H) at 2. apply byte_array_unsigned_signed. Qed.
Lemma byte_array_unsigned_roundtrip : forall p n xs,
 Forall (fun x => 0 <= x <= 255) xs ->
 CharArray.full p n (map byte_signed xs) |-- UCharArray.full p n xs.
Proof. intros. rewrite <- (byte_map_roundtrip_unsigned xs H) at 2. apply byte_array_signed_unsigned. Qed.

Definition signed_bytes := map byte_signed.
Lemma byte_array_undef_cast : forall p n,
 CharArray.undef_full p n --||-- UCharArray.undef_full p n.
Proof.
 intros. unfold CharArray.undef_full, UCharArray.undef_full, store_undef_array.
 unfold StoreCharAsElement.undefstoreA, StoreUCharAsElement.undefstoreA.
 rewrite sizeof_char, sizeof_uchar. split; apply derivable1_refl.
Qed.

