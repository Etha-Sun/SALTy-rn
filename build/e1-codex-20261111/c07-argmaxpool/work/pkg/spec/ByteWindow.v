From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Definition word_bytes (v:Z) := [v mod 256;(v/256) mod 256;(v/65536) mod 256;(v/16777216) mod 256].
Lemma neon_word_bytes : forall v,bytes_of 32 4 v=word_bytes v.
Proof. intros v;unfold bytes_of,ngen. change (Z.to_nat 4) with 4%nat. change (map (fun k:Z=>(v / 2^(8*k))mod 256) [0;1;2;3] = word_bytes v). unfold word_bytes;cbv beta iota zeta delta [map]. change (2^(8*0)) with 1. change (2^(8*1)) with 256. change (2^(8*2)) with 65536. change (2^(8*3)) with 16777216. rewrite Z.div_1_r;reflexivity. Qed.
Lemma merge_word_bytes : forall v,0<=v<4294967296 ->
 merge_int (v mod 256) ((v/256)mod 256) ((v/65536)mod 256) ((v/16777216)mod 256) v.
Proof.
 intros v Hv. unfold merge_int,LittleEndian.merge_int.
 change (2^32) with 4294967296. change (2^8) with 256. change (2^16) with 65536. change (2^24) with 16777216.
 rewrite !Z.mod_mod by lia. rewrite Z.mod_small by assumption.
 pose proof (Z.div_mod v 256 ltac:(lia)) as H1.
 pose proof (Z.div_mod (v/256) 256 ltac:(lia)) as H2.
 pose proof (Z.div_mod (v/65536) 256 ltac:(lia)) as H3.
 pose proof (Z.div_mod (v/16777216) 256 ltac:(lia)) as H4.
 rewrite Z.div_div in H2,H3,H4 by lia.
 change (256*256) with 65536 in H2.
 change (65536*256) with 16777216 in H3.
 change (16777216*256) with 4294967296 in H4.
 rewrite (Z.div_small v 4294967296 Hv) in H4. nia.
Qed.
Lemma uint_undef_as_bytes : forall p,
 UIntArray.undef_full p 1 |-- “isvalidptr_int p” && UCharArray.undef_full p 4.
Proof.
 intros. unfold UIntArray.undef_full,UCharArray.undef_full,store_undef_array.
 simpl. unfold StoreUIntAsElement.undefstoreA,StoreUCharAsElement.undefstoreA.
 csimpl. repeat rewrite Z.add_0_r. unfold undef_store_uint,store_4byte_noninit,undef_store_uchar,isvalidptr_char,isvalidptr_int.
 entailer!.
Qed.
Lemma bytes_as_uint : forall p v,0<=v<4294967296 ->
 “isvalidptr_int p” && UCharArray.full p 4 (word_bytes v) |-- UIntArray.full p 1 [v].
Proof.
 intros p v Hv. unfold UIntArray.full,UCharArray.full,store_array,word_bytes.
 simpl. unfold StoreUIntAsElement.storeA,StoreUCharAsElement.storeA.
 csimpl. repeat rewrite Z.add_0_r. unfold store_uchar,store_uint,store_4byte.
 Intros. Exists (v mod 256) ((v/256)mod 256) ((v/65536)mod 256) ((v/16777216)mod 256).
 entailer!;try (apply merge_word_bytes;assumption);change (v<=4294967295);lia.
Qed.
