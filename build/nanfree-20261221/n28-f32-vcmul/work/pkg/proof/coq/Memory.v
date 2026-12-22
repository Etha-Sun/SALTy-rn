From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma vcmul_full_index_valid : forall p n xs i (d:fp32),
  0 <= i < n -> FloatArray.full p n xs |--
  “ 0 <= p+i*4 /\ p+i*4+3 <= 18446744073709551615 ”.
Proof.
 intros p n xs i d Hi.
 sep_apply (FloatArray.full_split_to_missing_i p i n xs d Hi).
 unfold StoreFloatAsElement.storeA.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size].
 prop_apply (valid_store_float (p+i*4) (Znth i xs d)). Intros_p Hv.
 unfold isvalidptr_float in Hv.
 change addr_max_unsigned with 18446744073709551615 in Hv.
 entailer!.
Qed.

Lemma vcmul_undef_index_valid : forall p n i,
  0 <= i < n -> FloatArray.undef_full p n |--
  “ 0 <= p+i*4 /\ p+i*4+3 <= 18446744073709551615 ”.
Proof.
 intros p n i Hi.
 sep_apply (FloatArray.undef_full_split_to_undef_missing_i p i n Hi).
 unfold StoreFloatAsElement.undefstoreA.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size].
 unfold undef_store_float. Intros_p Hv.
 unfold isvalidptr_float in Hv.
 change addr_max_unsigned with 18446744073709551615 in Hv.
 entailer!.
Qed.

Lemma vcmul_uintptr_add : forall p b,
  0 <= p -> 0 <= b -> p+b < 18446744073709551616 ->
  unsigned_last_nbits (unsigned_last_nbits p 64+b) 64 = p+b.
Proof.
 intros p b Hp Hb Hpb.
 rewrite (unsigned_last_nbits_eq p 64 ltac:(change (0<=p<18446744073709551616);lia)).
 apply unsigned_last_nbits_eq. change (0<=p+b<18446744073709551616);lia.
Qed.


Lemma merge_output : forall p k n Y B,
 0 <= k -> 0 <= n ->
 FloatArray.full p k Y ** FloatArray.full (p+k*4) n B
 |-- FloatArray.full p (k+n) (Y++B).
Proof.
 intros p k n Y B Hk Hn.
 pose proof (FloatArray.full_merge_to_full p k (k+n) Y B ltac:(lia)) as H.
 replace (k+n-k) with n in H by lia. cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in H. exact H.
Qed.
Print Assumptions merge_output.
Print Assumptions vcmul_full_index_valid.
Print Assumptions vcmul_undef_index_valid.
Print Assumptions vcmul_uintptr_add.
Lemma all_to_input : forall p n X,
 FloatArray.mixed_full p n (some_all X) |-- FloatArray.full p n X.
Proof. intros;unfold some_all;apply FloatArray.mixed_full_to_full. Qed.

Lemma cm_addr_quot : forall p k, Z.quot(p+k*4-p)4=k.
Proof. intros;replace(p+k*4-p)with(k*4)by lia;rewrite Z.quot_mul by lia;reflexivity. Qed.
Lemma cm_addr_rem : forall p k, Z.rem(p+k*4-p)4=0.
Proof. intros;replace(p+k*4-p)with(k*4)by lia;rewrite Z.rem_mul by lia;reflexivity. Qed.
Lemma cm_addr_quot2 : forall p k j, Z.quot(p+k*4+j*4-p)4=k+j.
Proof. intros;replace(p+k*4+j*4-p)with((k+j)*4)by lia;rewrite Z.quot_mul by lia;reflexivity. Qed.
Lemma cm_addr_rem2 : forall p k j, Z.rem(p+k*4+j*4-p)4=0.
Proof. intros;replace(p+k*4+j*4-p)with((k+j)*4)by lia;rewrite Z.rem_mul by lia;reflexivity. Qed.
