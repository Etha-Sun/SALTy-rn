From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import MemoryWindows.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma uint_mixed_aligned : forall p n S,0<n->UIntArray.mixed_full p n S|-- “aligned_4 p”.
Proof.
 intros p n S Hn.
 sep_apply(UIntArray.mixed_full_split_to_undef_missing_i p 0 n S ltac:(lia)).
 unfold StoreUIntAsElement.undefstoreA. change(sizeof(UINT))with 4.
 rewrite Z.mul_0_l,Z.add_0_r.
 prop_apply valid_undef_store_uint. unfold isvalidptr_int;entailer!.
Qed.
Lemma uint_frame_word_valid : forall p n S i,
 0<=p ->p+4*n<18446744073709551616 ->0<=i->i+1<n ->
 uint_window_frame p n S i 1|-- “isvalidptr_int(p+i*4)”.
Proof.
 intros p n S i HP HE HI HN. unfold uint_window_frame.
 prop_apply(uint_mixed_aligned(p+(i+1)*4)(n-i-1)(sublist(i+1)n S)ltac:(lia)).
 unfold aligned_4,isvalidptr_int,addr_max_unsigned.
 Import Snaive_C_Rules64.
 entailer!;try lia.
 - change(p+i*4+3<=18446744073709551615);lia.
 -
 change((p+i*4)mod 4=0).
 replace(p+i*4)with((p+(i+1)*4)-4)by lia.
 rewrite Zminus_mod,H,Z.mod_same by lia;reflexivity.
Qed.
