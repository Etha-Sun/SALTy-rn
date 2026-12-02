From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib.
Require Import KernelFacts KernelMemoryFacts NeonKernelFacts NeonControlFacts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem rd_read rd_rest e1_v16 e1_v32 e1_prefix n_vdupq_n_s32 n_vmovq_n_s16 n_vld1_s8 n_vaddw_s8 n_vget_low_s16 n_vget_high_s16 n_vaddw_s16 n_vld1q_s32 n_vaddq_s32 n_vst1q_s32 n_vld1_s32 n_vadd_s32 n_vget_low_s32 n_vst1_s32 n_vextq_s32 n_vgetq_lane_s32 UIntArray.full IntArray.full UShortArray.full UCharArray.full CharArray.full.
Lemma proof_of_test_neon_partial_solve_wit_19 : test_neon_partial_solve_wit_19.
Proof. unfold test_neon_partial_solve_wit_19;intros.
unfold Types.UndefStructPredint8x8_t, Types.UndefStructPredint16x8_t, Types.UndefStructPredint16x4_t, Types.UndefStructPredint32x4_t, Types.UndefStructPredint32x2_t in *.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;rewrite ?local_field_address. repeat match goal with |- context[?x-?x]=>replace(x-x)with 0 in * by lia end. cbn [Z.quot Z.div Z.modulo] in *. sepcon_assoc_change.
let p:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (&(( &( "vacc16_8" ) )->ₛ "s")) in let n:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (8) in match goal with |- context[UShortArray.full p n ?values]=>prop_apply(UShortArray.full_Zlength p n values);Intros_p length_0 end.
let p:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (&(( &( "vin8" ) )->ₛ "s")) in let n:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (8) in match goal with |- context[UCharArray.full p n ?values]=>prop_apply(UCharArray.full_Zlength p n values);Intros_p length_1 end.
let p:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (&(( &( "qcpv_t12" ) )->ₛ "s")) in let n:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (8) in match goal with |- context[UShortArray.full p n ?values]=>prop_apply(UShortArray.full_Zlength p n values);Intros_p length_2 end.
let p:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (&(( &( "vacc16_0" ) )->ₛ "s")) in let n:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (8) in match goal with |- context[UShortArray.full p n ?values]=>prop_apply(UShortArray.full_Zlength p n values);Intros_p length_3 end.
let p:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (&(( &( "vin0" ) )->ₛ "s")) in let n:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (8) in match goal with |- context[UCharArray.full p n ?values]=>prop_apply(UCharArray.full_Zlength p n values);Intros_p length_4 end.
let p:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (output_pre) in let n:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in ((channels_pre - channels )) in match goal with |- context[IntArray.full p n ?values]=>prop_apply(IntArray.full_Zlength p n values);Intros_p length_5 end.
let p:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (output) in let n:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (channels) in match goal with |- context[IntArray.full p n ?values]=>prop_apply(IntArray.full_Zlength p n values);Intros_p length_6 end.
let p:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (&(( &( "vacc0" ) )->ₛ "s")) in let n:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (4) in match goal with |- context[UIntArray.full p n ?values]=>prop_apply(UIntArray.full_Zlength p n values);Intros_p length_7 end.
let p:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (&(( &( "vacc4" ) )->ₛ "s")) in let n:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (4) in match goal with |- context[UIntArray.full p n ?values]=>prop_apply(UIntArray.full_Zlength p n values);Intros_p length_8 end.
let p:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (&(( &( "vacc8" ) )->ₛ "s")) in let n:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (4) in match goal with |- context[UIntArray.full p n ?values]=>prop_apply(UIntArray.full_Zlength p n values);Intros_p length_9 end.
let p:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (&(( &( "vacc12" ) )->ₛ "s")) in let n:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (4) in match goal with |- context[UIntArray.full p n ?values]=>prop_apply(UIntArray.full_Zlength p n values);Intros_p length_10 end.
repeat match goal with |- ?lhs |-- ?rhs=>match rhs with context[IntArray.undef_full ?p ?m]=>match lhs with context[IntArray.full p ?n ?L]=>assert_fails(unify m n);sep_apply(IntArray.full_split_to_full p m n L ltac:(lia))end end end.
repeat match goal with |- ?lhs |-- ?rhs=>match rhs with context[UIntArray.undef_full ?p ?m]=>match lhs with context[UIntArray.full p ?n ?L]=>assert_fails(unify m n);sep_apply(UIntArray.full_split_to_full p m n L ltac:(lia))end end end.
repeat match goal with |- ?lhs |-- ?rhs=>match rhs with context[UShortArray.undef_full ?p ?m]=>match lhs with context[UShortArray.full p ?n ?L]=>assert_fails(unify m n);sep_apply(UShortArray.full_split_to_full p m n L ltac:(lia))end end end.
repeat match goal with |- ?lhs |-- ?rhs=>match rhs with context[UCharArray.undef_full ?p ?m]=>match lhs with context[UCharArray.full p ?n ?L]=>assert_fails(unify m n);sep_apply(UCharArray.full_split_to_full p m n L ltac:(lia))end end end.
repeat match goal with |- ?lhs |-- ?rhs=>match rhs with context[CharArray.undef_full ?p ?m]=>match lhs with context[CharArray.full p ?n ?L]=>assert_fails(unify m n);sep_apply(CharArray.full_split_to_full p m n L ltac:(lia))end end end.
repeat match goal with |- context[sublist ?a ?a ?L]=>rewrite(Zsublist_nil L a a ltac:(lia))end.
andp_assoc_change. repeat(eapply coq_prop_andp_right;[|first[reflexivity|assumption|lia|solve[rewrite Zlength_sublist by lia;lia]]]).
repeat match goal with |- ?lhs |-- ?rhs=>match rhs with context[UCharArray.undef_full ?p ?n]=>match lhs with context[UCharArray.full p n ?L]=>sep_apply(UCharArray.full_to_undef_full p n L)end end end.
repeat match goal with |- ?lhs |-- ?rhs=>match rhs with context[UShortArray.undef_full ?p ?n]=>match lhs with context[UShortArray.full p n ?L]=>sep_apply(UShortArray.full_to_undef_full p n L)end end end.
repeat match goal with |- ?lhs |-- ?rhs=>match rhs with context[UIntArray.undef_full ?p ?n]=>match lhs with context[UIntArray.full p n ?L]=>sep_apply(UIntArray.full_to_undef_full p n L)end end end.
repeat match goal with |- ?lhs |-- ?rhs=>match rhs with context[IntArray.undef_full ?p ?n]=>match lhs with context[IntArray.full p n ?L]=>sep_apply(IntArray.full_to_undef_full p n L)end end end.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size];rewrite ?sizeof_int, ?sizeof_char. rewrite ?IntArray.undef_full_empty, ?UIntArray.undef_full_empty, ?UShortArray.undef_full_empty, ?UCharArray.undef_full_empty.
repeat match goal with |- ?lhs |-- ?rhs=>match lhs with context[IntArray.full ?p ?n ?L]=>match rhs with context[IntArray.full ?q n L]=>assert_fails(unify p q);let E:=fresh in assert(E:p=q)by lia;rewrite E end end end.
repeat match goal with |- ?lhs |-- ?rhs=>match lhs with context[UIntArray.full ?p ?n ?L]=>match rhs with context[UIntArray.full ?q n L]=>assert_fails(unify p q);let E:=fresh in assert(E:p=q)by lia;rewrite E end end end.
repeat match goal with |- ?lhs |-- ?rhs=>match lhs with context[UShortArray.full ?p ?n ?L]=>match rhs with context[UShortArray.full ?q n L]=>assert_fails(unify p q);let E:=fresh in assert(E:p=q)by lia;rewrite E end end end.
repeat match goal with |- ?lhs |-- ?rhs=>match lhs with context[UCharArray.full ?p ?n ?L]=>match rhs with context[UCharArray.full ?q n L]=>assert_fails(unify p q);let E:=fresh in assert(E:p=q)by lia;rewrite E end end end.
repeat match goal with |- ?lhs |-- ?rhs=>match lhs with context[CharArray.full ?p ?n ?L]=>match rhs with context[CharArray.full ?q n L]=>assert_fails(unify p q);let E:=fresh in assert(E:p=q)by lia;rewrite E end end end.
sepcon_assoc_change;cancel;entailer!.
Qed.
Print Assumptions proof_of_test_neon_partial_solve_wit_19.
