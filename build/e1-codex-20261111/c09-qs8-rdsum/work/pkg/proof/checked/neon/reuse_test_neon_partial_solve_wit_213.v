From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib.
Require Import KernelFacts KernelMemoryFacts NeonKernelFacts NeonControlFacts NeonR53Facts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem rd_read rd_rest e1_v16 e1_v32 e1_prefix n_vdupq_n_s32 n_vmovq_n_s16 n_vld1_s8 n_vaddw_s8 n_vget_low_s16 n_vget_high_s16 n_vaddw_s16 n_vld1q_s32 n_vaddq_s32 n_vst1q_s32 n_vld1_s32 n_vadd_s32 n_vget_low_s32 n_vst1_s32 n_vextq_s32 n_vgetq_lane_s32 UIntArray.full IntArray.full UShortArray.full UCharArray.full CharArray.full.
Lemma proof_of_test_neon_partial_solve_wit_213 : test_neon_partial_solve_wit_213.
Proof. unfold test_neon_partial_solve_wit_213;intros _;unfold test_neon_partial_solve_wit_213_aux;intros.
unfold Types.UndefStructPredint8x8_t, Types.UndefStructPredint16x8_t, Types.UndefStructPredint16x4_t, Types.UndefStructPredint32x4_t, Types.UndefStructPredint32x2_t in *.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;rewrite ?local_field_address. repeat match goal with |- context[?x-?x]=>replace(x-x)with 0 in * by lia end. cbn [Z.quot Z.div Z.modulo] in *. sepcon_assoc_change.
let p:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (&(( &( "vo" ) )->ₛ "s")) in let n:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (2) in match goal with |- context[UIntArray.full p n ?values]=>lazymatch goal with H:Zlength values=n |- _=>idtac | H:n=Zlength values |- _=>idtac | |- context[Zlength values]=>prop_apply(UIntArray.full_Zlength p n values);Intros_p length_0 | _=>idtac end end.
let p:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (&(( &( "qcpv_h7" ) )->ₛ "s")) in let n:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (2) in match goal with |- context[UIntArray.full p n ?values]=>lazymatch goal with H:Zlength values=n |- _=>idtac | H:n=Zlength values |- _=>idtac | |- context[Zlength values]=>prop_apply(UIntArray.full_Zlength p n values);Intros_p length_1 | _=>idtac end end.
let p:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (&(( &( "vacc0" ) )->ₛ "s")) in let n:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (4) in match goal with |- context[UIntArray.full p n ?values]=>lazymatch goal with H:Zlength values=n |- _=>idtac | H:n=Zlength values |- _=>idtac | |- context[Zlength values]=>prop_apply(UIntArray.full_Zlength p n values);Intros_p length_2 | _=>idtac end end.
let p:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in ((output + (4 * sizeof(INT)))) in let n:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in ((channels - (Z.land channels 4) )) in match goal with |- context[IntArray.full p n ?values]=>lazymatch goal with H:Zlength values=n |- _=>idtac | H:n=Zlength values |- _=>idtac | |- context[Zlength values]=>prop_apply(IntArray.full_Zlength p n values);Intros_p length_3 | _=>idtac end end.
let p:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (&(( &( "vacc1" ) )->ₛ "s")) in let n:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (4) in match goal with |- context[UIntArray.full p n ?values]=>lazymatch goal with H:Zlength values=n |- _=>idtac | H:n=Zlength values |- _=>idtac | |- context[Zlength values]=>prop_apply(UIntArray.full_Zlength p n values);Intros_p length_4 | _=>idtac end end.
let p:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (output) in let n:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (4) in match goal with |- context[IntArray.full p n ?values]=>lazymatch goal with H:Zlength values=n |- _=>idtac | H:n=Zlength values |- _=>idtac | |- context[Zlength values]=>prop_apply(IntArray.full_Zlength p n values);Intros_p length_5 | _=>idtac end end.
let p:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in (output_pre) in let n:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in ((channels_pre - channels )) in match goal with |- context[IntArray.full p n ?values]=>lazymatch goal with H:Zlength values=n |- _=>idtac | H:n=Zlength values |- _=>idtac | |- context[Zlength values]=>prop_apply(IntArray.full_Zlength p n values);Intros_p length_6 | _=>idtac end end.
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
repeat match goal with |- ?lhs |-- ?rhs=>match lhs with context[IntArray.full ?p ?n ?L]=>match rhs with context[IntArray.full ?q n L]=>assert_fails(unify p q);let E:=fresh in assert(E:IntArray.full p n L=IntArray.full q n L)by(f_equal;lia);rewrite E end end end.
repeat match goal with |- ?lhs |-- ?rhs=>match lhs with context[UIntArray.full ?p ?n ?L]=>match rhs with context[UIntArray.full ?q n L]=>assert_fails(unify p q);let E:=fresh in assert(E:UIntArray.full p n L=UIntArray.full q n L)by(f_equal;lia);rewrite E end end end.
repeat match goal with |- ?lhs |-- ?rhs=>match lhs with context[UShortArray.full ?p ?n ?L]=>match rhs with context[UShortArray.full ?q n L]=>assert_fails(unify p q);let E:=fresh in assert(E:UShortArray.full p n L=UShortArray.full q n L)by(f_equal;lia);rewrite E end end end.
repeat match goal with |- ?lhs |-- ?rhs=>match lhs with context[UCharArray.full ?p ?n ?L]=>match rhs with context[UCharArray.full ?q n L]=>assert_fails(unify p q);let E:=fresh in assert(E:UCharArray.full p n L=UCharArray.full q n L)by(f_equal;lia);rewrite E end end end.
repeat match goal with |- ?lhs |-- ?rhs=>match lhs with context[CharArray.full ?p ?n ?L]=>match rhs with context[CharArray.full ?q n L]=>assert_fails(unify p q);let E:=fresh in assert(E:CharArray.full p n L=CharArray.full q n L)by(f_equal;lia);rewrite E end end end.

try match goal with |- context[(?rows+251) ÷252]=>pose proof(neon_r53_quotient rows ltac:(lia))end.
try match goal with |- context[Z.land ?ch 4]=>
 let E:=fresh in first[assert(E:Z.land ch 4=0)by intuition lia|assert(E:Z.land ch 4=4)by intuition lia];rewrite E in * end.
try match goal with |- context[Z.land ?ch 2]=>
 let E:=fresh in first[assert(E:Z.land ch 2=0)by intuition lia|assert(E:Z.land ch 2=2)by intuition lia];rewrite E in * end.
try match goal with |- context[Z.land ?ch 1]=>
 let E:=fresh in first[assert(E:Z.land ch 1=0)by intuition lia|assert(E:Z.land ch 1=1)by intuition lia];rewrite E in * end.
repeat rewrite Z.add_0_r in *. repeat rewrite Z.sub_0_r in *.
repeat rewrite Zsublist_Zsublist by lia.
repeat match goal with |- context[sublist ?a ?b ?L]=>rewrite(Zsublist_nil L a b ltac:(lia))end.


repeat match goal with |- context[sublist ?a ?b ?L] =>
 let E:=fresh in assert_fails(unify b channels_pre);assert(E:b=channels_pre)by lia;rewrite E end.
repeat match goal with |- ?lhs |-- ?rhs=>match lhs with context[IntArray.full ?p ?n ?L]=>match rhs with context[IntArray.full ?q ?m ?R]=>assert_fails(unify L R);let E:=fresh in assert(E:L=R)by(f_equal;lia);rewrite E end end end.

repeat match goal with |-context[IntArray.full ?p ?n nil]=> let E:=fresh in assert(E:n=0)by lia;rewrite E;rewrite IntArray.full_empty end.
sepcon_assoc_change;cancel;entailer_with ltac:(
 repeat match goal with H:Z.land ?ch ?b = ?v |-context[Z.land ?e ?b]=>assert_fails(unify e ch);replace e with ch by lia end;
 repeat match goal with H:Z.land ?ch ?b = ?v |-context[Z.land ?ch ?b]=>rewrite H end;
 repeat rewrite Zlength_sublist by lia;first[reflexivity|lia|solve[f_equal;lia]]).
Qed.
Print Assumptions proof_of_test_neon_partial_solve_wit_213.
