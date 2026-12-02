From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import RvvState.
Require Import KernelFacts KernelMemoryFacts.
From RdsumRvv128 Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem rd_read rd_rest e1_v16 e1_v32 e1_prefix VektoRvv.RvvModel.rv_vwadd_wv_i16_list VektoRvv.RvvModel.rv_vle_s8_list.
Lemma proof_of_test_rvv_partial_solve_wit_18 : test_rvv_partial_solve_wit_18.
Proof. unfold test_rvv_partial_solve_wit_18;intros _;unfold test_rvv_partial_solve_wit_18_aux;intros.
unfold Types.UndefStructPredvint8m2_t, Types.UndefStructPredvint16m4_t, Types.UndefStructPredvint32m8_t in *.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;rewrite ?local_field_address. sepcon_assoc_change.
let p:=constr:(i_ptr) in let n:=constr:(vl) in lazymatch goal with |- context[rd_rest ?mem p n]=>sep_apply(rd_read_close mem p n)end.
let p:=constr:(&(( &( "vin" ) )->ₛ "s")) in let n:=constr:(32) in match goal with |- context[UCharArray.full p n ?values]=>prop_apply(UCharArray.full_Zlength p n values);Intros_p length_0 end.
let p:=constr:(output_pre) in let n:=constr:((channels_pre - channels )) in match goal with |- context[IntArray.full p n ?values]=>prop_apply(IntArray.full_Zlength p n values);Intros_p length_1 end.
let p:=constr:(output) in let n:=constr:(channels) in match goal with |- context[IntArray.full p n ?values]=>prop_apply(IntArray.full_Zlength p n values);Intros_p length_2 end.
let p:=constr:(&(( &( "vacc" ) )->ₛ "s")) in let n:=constr:(32) in match goal with |- context[UIntArray.full p n ?values]=>prop_apply(UIntArray.full_Zlength p n values);Intros_p length_3 end.
let p:=constr:(&(( &( "vacc16" ) )->ₛ "s")) in let n:=constr:(32) in match goal with |- context[UShortArray.full p n ?values]=>prop_apply(UShortArray.full_Zlength p n values);Intros_p length_4 end.
andp_assoc_change. repeat(eapply coq_prop_andp_right;[|first[assumption|lia]]).
repeat match goal with |- ?lhs |-- ?rhs=>match rhs with context[UCharArray.undef_full ?p ?n]=>match lhs with context[UCharArray.full p n ?L]=>sep_apply(UCharArray.full_to_undef_full p n L)end end end.
repeat match goal with |- ?lhs |-- ?rhs=>match rhs with context[UShortArray.undef_full ?p ?n]=>match lhs with context[UShortArray.full p n ?L]=>sep_apply(UShortArray.full_to_undef_full p n L)end end end.
repeat match goal with |- ?lhs |-- ?rhs=>match rhs with context[UIntArray.undef_full ?p ?n]=>match lhs with context[UIntArray.full p n ?L]=>sep_apply(UIntArray.full_to_undef_full p n L)end end end.
repeat match goal with |- ?lhs |-- ?rhs=>match rhs with context[IntArray.undef_full ?p ?n]=>match lhs with context[IntArray.full p n ?L]=>sep_apply(IntArray.full_to_undef_full p n L)end end end.
sepcon_assoc_change;cancel.
Qed.
Print Assumptions proof_of_test_rvv_partial_solve_wit_18.
