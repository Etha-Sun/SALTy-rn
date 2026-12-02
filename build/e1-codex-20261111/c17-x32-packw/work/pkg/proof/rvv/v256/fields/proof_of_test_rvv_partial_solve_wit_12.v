From Coq Require Import ZArith List Lia Ring.
From AUXLib Require Import int_auto.
From SimpleC.SL Require Import SeparationLogic.
From VektoRvv Require Import RvvModel RvvArray.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts SparseOutputLoan packw_strategy_proof.
From C17Initial Require Import InitialFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
From C17Rvv256 Require Import kernel_goal StructLayout.
Lemma proof_of_test_rvv_partial_solve_wit_12:test_rvv_partial_solve_wit_12.
Proof. unfold test_rvv_partial_solve_wit_12; intros _. unfold test_rvv_partial_solve_wit_12_aux. intros;poly_store_unfold;Rename pre_process_pure.
 all: cbn[sizeof_front_end_type sizeof_front_end_type_of_ptr_size]in *.
 all: rewrite ?Z.add_0_r in *.
 all: try match goal with He: ?vl = ?vf ?avl,Hf:vsl_ok ?N ?vf|-_=>
 let HB:=fresh "VLBounds"in pose proof(vsl_ok_bounds N vf avl ltac:(lia)Hf ltac:(lia))as HB end.
 all: try match goal with |-?P|--_=>lazymatch P with context[c17_input_rest ?F ?p ?n]=>
 match goal with Hnd:pw_map_nodup F,Hw:pw_window F p n|-_=>
 let Hr:=fresh "InputReturn"in pose proof(proj2(c17_input_loan F p n Hnd Hw))as Hr;sep_apply Hr end end end.
 all: try match goal with |-_|--?Q=>lazymatch Q with context[c17_input_rest ?F ?p ?n]=>
 match goal with Hnd:pw_map_nodup F,Hw:pw_window F p n|-_=>
 let Hr:=fresh "InputLoan"in pose proof(proj1(c17_input_loan F p n Hnd Hw))as Hr;sep_apply Hr end end end.
 all: try match goal with |-_|--?Q=>lazymatch Q with context[c17_output_rest ?W ?O ?p ?n]=>
 let HW:=fresh "OutputWindow"in assert(HW:pw_write_window W p n)by(
 first[assumption|match goal with HC:c17_store_cap W ?q ?active ?threshold ?width|-_=>
 replace p with q by ring;apply(c17_write_window_prefix W q width n(HC ltac:(lia))ltac:(lia))end]);
 match goal with Hnd:NoDup W|-_=>let Hr:=fresh "OutputLoan"in pose proof(c17_output_loan W O p n Hnd HW)as Hr;sep_apply Hr end end end.
 all: repeat match goal with |-context[c17_output_write ?O ?p ?n ?V]=>let T:=fresh "State"in remember(c17_output_write O p n V)as T end.
 all: repeat match goal with |-context[c17_pair_progress ?F ?G ?O ?g ?t ?n]=>let T:=fresh "State"in remember(c17_pair_progress F G O g t n)as T end.
 all: repeat match goal with |-context[c17_four_progress ?F ?G ?O ?g ?t ?n]=>let T:=fresh "State"in remember(c17_four_progress F G O g t n)as T end.
 all: repeat match goal with |-context[pw_tile_state ?F ?G ?O ?g ?t]=>let T:=fresh "State"in remember(pw_tile_state F G O g t)as T end.
 all: try sep_apply c17_alloc_vuint32m1_t.
 all: try sep_apply c17_alloc_vuint32m2_t.
 all: try sep_apply c17_alloc_vuint32m2x2_t.
 all: entailer_with ltac:(lia). Qed.
Print Assumptions proof_of_test_rvv_partial_solve_wit_12.
