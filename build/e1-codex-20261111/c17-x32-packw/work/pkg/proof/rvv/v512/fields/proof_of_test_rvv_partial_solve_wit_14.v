From Coq Require Import ZArith List Lia Ring.
From AUXLib Require Import int_auto.
From SimpleC.SL Require Import SeparationLogic.
From VektoRvv Require Import RvvModel RvvArray.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts SparseOutputLoan packw_strategy_proof.
From C17Initial Require Import InitialFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
From C17Rvv512 Require Import kernel_goal StructLayout.
Local Opaque pw_output pw_data c17_four_progress c17_pair_progress c17_odd_progress pw_tile_state c17_output_write c17_sparse_write rv_vset_list rv_vle_u32_list rv_vse_u32_list rv_vsseg_list.
Ltac fsep_apply H :=
  (let h := fresh "Hlemma" in pose proof H as h;
   set_String_name;
   let rec find_lemmapre_rec h :=
    (lazymatch type of h with
     | forall x:?T, _ => lazymatch type of T with
                         | Prop => let H' := fresh "H" in cut (T);[ intro H'; specialize (h H'); find_lemmapre_rec h | ]
                         | _ => let _x := fresh "_x" in evar (_x : T); specialize(h _x); subst _x; find_lemmapre_rec h
                         end
     | ?T -> _ => lazymatch type of T with
                  | Prop => let H' := fresh "H" in cut (T);[ intro H'; specialize (h H'); find_lemmapre_rec h | ]
                  | _ => let _x := fresh "_x" in evar (_x : T); specialize(h _x); subst _x; find_lemmapre_rec h
                  end
     | ?P |-- ?Q => match type of h with
                    | ?P |-- _ => let L := (sepconlistasrts P) in sep_apply_L L h; clear h
                    end
     | ?P --||-- ?Q => find_lemmapre_rec (P |-- Q)
     end) in find_lemmapre_rec h) ; sepcon_assoc_change ; subst_all_strings.


Lemma proof_of_test_rvv_partial_solve_wit_14:test_rvv_partial_solve_wit_14.
Proof. unfold test_rvv_partial_solve_wit_14;intros _;unfold test_rvv_partial_solve_wit_14_aux. intros;poly_store_unfold;Rename pre_process_pure.
 all: cbn[sizeof_front_end_type sizeof_front_end_type_of_ptr_size]in *.
 all: rewrite ?sizeof_uint in *.
 all: repeat match goal with |-context[(?p+?d)-?p]=>replace((p+d)-p)with d by ring end.
 all: try replace(8÷4)with 2 by reflexivity.
 all: rewrite ?Z.add_0_r,?Z.sub_diag in *. all: try replace(0÷4)with 0 by reflexivity.
 all: try match goal with He: ?vl = ?vf ?avl,Hf:vsl_ok ?N ?vf|-_=>
 let HB:=fresh "VLBounds"in pose proof(vsl_ok_bounds N vf avl ltac:(lia)Hf ltac:(lia))as HB end.
 all: try match goal with |-?P|--_=>lazymatch P with context[c17_input_rest ?F ?p ?n]=>
 match goal with Hnd:pw_map_nodup F,Hw:pw_window F p n|-_=>
 let Hr:=fresh "InputReturn"in pose proof(proj2(c17_input_loan F p n Hnd Hw))as Hr;fsep_apply Hr end end end.
 all: try match goal with |-_|--?Q=>lazymatch Q with context[c17_input_rest ?F ?p ?n]=>
 match goal with Hnd:pw_map_nodup F,Hw:pw_window F p n|-_=>
 let Hr:=fresh "InputLoan"in pose proof(proj1(c17_input_loan F p n Hnd Hw))as Hr;fsep_apply Hr end end end.
 all: try match goal with |-_|--?Q=>lazymatch Q with context[c17_output_rest ?W ?O ?p ?n]=>
 let HW:=fresh "OutputWindow"in assert(HW:pw_write_window W p n)by(
 first[assumption|match goal with HC:c17_store_cap W ?q ?active ?threshold ?width|-_=>
 replace p with q by ring;apply(c17_write_window_prefix W q width n(HC ltac:(lia))ltac:(lia))end]);
 match goal with Hnd:NoDup W|-_=>let Hr:=fresh "OutputLoan"in pose proof(c17_output_loan W O p n Hnd HW)as Hr;fsep_apply Hr end end end.

 all: try match goal with |-?P|--?Q=>lazymatch Q with context[UIntArray.undef_full ?p ?n]=>
 lazymatch P with context[UIntArray.full p n ?L]=>fsep_apply(UIntArray.full_to_undef_full p n L)end end end.
 all: try match goal with |-?P|--_=>lazymatch P with context[c17_output_rest ?W ?O ?p ?n]=>
 lazymatch P with context[UIntArray.full p n ?L]=>
 let HW:=fresh "OutputWindow"in assert(HW:pw_write_window W p n)by(
 match goal with HC:c17_store_cap W ?q ?active ?threshold ?width|-_=>
 replace p with q by(first[reflexivity|ring|lia]);apply(c17_write_window_prefix W q width n(HC ltac:(lia))ltac:(lia))end);
 match goal with Hnd:NoDup W|-_=>let Hr:=fresh "OutputReturn"in pose proof(c17_output_return W O p n L Hnd HW)as Hr;fsep_apply Hr end end end end.
 all: repeat match goal with |-context[c17_output_write ?O ?p ?n ?V]=>let T:=fresh "State"in remember(c17_output_write O p n V)as T end.
 all: repeat match goal with |-context[c17_pair_progress ?F ?G ?O ?g ?t ?n]=>let T:=fresh "State"in remember(c17_pair_progress F G O g t n)as T end.
 all: repeat match goal with |-context[c17_four_progress ?F ?G ?O ?g ?t ?n]=>let T:=fresh "State"in remember(c17_four_progress F G O g t n)as T end.
 all: repeat match goal with |-context[pw_tile_state ?F ?G ?O ?g ?t]=>let T:=fresh "State"in remember(pw_tile_state F G O g t)as T end.

 all: repeat match goal with |-context[c17_odd_progress ?F ?G ?O ?g ?t ?n]=>let S:=fresh "State"in remember(c17_odd_progress F G O g t n)as S end.
 all: repeat match goal with |-context[c17_sparse_write ?O ?p ?n ?L]=>let S:=fresh "State"in remember(c17_sparse_write O p n L)as S end.
 all: repeat match goal with |-context[rv_vset_list ?N ?k ?A ?V]=>let L:=fresh "Vector"in remember(rv_vset_list N k A V)as L end.
 all: repeat match goal with |-context[rv_vle_u32_list ?n ?L ++ ?T]=>let V:=fresh "Vector"in remember(rv_vle_u32_list n L++T)as V end.
 all: repeat match goal with |-context[rv_vse_u32_list ?n ?V]=>let L:=fresh "Vector"in remember(rv_vse_u32_list n V)as L end.
 all: repeat match goal with |-context[rv_vsseg_list ?nf ?N ?n ?V]=>let L:=fresh "Vector"in remember(rv_vsseg_list nf N n V)as L end.
 all: try match goal with |-_|--?Q=>lazymatch Q with context[c17_sparse_rest ?W ?O ?p ?n]=>
 let HW:=fresh "SparseWindow"in assert(HW:c17_sparse_window W p n)by(
 match goal with HC:c17_store_cap W ?q ?active ?threshold ?width|-_=>
 replace p with q by ring;eapply c17_sparse_window_contiguous;[apply HC;lia|lia|lia]end);
 match goal with Hnd:NoDup W|-_=>let Hr:=fresh "SparseLoan"in pose proof(c17_sparse_loan W O p n Hnd HW)as Hr;fsep_apply Hr end end end.
 all: try match goal with |-context[rv_sparse_disjoint ?n ?s]=>assert(rv_sparse_disjoint n s)by(replace s with 8 by ring;apply rv_sparse_disjoint_stride8)end.
 all: try match goal with |-context[UndefStructPredvuint32m1_t(eval_addr_expr(RE_addr_of ?L))]=>fsep_apply(c17_alloc_vuint32m1_t L)end.
 all: try match goal with |-context[UndefStructPredvuint32m2_t(eval_addr_expr(RE_addr_of ?L))]=>fsep_apply(c17_alloc_vuint32m2_t L)end.
 all: try match goal with |-context[UndefStructPredvuint32m2x2_t(eval_addr_expr(RE_addr_of ?L))]=>fsep_apply(c17_alloc_vuint32m2x2_t L)end.
 all: repeat match goal with |-?R|-- “ ?P ” && ?Q =>
 apply(coq_prop_andp_right P Q R);[ |first[assumption|reflexivity|lia]]end.
 all: try match goal with |-?P|--?Q=>change(P|--P);exact(derivable1_refl P)end.
 all: entailer_with ltac:(lia). all: try match goal with |-?P|--?Q=>change(P|--P);exact(derivable1_refl P)end. all: try rewrite !Z.quot_mul by lia. all: try lia. Qed.
Print Assumptions proof_of_test_rvv_partial_solve_wit_14.
