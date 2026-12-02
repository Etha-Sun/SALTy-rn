From Coq Require Import ZArith List Lia Ring Bool.
From SimpleC.SL Require Import SeparationLogic.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts packw_strategy_proof.
From NeonLib Require Import NeonLibFacts NeonLibV161Facts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
From C17Neon Require Import kernel_goal NeonMatchFacts.
From C17Struct Require Import StructBridge.
From C17Complete Require Import NeonCompleteFacts.
Ltac c17_resource_normalize :=
 cbn[sizeof_front_end_type] in *;
 repeat match goal with |- context[(?p+?d)+(-?d)] => replace((p+d)+(-d))with p by ring end;
 try rewrite !c17_tuple_mixed_some by(first[lia|apply tuple_set_length]);
 repeat match goal with |- context[c17_output_write ?S ?p ?n ?L] => let O:=fresh "State" in remember(c17_output_write S p n L)as O end;
 repeat match goal with |- context[c17_pair_progress ?F ?G ?O ?g ?t ?d] => let S:=fresh "State" in remember(c17_pair_progress F G O g t d)as S end;
 repeat match goal with |- context[pw_tile_state ?F ?G ?O ?g ?t] => let S:=fresh "State" in remember(pw_tile_state F G O g t)as S end;
 repeat match goal with |- context[n_vld2_lane_u32 ?W ?X ?k] => let V:=fresh "Vector" in remember(n_vld2_lane_u32 W X k)as V end;
 repeat match goal with |- context[n_vld1_lane_u32 ?W ?X ?k] => let V:=fresh "Vector" in remember(n_vld1_lane_u32 W X k)as V end;
 repeat match goal with |- context[n_tuple_set_uint32x2x2_t ?X ?V ?k] => let L:=fresh "Vector" in remember(n_tuple_set_uint32x2x2_t X V k)as L end;
 repeat match goal with |- context[n_tuple_get_uint32x2x2_t ?X ?k] => let L:=fresh "Vector" in remember(n_tuple_get_uint32x2x2_t X k)as L end.
From C17Initial Require Import InitialFacts.
Ltac c17_open_initial :=
 unfold c17_initial_params in *;
 repeat match goal with H:_ /\ _ |- _=>destruct H end.
Ltac c17_resource_pre :=
 try Unfold;match goal with|-_\/_=>left|_=>idtac end;
 intros;poly_store_unfold;Rename pre_process_pure.
Ltac c17_arithmetic_pre :=
 try Unfold;match goal with|-_\/_=>left|_=>idtac end;
 intros;c17_open_initial;poly_store_unfold;Rename pre_process_pure;
 repeat match goal with H:_ /\ _ |- _=>destruct H end.
Lemma proof_of_test_neon_partial_solve_wit_32 : test_neon_partial_solve_wit_32.
Proof. unfold test_neon_partial_solve_wit_32; intros _. unfold test_neon_partial_solve_wit_32_aux. c17_resource_pre. c17_resource_normalize.
rewrite ?Z.add_0_r in *.
 match goal with |- context[c17_output_rest ?W ?O ?p ?n] =>
  assert(Hwin:pw_write_window W p n)by(match goal with Hw:c17_store_cap W p ?active ?threshold ?width |- _ => apply(c17_write_window_prefix W p width n (Hw ltac:(lia))ltac:(lia))end);
  match goal with Hnd:NoDup W |- _ =>pose proof(c17_output_loan W O p n Hnd Hwin)as Hloan end end.
 sep_apply Hloan. entailer!. Qed.
Print Assumptions proof_of_test_neon_partial_solve_wit_32.
