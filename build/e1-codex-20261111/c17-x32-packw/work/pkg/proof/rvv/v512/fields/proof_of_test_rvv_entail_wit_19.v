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
Local Opaque pw_output pw_data pw_tile_state.
Lemma proof_of_test_rvv_entail_wit_19:test_rvv_entail_wit_19.
Proof. unfold test_rvv_entail_wit_19. intros.
 lazymatch goal with |-?P|--_=>lazymatch P with context[UIntArray.full ?p 16 ?A]=>
 lazymatch P with context[UIntArray.full ?q 32 ?B]=>Exists A B end end end.
 repeat rewrite logic_equiv_andp_assoc.
 repeat match goal with |-?R|-- “ ?P ” && ?Q =>
 apply(coq_prop_andp_right P Q R);[ |first[assumption|reflexivity|solve[apply c17_initial_params_intro;assumption]|lia]]end.
 try match goal with |-?P|--?Q=>change(P|--P);exact(derivable1_refl P)end. all: entailer_with ltac:(lia). Qed.
Print Assumptions proof_of_test_rvv_entail_wit_19.
