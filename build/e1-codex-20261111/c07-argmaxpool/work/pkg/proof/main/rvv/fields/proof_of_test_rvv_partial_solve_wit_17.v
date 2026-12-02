From Coq Require Import ZArith Bool List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import PoolEnv RvvStructs128.
From MainRvv Require Import rvv128_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Ltac vc_intros := lazymatch goal with | |- _ |-- _ => idtac | |- _ \/ _ => left; vc_intros | |- forall _, _ => intro; vc_intros | _ => idtac end.
From ArgmaxPool Require Import CursorSupport.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_rvv_partial_solve_wit_17.
Proof. unfold test_rvv_partial_solve_wit_17;intro Hpure;unfold test_rvv_partial_solve_wit_17_aux;vc_intros.
 opaque_subst. normalize_row_cursors. opaque_array_data. csimpl. opaque_leaves.
 entailer_with ltac:(lia || assumption).
Qed.
