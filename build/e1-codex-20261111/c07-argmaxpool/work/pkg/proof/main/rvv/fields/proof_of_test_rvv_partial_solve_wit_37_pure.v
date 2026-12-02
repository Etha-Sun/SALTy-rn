From Coq Require Import ZArith Bool List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import PoolEnv RvvStructs128.
From MainRvv Require Import rvv128_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Ltac vc_intros := lazymatch goal with | |- _ |-- _ => idtac | |- _ \/ _ => left; vc_intros | |- forall _, _ => intro; vc_intros | _ => idtac end.
From ArgmaxPool Require Import FrameSupport.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_rvv_partial_solve_wit_37_pure.
Proof. unfold test_rvv_partial_solve_wit_37_pure;left;intros.
 try change(sizeof(PTR))with 8. try change(sizeof(FLOAT))with 4. try change(sizeof(UINT))with 4.
 assert(Hk:k=1)by lia.
 opaque_subst. normalize_row_cursors. rewrite ?Z.sub_diag.
 try change(0 ÷4)with 0. try change(Z.rem 0 4)with 0.
 opaque_array_data. csimpl. opaque_arrays.
 entailer_with ltac:(lia||assumption).
Qed.
