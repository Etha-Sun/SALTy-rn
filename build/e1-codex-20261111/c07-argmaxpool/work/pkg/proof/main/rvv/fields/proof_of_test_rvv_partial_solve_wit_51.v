From Coq Require Import ZArith Bool List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import PoolEnv RvvStructs128.
From MainRvv Require Import rvv128_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Ltac vc_intros := lazymatch goal with | |- _ |-- _ => idtac | |- _ \/ _ => left; vc_intros | |- forall _, _ => intro; vc_intros | _ => idtac end.
From ArgmaxPool Require Import FastFrame.
From ArgmaxPool Require Import AuxConversion.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
From ArgmaxPool Require Import AddressNorm.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_rvv_partial_solve_wit_51.
Proof. unfold test_rvv_partial_solve_wit_51;vc_intros.
 opaque_array_data. idtac "data-abstract". csimpl. idtac "address-normal".
 forget_destination. idtac "converted".
 opaque_leaves. close_pure_and_frame.
Qed.
