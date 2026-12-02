From Coq Require Import ZArith Bool List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import PoolEnv RvvStructs128.
From MainRvv Require Import rvv128_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Ltac vc_intros := lazymatch goal with | |- _ |-- _ => idtac | |- _ \/ _ => left; vc_intros | |- forall _, _ => intro; vc_intros | _ => idtac end.
Lemma checked : test_rvv_partial_solve_wit_54.
Proof. unfold test_rvv_partial_solve_wit_54;intro Hpure;unfold test_rvv_partial_solve_wit_54_aux;vc_intros;try unfold UndefStructPredvfloat32m8_t;try unfold UndefStructPredvuint32m8_t;try unfold UndefStructPredvbool4_t;csimpl;entailer!;try lia. Qed.
