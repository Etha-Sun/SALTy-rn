From Coq Require Import ZArith Bool List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import PoolEnv PoolFacts NeonPoolEnv NeonStructs NeonFrame AuxConversion NeonScan NeonVCSupport.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Ltac vc_intros := lazymatch goal with | |- _ |-- _ => idtac | |- _ \/ _=>left;vc_intros| |-forall _,_=>intro;vc_intros| _=>idtac end.
Lemma checked : test_neon_partial_solve_wit_107.
Proof. unfold test_neon_partial_solve_wit_107;intro Hpure;unfold test_neon_partial_solve_wit_107_aux;vc_intros; try unfold UndefStructPredfloat32x4_t;try unfold UndefStructPredfloat32x2_t;try unfold UndefStructPreduint32x4_t;try unfold UndefStructPreduint32x2_t; try change(sizeof(PTR))with 8;try change(sizeof(FLOAT))with 4;try change(sizeof(UINT))with 4; unfold a_prev_ptr in *;destruct (pooling_elements-k =? 0)eqn:Hbase;try lia; neon_all_row_facts (env_pixels E-output_pixels) (pooling_elements-k); rewrite ?a_rep_add_one; repeat forget_destination; normalize_cell_values;opaque_array_data;align_neon_arrays;opaque_arrays;entailer_with ltac:(lia||assumption);try lia.
Qed.
