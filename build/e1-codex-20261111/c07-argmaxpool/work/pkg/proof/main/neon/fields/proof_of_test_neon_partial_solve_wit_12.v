From Coq Require Import ZArith Bool List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import PoolEnv PoolFacts NeonPoolEnv NeonStructs NeonFrame AuxConversion NeonScan NeonVCSupport.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Ltac vc_intros := lazymatch goal with | |- _ |-- _ => idtac | |- _ \/ _=>left;vc_intros| |-forall _,_=>intro;vc_intros| _=>idtac end.
Lemma checked : test_neon_partial_solve_wit_12.
Proof. unfold test_neon_partial_solve_wit_12;intro Hpure;unfold test_neon_partial_solve_wit_12_aux;vc_intros;unfold a_min in *;repeat rewrite Z.min_r in * by lia;
 normalize_cell_values;opaque_array_data;align_neon_arrays;opaque_arrays;entailer_with ltac:(lia||assumption);try lia. Qed.
