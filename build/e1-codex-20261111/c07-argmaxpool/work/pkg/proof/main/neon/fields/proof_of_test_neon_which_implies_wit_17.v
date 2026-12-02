From ArgmaxPool Require Import VCSupport NeonPoolEnv.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_neon_which_implies_wit_17.
Proof. unfold test_neon_which_implies_wit_17;vc_intros;close_table_window false. Qed.
