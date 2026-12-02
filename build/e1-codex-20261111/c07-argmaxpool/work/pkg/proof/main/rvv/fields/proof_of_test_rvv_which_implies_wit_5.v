From ArgmaxPool Require Import VCSupport.
From MainRvv Require Import rvv128_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_rvv_which_implies_wit_5.
Proof. unfold test_rvv_which_implies_wit_5;vc_intros;close_input_window false. Qed.
