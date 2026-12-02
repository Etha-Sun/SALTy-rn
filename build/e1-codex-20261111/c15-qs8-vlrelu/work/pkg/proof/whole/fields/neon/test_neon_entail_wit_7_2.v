From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qlr Require Import Model MemoryFacts.
From QlrNeon Require Import unit_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_7_2 : test_neon_entail_wit_7_2.
Proof. unfold test_neon_entail_wit_7_2, Qlr.Model.UndefStructPredint16x8_t, Qlr.Model.UndefStructPreduint16x8_t, Qlr.Model.UndefStructPredint8x8_t, Qlr.Model.UndefStructPreduint16x4_t, Qlr.Model.UndefStructPreduint32x2_t; intros; try subst batch; repeat match goal with H:context[Z.land _ _] |- _ => progress (vm_compute in H) end; try contradiction; try discriminate; pre_process_default; entailer!. Qed.
Print Assumptions proof_of_test_neon_entail_wit_7_2.
