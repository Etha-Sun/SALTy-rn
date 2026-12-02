From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qlr Require Import Model MemoryFacts SemanticFacts ListFacts FastApply.
From QlrNeon Require Import unit_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_partial_solve_wit_152 : test_neon_partial_solve_wit_152.
Proof. unfold test_neon_partial_solve_wit_152, test_neon_partial_solve_wit_152_pure, test_neon_partial_solve_wit_152_aux, Qlr.Model.UndefStructPredint16x8_t, Qlr.Model.UndefStructPreduint16x8_t, Qlr.Model.UndefStructPredint8x8_t, Qlr.Model.UndefStructPreduint16x4_t, Qlr.Model.UndefStructPreduint32x2_t, Qlr.Model.UndefStructPredint16x8_t, Qlr.Model.UndefStructPreduint16x8_t, Qlr.Model.UndefStructPredint8x8_t, Qlr.Model.UndefStructPreduint16x4_t, Qlr.Model.UndefStructPreduint32x2_t, Qlr.Model.UndefStructPredint16x8_t, Qlr.Model.UndefStructPreduint16x8_t, Qlr.Model.UndefStructPredint8x8_t, Qlr.Model.UndefStructPreduint16x4_t, Qlr.Model.UndefStructPreduint32x2_t; intros; try subst batch; repeat match goal with H:Z.land _ _ = _ |- _ => progress (vm_compute in H) | H:Z.land _ _ <> _ |- _ => progress(vm_compute in H) end; try contradiction; try discriminate; repeat rewrite local_alias_addr; cbn [sizeof_front_end_type]; repeat rewrite Z.mul_1_r; repeat rewrite Z.sub_diag; repeat rewrite Z.sub_0_r; repeat rewrite qlr_values_zero; repeat rewrite qlr_bits_zero; repeat rewrite CharArray.full_empty; repeat rewrite CharArray.undef_full_empty; repeat rewrite UCharArray.undef_full_empty; char_width; pre_process_default; forget_rhs; entailer!. Qed.
Print Assumptions proof_of_test_neon_partial_solve_wit_152.
