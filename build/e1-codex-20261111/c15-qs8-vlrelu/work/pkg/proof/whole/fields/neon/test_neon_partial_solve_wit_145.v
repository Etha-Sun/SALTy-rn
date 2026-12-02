From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qlr Require Import Model MemoryFacts SemanticFacts ListFacts FastApply.
From QlrNeon Require Import unit_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_partial_solve_wit_145 : test_neon_partial_solve_wit_145.
Proof. unfold test_neon_partial_solve_wit_145. intro Hcall;clear Hcall. unfold test_neon_partial_solve_wit_145_aux, Qlr.Model.UndefStructPredint16x8_t, Qlr.Model.UndefStructPreduint16x8_t, Qlr.Model.UndefStructPredint8x8_t, Qlr.Model.UndefStructPreduint16x4_t, Qlr.Model.UndefStructPreduint32x2_t, Qlr.Model.UndefStructPredint16x8_t, Qlr.Model.UndefStructPreduint16x8_t, Qlr.Model.UndefStructPredint8x8_t, Qlr.Model.UndefStructPreduint16x4_t, Qlr.Model.UndefStructPreduint32x2_t. intros;try subst batch;repeat rewrite local_alias_addr;char_width;forget_rhs;split_rhs;entailer!;char_width;try undef_address_refl. Qed.
Print Assumptions proof_of_test_neon_partial_solve_wit_145.
