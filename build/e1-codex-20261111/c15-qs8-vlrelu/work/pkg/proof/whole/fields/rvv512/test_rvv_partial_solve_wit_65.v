From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qlr Require Import Model MemoryFacts SemanticFacts ListFacts FastApply.
From QlrRvv512 Require Import unit_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Opaque CharArray.full CharArray.undef_full UCharArray.full UCharArray.undef_full UShortArray.full UShortArray.undef_full.
Lemma proof_of_test_rvv_partial_solve_wit_65 : test_rvv_partial_solve_wit_65.
Proof. unfold test_rvv_partial_solve_wit_65. intro Hcall;clear Hcall. unfold test_rvv_partial_solve_wit_65_aux, Qlr.Model.UndefStructPredint16x8_t, Qlr.Model.UndefStructPreduint16x8_t, Qlr.Model.UndefStructPredint8x8_t, Qlr.Model.UndefStructPreduint16x4_t, Qlr.Model.UndefStructPreduint32x2_t, Qlr.RvvTypes512.UndefStructPredvint16m8_t, Qlr.RvvTypes512.UndefStructPredvint8m4_t, Qlr.RvvTypes512.UndefStructPredvbool2_t, Qlr.Model.UndefStructPredint16x8_t, Qlr.Model.UndefStructPreduint16x8_t, Qlr.Model.UndefStructPredint8x8_t, Qlr.Model.UndefStructPreduint16x4_t, Qlr.Model.UndefStructPreduint32x2_t, Qlr.RvvTypes512.UndefStructPredvint16m8_t, Qlr.RvvTypes512.UndefStructPredvint8m4_t, Qlr.RvvTypes512.UndefStructPredvbool2_t, Qlr.Model.UndefStructPredint16x8_t, Qlr.Model.UndefStructPreduint16x8_t, Qlr.Model.UndefStructPredint8x8_t, Qlr.Model.UndefStructPreduint16x4_t, Qlr.Model.UndefStructPreduint32x2_t, Qlr.RvvTypes512.UndefStructPredvint16m8_t, Qlr.RvvTypes512.UndefStructPredvint8m4_t, Qlr.RvvTypes512.UndefStructPredvbool2_t. intros;try subst batch;repeat rewrite local_alias_addr;char_width;assert(Hbn:batch_pre=retval)by lia;subst batch_pre;forget_rhs;repeat rewrite CharArray.undef_full_empty;repeat rewrite UCharArray.undef_full_empty;direct_cancel2;try undef_address_refl. Qed.
Print Assumptions proof_of_test_rvv_partial_solve_wit_65.
