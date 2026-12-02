Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import NeonLib.NeonLib.
Require Import C03Gemm.OutputState.
Require Import NeonLib.NeonLib.
Require Import FloatIndirect.InputMapping C03Gemm.RowsHeap IgemmCursor.
Require Import C03Gemm.KernelSpec C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress IgemmModel.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.


Require Import C03IgemmActual.unit_goal C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03IgemmSupport.PackedLoad.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import NeonLib.NeonLib.
Require Import C03Gemm.OutputState.
Require Import NeonLib.NeonLib.
Require Import FloatIndirect.InputMapping C03Gemm.RowsHeap IgemmCursor.
Require Import C03Gemm.KernelSpec C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress IgemmModel.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.


Require Import C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03IgemmSupport.MixedViews.
Require Import C03IgemmNew.unit_goal C03IgemmNew.Layouts.
Lemma proof_of_test_neon_entail_wit_1_2 : C03IgemmNew.unit_goal.test_neon_entail_wit_1_2.
Proof.  unfold C03IgemmNew.unit_goal.test_neon_entail_wit_1_2;right;intros params_pre zero_pre a_offset_pre cn_stride_pre cm_stride_pre c_pre w_pre a_pre ks_pre kc_pre nc_pre mr_pre M W Blocks Refs Entries BP ZE OF CN SC BC BW BA KS KC N MR R R_2 R_3 R_4 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92;intros;subst;repeat rewrite sizeof_float in *;qcp_zero_normalize;qcp_integer_normalize;assert(HKD:0<=(KS/8)*(KC/4)) by (apply Z.mul_nonneg_nonneg;apply Z.div_pos;lia);assert(HP:0<=0<GemmModel.panel_count N) by (unfold GemmModel.panel_count;split;[lia|apply Z.div_str_pos;lia]);pose proof(packed_bias_vec N ((KS/8)*(KC/4)) 0 0 (flat_inputs Blocks Refs (KC/4)) W M R_2 ltac:(lia) HKD HP ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HB0;pose proof(packed_bias_vec N ((KS/8)*(KC/4)) 0 4 (flat_inputs Blocks Refs (KC/4)) W M R_4 ltac:(lia) HKD HP ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HB4;entailer_with ltac:(first[assumption|reflexivity|lia]).  Qed.
Set Printing All.
Print Assumptions proof_of_test_neon_entail_wit_1_2.
