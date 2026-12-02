From C03Msg35Alias04 Require Import Layouts.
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


Require Import C03IgemmActual.Tactics C03Msg35Alias04.unit_goal.
Require C03Msg35Entail4.VC_test_neon_entail_wit_5_4.
Lemma proof_of_test_neon_entail_wit_5_4:C03Msg35Alias04.unit_goal.test_neon_entail_wit_5_4.
Proof. unfold C03Msg35Alias04.unit_goal.test_neon_entail_wit_5_4.
pose proof(C03Msg35Entail4.VC_test_neon_entail_wit_5_4.proof_of_test_neon_entail_wit_5_4 : C03IgemmNew.unit_goal.test_neon_entail_wit_5_4) as HOld.
unfold C03IgemmNew.unit_goal.test_neon_entail_wit_5_4 in HOld.
destruct HOld as[HOld|HOld].
- left.
intros v_params_pre v_zero_pre v_a_offset_pre v_cn_stride_pre v_cm_stride_pre v_c_pre v_w_pre v_a_pre v_ks_pre v_kc_pre v_nc_pre v_mr_pre v_hi v_lo v_M v_W v_Blocks v_Refs v_Entries v_BP v_ZE v_OF v_CN v_SC v_BC v_BW v_BA v_KS v_KC v_N v_MR v_R v_R_2 v_R_3 v_R_4 v_V1_2 v_V0_2 v_w_2 v_a0 v_k v_a_2 v_p_2 v_c0_2 v_nc_2 v_V1_3 v_V0_3 v_w v_a v_p v_c0 v_nc v_PreH1 v_PreH2 v_PreH3 v_PreH4 v_PreH5 v_PreH6 v_PreH7 v_PreH8 v_PreH9 v_PreH10 v_PreH11 v_PreH12 v_PreH13 v_PreH14 v_PreH15 v_PreH16 v_PreH17 v_PreH18 v_PreH19 v_PreH20 v_PreH21 v_PreH22 v_PreH23 v_PreH24 v_PreH25 v_PreH26 v_PreH27 v_PreH28 v_PreH29 v_PreH30 v_PreH31 v_PreH32 v_PreH33 v_PreH34 v_PreH35 v_PreH36 v_PreH37 v_PreH38 v_PreH39 v_PreH40 v_PreH41 v_PreH42 v_PreH43 v_PreH44 v_PreH45 v_PreH46 v_PreH47 v_PreH48 v_PreH49 v_PreH50 v_PreH51 v_PreH52 v_PreH53 v_PreH54 v_PreH55 v_PreH56 v_PreH57 v_PreH58 v_PreH59 v_PreH60 v_PreH61 v_PreH62 v_PreH63 v_PreH64 v_PreH65 v_PreH66 v_PreH67 v_PreH68 v_PreH69 v_PreH70 v_PreH71 v_PreH72 v_PreH73 v_PreH74 v_PreH75 v_PreH76 v_PreH77 v_PreH78 v_PreH79 v_PreH80 v_PreH81 v_PreH82 v_PreH83 v_PreH84 v_PreH85 v_PreH86 v_PreH87 v_PreH88 v_PreH89 v_PreH90 v_PreH91 v_PreH92 v_PreH93 v_PreH94 v_PreH95 v_PreH96 v_PreH97 v_PreH98 v_PreH99 v_PreH100 v_PreH101 v_PreH102 v_PreH103 v_PreH104 v_PreH105 v_PreH106 v_PreH107 v_PreH108 v_PreH109 v_PreH110 v_PreH111 v_PreH112 v_PreH113 v_PreH114 v_PreH115 v_PreH116 v_PreH117 v_PreH118 v_PreH119 v_PreH120 v_PreH121 v_PreH122 v_PreH123 v_PreH124 v_PreH125 v_PreH126 v_PreH127 v_PreH128 v_PreH129 v_PreH130 v_PreH131 v_PreH132 v_PreH133 v_PreH134 v_PreH135 v_PreH136 v_PreH137 v_PreH138 v_PreH139 v_PreH140 v_PreH141 v_PreH142 v_PreH143 v_PreH144 v_PreH145 v_PreH146 v_PreH147 v_PreH148 v_PreH149 v_PreH150 v_PreH151 v_PreH152 v_PreH153 v_PreH154 v_PreH155 v_PreH156 v_PreH157 v_PreH158 v_PreH159 v_PreH160 v_PreH161 v_PreH162 v_PreH163 v_PreH164 v_PreH165 v_PreH166 v_PreH167 v_PreH168 v_PreH169 v_PreH170 v_PreH171 v_PreH172 v_PreH173 v_PreH174 v_PreH175 v_PreH176 v_PreH177 v_PreH178 v_PreH179 v_PreH180 v_PreH181 v_PreH182 v_PreH183 v_PreH184 v_PreH185 v_PreH186 v_PreH187 v_PreH188 v_PreH189 v_PreH190 v_PreH191 v_PreH192 v_PreH193 v_PreH194 v_PreH195.
pose proof(HOld v_params_pre v_zero_pre v_a_offset_pre v_cn_stride_pre v_cm_stride_pre v_c_pre v_w_pre v_a_pre v_ks_pre v_kc_pre v_nc_pre v_mr_pre v_hi v_lo v_M v_W v_Blocks v_Refs v_Entries v_BP v_ZE v_OF v_CN v_SC v_BC v_BW v_BA v_KS v_KC v_N v_MR v_R v_R_2 v_R_3 v_R_4 v_V1_2 v_V0_2 v_w_2 v_a0 v_k v_a_2 v_p_2 v_c0_2 v_nc_2 v_V1_3 v_V0_3 v_w v_a v_p v_c0 v_nc v_PreH1 v_PreH155 v_PreH169 v_PreH175 v_PreH179 v_PreH180 v_PreH181 v_PreH182 v_PreH183 v_PreH184 v_PreH185 v_PreH186 v_PreH187 v_PreH188 v_PreH189 v_PreH190 v_PreH191 v_PreH192 v_PreH193 v_PreH194 v_PreH195 v_PreH34 v_PreH35 v_PreH36 v_PreH37 v_PreH38 v_PreH39 v_PreH40 v_PreH41 v_PreH42 v_PreH43 v_PreH44 v_PreH191 v_PreH192 v_PreH90 v_PreH91 v_PreH49 v_PreH50 v_PreH155 v_PreH169 v_PreH175 v_PreH179 v_PreH180 v_PreH181 v_PreH182 v_PreH183 v_PreH184 v_PreH185 v_PreH186 v_PreH187 v_PreH188 v_PreH189 v_PreH190 v_PreH191 v_PreH192 v_PreH193 v_PreH194 v_PreH195 v_PreH83 v_PreH84 v_PreH85 v_PreH86 v_PreH87 v_PreH88 v_PreH89 v_PreH90 v_PreH91 v_PreH92 v_PreH93 v_PreH94 v_PreH95 v_PreH96 v_PreH97 v_PreH98 v_PreH99 v_PreH100 v_PreH191 v_PreH192 v_PreH115 v_PreH116 v_PreH105 v_PreH106 v_PreH114 v_PreH115 v_PreH116 v_PreH191 v_PreH192 v_PreH115 v_PreH116 v_PreH114 v_PreH115 v_PreH116 v_PreH155 v_PreH133 v_PreH134 v_PreH120 v_PreH121 v_PreH155 v_PreH133 v_PreH134 v_PreH135 v_PreH136 v_PreH155 v_PreH133 v_PreH134 v_PreH130 v_PreH131 v_PreH155 v_PreH133 v_PreH134 v_PreH135 v_PreH136 v_PreH179 v_PreH138 v_PreH139 v_PreH140 v_PreH141 v_PreH179 v_PreH143 v_PreH144 v_PreH145 v_PreH146 v_PreH147 v_PreH148 v_PreH149 v_PreH150 v_PreH151 v_PreH152 v_PreH153 v_PreH154 v_PreH155 v_PreH168 v_PreH157 v_PreH170 v_PreH171 v_PreH160 v_PreH161 v_PreH172 v_PreH173 v_PreH174 v_PreH176 v_PreH177 v_PreH178 v_PreH168 v_PreH169 v_PreH170 v_PreH171 v_PreH172 v_PreH173 v_PreH174 v_PreH175 v_PreH176 v_PreH177 v_PreH178 v_PreH179 v_PreH180 v_PreH181 v_PreH182 v_PreH183 v_PreH184 v_PreH185 v_PreH186 v_PreH187 v_PreH188 v_PreH189 v_PreH190 v_PreH191 v_PreH192 v_PreH193 v_PreH194 v_PreH195)as HApplied.
first[solve[exact HApplied]|eapply derivable1_trans;[exact HApplied|];
repeat match goal with|-(@exp ?T ?L)|--(@exp ?T ?R)=>let x:=fresh "witness"in apply derivable1s_exp_l;intro x;refine(@derivable1s_exp_r T _ _ x _)end;
repeat rewrite logic_equiv_andp_assoc;
repeat match goal with|-andp(coq_prop ?A)?Rest|--_=>apply coq_prop_andp_left;intro end;
repeat match goal with|-_|--andp(coq_prop ?A)?Rest=>apply coq_prop_andp_right;[|first[assumption|reflexivity]]end;
apply derivable1_refl].
- right.
intros v_params_pre v_zero_pre v_a_offset_pre v_cn_stride_pre v_cm_stride_pre v_c_pre v_w_pre v_a_pre v_ks_pre v_kc_pre v_nc_pre v_mr_pre v_M v_W v_Blocks v_Refs v_Entries v_BP v_ZE v_OF v_CN v_SC v_BC v_BW v_BA v_KS v_KC v_N v_MR v_R v_R_2 v_R_3 v_R_4 v_V1_2 v_V0_2 v_w_2 v_a0 v_k v_a_2 v_p_2 v_c0_2 v_nc_2 v_V1_3 v_V0_3 v_w v_a v_p v_c0 v_nc v_PreH1 v_PreH2 v_PreH3 v_PreH4 v_PreH5 v_PreH6 v_PreH7 v_PreH8 v_PreH9 v_PreH10 v_PreH11 v_PreH12 v_PreH13 v_PreH14 v_PreH15 v_PreH16 v_PreH17 v_PreH18 v_PreH19 v_PreH20 v_PreH21 v_PreH22 v_PreH23 v_PreH24 v_PreH25 v_PreH26 v_PreH27 v_PreH28 v_PreH29 v_PreH30 v_PreH31 v_PreH32 v_PreH33 v_PreH34 v_PreH35 v_PreH36 v_PreH37 v_PreH38 v_PreH39 v_PreH40 v_PreH41 v_PreH42 v_PreH43 v_PreH44 v_PreH45 v_PreH46 v_PreH47 v_PreH48 v_PreH49 v_PreH50 v_PreH51 v_PreH52 v_PreH53 v_PreH54 v_PreH55 v_PreH56 v_PreH57 v_PreH58 v_PreH59 v_PreH60 v_PreH61 v_PreH62 v_PreH63 v_PreH64 v_PreH65 v_PreH66 v_PreH67 v_PreH68 v_PreH69 v_PreH70 v_PreH71 v_PreH72 v_PreH73 v_PreH74 v_PreH75 v_PreH76 v_PreH77 v_PreH78 v_PreH79 v_PreH80 v_PreH81 v_PreH82 v_PreH83 v_PreH84 v_PreH85 v_PreH86 v_PreH87 v_PreH88 v_PreH89 v_PreH90 v_PreH91 v_PreH92 v_PreH93 v_PreH94 v_PreH95 v_PreH96 v_PreH97 v_PreH98 v_PreH99 v_PreH100 v_PreH101 v_PreH102 v_PreH103 v_PreH104 v_PreH105 v_PreH106 v_PreH107 v_PreH108 v_PreH109 v_PreH110 v_PreH111 v_PreH112 v_PreH113 v_PreH114 v_PreH115 v_PreH116 v_PreH117 v_PreH118 v_PreH119 v_PreH120 v_PreH121 v_PreH122 v_PreH123 v_PreH124 v_PreH125 v_PreH126 v_PreH127 v_PreH128 v_PreH129 v_PreH130 v_PreH131 v_PreH132 v_PreH133 v_PreH134 v_PreH135 v_PreH136 v_PreH137 v_PreH138 v_PreH139 v_PreH140 v_PreH141 v_PreH142 v_PreH143 v_PreH144 v_PreH145 v_PreH146 v_PreH147 v_PreH148 v_PreH149 v_PreH150 v_PreH151 v_PreH152 v_PreH153 v_PreH154 v_PreH155 v_PreH156 v_PreH157 v_PreH158 v_PreH159 v_PreH160 v_PreH161 v_PreH162 v_PreH163 v_PreH164 v_PreH165 v_PreH166 v_PreH167 v_PreH168 v_PreH169 v_PreH170 v_PreH171 v_PreH172 v_PreH173 v_PreH174 v_PreH175 v_PreH176 v_PreH177 v_PreH178 v_PreH179 v_PreH180 v_PreH181 v_PreH182 v_PreH183 v_PreH184 v_PreH185 v_PreH186 v_PreH187 v_PreH188 v_PreH189 v_PreH190 v_PreH191 v_PreH192 v_PreH193 v_PreH194 v_PreH195.
pose proof(HOld v_params_pre v_zero_pre v_a_offset_pre v_cn_stride_pre v_cm_stride_pre v_c_pre v_w_pre v_a_pre v_ks_pre v_kc_pre v_nc_pre v_mr_pre v_M v_W v_Blocks v_Refs v_Entries v_BP v_ZE v_OF v_CN v_SC v_BC v_BW v_BA v_KS v_KC v_N v_MR v_R v_R_2 v_R_3 v_R_4 v_V1_2 v_V0_2 v_w_2 v_a0 v_k v_a_2 v_p_2 v_c0_2 v_nc_2 v_V1_3 v_V0_3 v_w v_a v_p v_c0 v_nc v_PreH1 v_PreH155 v_PreH169 v_PreH175 v_PreH179 v_PreH180 v_PreH181 v_PreH182 v_PreH183 v_PreH184 v_PreH185 v_PreH186 v_PreH187 v_PreH188 v_PreH189 v_PreH190 v_PreH191 v_PreH192 v_PreH193 v_PreH194 v_PreH195 v_PreH34 v_PreH35 v_PreH36 v_PreH37 v_PreH38 v_PreH39 v_PreH40 v_PreH41 v_PreH42 v_PreH43 v_PreH44 v_PreH191 v_PreH192 v_PreH90 v_PreH91 v_PreH49 v_PreH50 v_PreH155 v_PreH169 v_PreH175 v_PreH179 v_PreH180 v_PreH181 v_PreH182 v_PreH183 v_PreH184 v_PreH185 v_PreH186 v_PreH187 v_PreH188 v_PreH189 v_PreH190 v_PreH191 v_PreH192 v_PreH193 v_PreH194 v_PreH195 v_PreH83 v_PreH84 v_PreH85 v_PreH86 v_PreH87 v_PreH88 v_PreH89 v_PreH90 v_PreH91 v_PreH92 v_PreH93 v_PreH94 v_PreH95 v_PreH96 v_PreH97 v_PreH98 v_PreH99 v_PreH100 v_PreH191 v_PreH192 v_PreH115 v_PreH116 v_PreH105 v_PreH106 v_PreH114 v_PreH115 v_PreH116 v_PreH191 v_PreH192 v_PreH115 v_PreH116 v_PreH114 v_PreH115 v_PreH116 v_PreH155 v_PreH133 v_PreH134 v_PreH120 v_PreH121 v_PreH155 v_PreH133 v_PreH134 v_PreH135 v_PreH136 v_PreH155 v_PreH133 v_PreH134 v_PreH130 v_PreH131 v_PreH155 v_PreH133 v_PreH134 v_PreH135 v_PreH136 v_PreH179 v_PreH138 v_PreH139 v_PreH140 v_PreH141 v_PreH179 v_PreH143 v_PreH144 v_PreH145 v_PreH146 v_PreH147 v_PreH148 v_PreH149 v_PreH150 v_PreH151 v_PreH152 v_PreH153 v_PreH154 v_PreH155 v_PreH168 v_PreH157 v_PreH170 v_PreH171 v_PreH160 v_PreH161 v_PreH172 v_PreH173 v_PreH174 v_PreH176 v_PreH177 v_PreH178 v_PreH168 v_PreH169 v_PreH170 v_PreH171 v_PreH172 v_PreH173 v_PreH174 v_PreH175 v_PreH176 v_PreH177 v_PreH178 v_PreH179 v_PreH180 v_PreH181 v_PreH182 v_PreH183 v_PreH184 v_PreH185 v_PreH186 v_PreH187 v_PreH188 v_PreH189 v_PreH190 v_PreH191 v_PreH192 v_PreH193 v_PreH194 v_PreH195)as HApplied.
first[solve[exact HApplied]|eapply derivable1_trans;[exact HApplied|];
repeat match goal with|-(@exp ?T ?L)|--(@exp ?T ?R)=>let x:=fresh "witness"in apply derivable1s_exp_l;intro x;refine(@derivable1s_exp_r T _ _ x _)end;
repeat rewrite logic_equiv_andp_assoc;
repeat match goal with|-andp(coq_prop ?A)?Rest|--_=>apply coq_prop_andp_left;intro end;
repeat match goal with|-_|--andp(coq_prop ?A)?Rest=>apply coq_prop_andp_right;[|first[assumption|reflexivity]]end;
apply derivable1_refl].
Qed.
