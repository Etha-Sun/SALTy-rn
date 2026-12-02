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


Require Import C03IgemmActual.unit_goal C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03IgemmSupport.PackedLoad C03IgemmSupport.InputBroadcastTotal.
Require Import C03IgemmSupport.ReadGeometry.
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
Require Import C03IgemmNew.unit_goal C03IgemmNew.Layouts C03Msg35Support.MappingFacts.
Lemma proof_of_test_neon_entail_wit_2_2 : C03IgemmNew.unit_goal.test_neon_entail_wit_2_2.
Proof.  unfold C03IgemmNew.unit_goal.test_neon_entail_wit_2_2;right;intros params_pre zero_pre a_offset_pre cn_stride_pre cm_stride_pre c_pre w_pre a_pre ks_pre kc_pre nc_pre mr_pre M W Blocks Refs Entries BP ZE OF CN SC BC BW BA KS KC N MR R R_2 R_3 R_4 V1_3 V0_3 w a0 k a p c0 nc R_5 R_6 R_7 R_8 R_9 R_10 R_11 R_12 R_13 R_14 R_15 R_16 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164 PreH165 PreH166 PreH167 PreH168 PreH169 PreH170 PreH171 PreH172 PreH173 PreH174 PreH175;intros;repeat multimatch goal with H:?x= ?e|-_=>is_var x;let T:=type of x in constr_eq T Z;first[constr_eq x ZE;fail 1|constr_eq x OF;fail 1|subst x]end;try clear PreH4;try clear PreH5;try clear PreH7;try clear PreH8;try clear PreH9;try clear PreH10;try clear PreH11;try clear PreH12;try clear PreH13;try clear PreH14;try clear PreH15;try clear PreH17;try clear PreH18;try clear PreH19;try clear PreH20;try clear PreH21;try clear PreH22;try clear PreH25;try clear PreH26;try clear PreH27;try clear PreH29;try clear PreH30;try clear PreH31;try clear PreH32;try clear PreH33;try clear PreH34;try clear PreH35;try clear PreH36;try clear PreH37;try clear PreH39;try clear PreH40;try clear PreH41;try clear PreH42;try clear PreH43;try clear PreH44;try clear PreH46;try clear PreH47;try clear PreH48;try clear PreH54;try clear PreH55;try clear PreH56;try clear PreH57;try clear PreH58;try clear PreH59;try clear PreH63;try clear PreH64;try clear PreH65;try clear PreH69;try clear PreH75;try clear PreH84;try clear PreH85;try clear PreH86;try clear PreH87;try clear PreH88;try clear PreH89;try clear PreH90;try clear PreH91;try clear PreH92;try clear PreH93;try clear PreH94;try clear PreH95;try clear PreH96;try clear PreH97;try clear PreH98;try clear PreH99;try clear PreH100;try clear PreH101;try clear PreH102;try clear PreH103;try clear PreH104;try clear PreH105;try clear PreH106;try clear PreH107;try clear PreH108;try clear PreH109;try clear PreH110;try clear PreH111;try clear PreH112;try clear PreH113;try clear PreH114;try clear PreH115;try clear PreH116;try clear PreH117;try clear PreH118;try clear PreH119;try clear PreH120;try clear PreH121;try clear PreH122;try clear PreH123;try clear PreH124;try clear PreH125;try clear PreH126;try clear PreH127;try clear PreH128;try clear PreH129;try clear PreH130;try clear PreH131;try clear PreH132;try clear PreH133;try clear PreH134;try clear PreH135;try clear PreH136;try clear PreH137;try clear PreH138;try clear PreH139;try clear PreH140;try clear PreH141;try clear PreH142;try clear PreH143;try clear PreH144;try clear PreH145;try clear PreH146;try clear PreH147;try clear PreH148;try clear PreH149;try clear PreH150;try clear PreH151;try clear PreH152;try clear PreH153;try clear PreH154;try clear PreH155;try clear PreH156;try clear PreH157;try clear PreH158;try clear PreH159;try clear PreH160;try clear PreH161;try clear PreH162;try clear PreH163;try clear PreH164;try clear PreH165;try clear PreH166;try clear PreH167;try clear PreH168;try clear PreH169;try clear PreH170;try clear PreH171;try clear PreH172;try clear PreH173;try clear PreH174;try clear PreH175;try clear PreH176;try clear PreH177;try clear PreH178;try clear PreH179;try clear PreH180;try clear PreH181;try clear PreH182;try clear PreH183;try clear PreH184;try clear PreH185;try clear PreH186;try clear PreH187;try clear PreH188;try clear PreH189;try clear PreH190;try clear PreH191;try clear PreH192;try clear PreH193;try clear PreH194;try clear PreH195;try clear PreH196;try clear PreH197;try clear PreH198;try clear PreH199;try clear PreH200;try clear PreH201;try clear PreH202;try clear PreH203;try clear PreH204;try clear PreH205;try clear PreH206;try clear PreH207;try clear PreH208;try clear PreH209;try clear PreH210;try clear PreH211;try clear PreH212;try clear PreH213;try clear PreH214;try clear PreH215;try clear PreH216;try clear PreH217;try clear PreH218;try clear PreH219;repeat rewrite sizeof_float in *;try (change Arch64.ptr_size_Z with 8 in *);qcp_zero_normalize;repeat rewrite (Z.quot_div_nonneg KC 4) in * by lia;repeat rewrite (Z.quot_div_nonneg KS 8) in * by lia;repeat rewrite (Z.quot_div_nonneg (KS-p) 8) in * by lia;repeat rewrite (Z.quot_div_nonneg (KC-k) 4) in * by lia;repeat rewrite (Z.quot_div_nonneg (N-nc) 8) in * by lia;repeat rewrite (Z.quot_div_nonneg (N+7) 8) in * by lia;repeat rewrite (Z.quot_div_nonneg (KC-(k-8)) 4) in * by lia;repeat rewrite (Z.rem_mod_nonneg KC 4) in * by lia;repeat rewrite (Z.rem_mod_nonneg KS 8) in * by lia;repeat rewrite (Z.rem_mod_nonneg k 4) in * by lia;repeat rewrite (Z.rem_mod_nonneg p 8) in * by lia;repeat rewrite (Z.rem_mod_nonneg (KC-k) 8) in * by lia;repeat rewrite (Z.rem_mod_nonneg (N-nc) 8) in * by lia;repeat rewrite (Z.rem_mod_nonneg (KC-(k-8)) 8) in * by lia;repeat rewrite (Z.rem_mod_nonneg (k-8) 4) in * by lia;idtac "phase normalized";
assert(HK:0<(KC/4)) by (apply Z.div_str_pos;lia).
assert(HE:0<(KS/8)) by (apply Z.div_str_pos;lia).
assert(HJ:0<=((KS-p)/8)<(KS/8)) by lia.
pose proof(Z.div_mod KC 4 ltac:(lia)) as DK.
pose proof(Z.mod_pos_bound KC 4 ltac:(lia)) as MK.
pose proof(Z.div_mod (KC-k) 4 ltac:(lia)) as DT.
pose proof(Z.mod_pos_bound (KC-k) 4 ltac:(lia)) as MT.
idtac "assert_HT".
assert(HT:0<=((KC-k)/4) /\ ((KC-k)/4)+1<(KC/4)) by (split;[apply Z.div_pos;lia|nia]).
pose proof(Z.div_mod (N-nc) 8 ltac:(lia)) as DB.
pose proof(Z.mod_pos_bound (N-nc) 8 ltac:(lia)) as MB.
pose proof(Z.div_mod (N+7) 8 ltac:(lia)) as DN.
pose proof(Z.mod_pos_bound (N+7) 8 ltac:(lia)) as MN.
idtac "assert_HB".
assert(HB:8*((N-nc)/8)=N-nc) by nia.
idtac "assert_HP".
assert(HP:0<=((N-nc)/8)<GemmModel.panel_count N) by (unfold GemmModel.panel_count;nia).
idtac "pose proof_loaded_pair_broadcast_total".
pose proof(loaded_pair_broadcast_total (input_window Blocks Refs (KC/4) ((KS-p)/8)) ((KC-k)/4) 0 ltac:(lia) ltac:(lia)) as BX0.
replace (((KC-k)/4)+0) with ((KC-k)/4) in BX0 by ring.
rewrite <- (flat_input_bits (KC/4) ZE OF Entries Refs Blocks ((KS-p)/8) ((KC-k)/4)) in BX0 by (try assumption;try lia).
replace (((KS-p)/8)*(KC/4)+(((KC-k)/4)+0)) with ((((KS-p)/8)*(KC/4)+((KC-k)/4))+0) in BX0 by ring.
qcp_zero_normalize.
idtac "pose proof_loaded_pair_broadcast_total".
pose proof(loaded_pair_broadcast_total (input_window Blocks Refs (KC/4) ((KS-p)/8)) ((KC-k)/4) 1 ltac:(lia) ltac:(lia)) as BX1.
replace (((KC-k)/4)+1) with (((KC-k)/4)+1) in BX1 by ring.
rewrite <- (flat_input_bits (KC/4) ZE OF Entries Refs Blocks ((KS-p)/8) (((KC-k)/4)+1)) in BX1 by (try assumption;try lia).
replace (((KS-p)/8)*(KC/4)+(((KC-k)/4)+1)) with ((((KS-p)/8)*(KC/4)+((KC-k)/4))+1) in BX1 by ring.
qcp_zero_normalize.
idtac "assert_HW".
assert(HW0_0:weights_vec N ((KS/8)*(KC/4)) ((((KS-p)/8)*(KC/4)+((KC-k)/4))+0) (8*((N-nc)/8)+0) W R_6).
{ apply(packed_weight_vec N ((KS/8)*(KC/4)) ((N-nc)/8) ((((KS-p)/8)*(KC/4)+((KC-k)/4))+0) 0 W M R_6);try assumption;try nia.
multimatch goal with Load:n_vld1q_f32_part_rel 0 (Znth ?g M 0) _ R_6 |- _ => let EG:=fresh in assert(EG:g=((N-nc)/8)*(((KS/8)*(KC/4))+1)+1+((((KS-p)/8)*(KC/4)+((KC-k)/4))+0)) by ring;rewrite EG in Load;exact Load end. }
rewrite HB in HW0_0;qcp_zero_normalize.
idtac "assert_HW".
assert(HW0_4:weights_vec N ((KS/8)*(KC/4)) ((((KS-p)/8)*(KC/4)+((KC-k)/4))+0) (8*((N-nc)/8)+4) W R_8).
{ apply(packed_weight_vec N ((KS/8)*(KC/4)) ((N-nc)/8) ((((KS-p)/8)*(KC/4)+((KC-k)/4))+0) 4 W M R_8);try assumption;try nia.
multimatch goal with Load:n_vld1q_f32_part_rel 4 (Znth ?g M 0) _ R_8 |- _ => let EG:=fresh in assert(EG:g=((N-nc)/8)*(((KS/8)*(KC/4))+1)+1+((((KS-p)/8)*(KC/4)+((KC-k)/4))+0)) by ring;rewrite EG in Load;exact Load end. }
rewrite HB in HW0_4;qcp_zero_normalize.
idtac "assert_HW".
assert(HW1_0:weights_vec N ((KS/8)*(KC/4)) ((((KS-p)/8)*(KC/4)+((KC-k)/4))+1) (8*((N-nc)/8)+0) W R_12).
{ apply(packed_weight_vec N ((KS/8)*(KC/4)) ((N-nc)/8) ((((KS-p)/8)*(KC/4)+((KC-k)/4))+1) 0 W M R_12);try assumption;try nia.
multimatch goal with Load:n_vld1q_f32_part_rel 0 (Znth ?g M 0) _ R_12 |- _ => let EG:=fresh in assert(EG:g=((N-nc)/8)*(((KS/8)*(KC/4))+1)+1+((((KS-p)/8)*(KC/4)+((KC-k)/4))+1)) by ring;rewrite EG in Load;exact Load end. }
rewrite HB in HW1_0;qcp_zero_normalize.
idtac "assert_HW".
assert(HW1_4:weights_vec N ((KS/8)*(KC/4)) ((((KS-p)/8)*(KC/4)+((KC-k)/4))+1) (8*((N-nc)/8)+4) W R_14).
{ apply(packed_weight_vec N ((KS/8)*(KC/4)) ((N-nc)/8) ((((KS-p)/8)*(KC/4)+((KC-k)/4))+1) 4 W M R_14);try assumption;try nia.
multimatch goal with Load:n_vld1q_f32_part_rel 4 (Znth ?g M 0) _ R_14 |- _ => let EG:=fresh in assert(EG:g=((N-nc)/8)*(((KS/8)*(KC/4))+1)+1+((((KS-p)/8)*(KC/4)+((KC-k)/4))+1)) by ring;rewrite EG in Load;exact Load end. }
rewrite HB in HW1_4;qcp_zero_normalize.
idtac "pose proof_vfma_acc_vec".
pose proof(vfma_acc_vec N ((KS/8)*(KC/4)) (((KS-p)/8)*(KC/4)+((KC-k)/4)) (N-nc) (flat_inputs Blocks Refs (KC/4)) W V0_3 (n_vdupq_lane_f32 (n_vld1_f32 (win_get ((KC-k)/4) 2 (input_window Blocks Refs (KC/4) ((KS-p)/8)))) 0) R_6 R_9 ltac:(nia) PreH82 BX0 HW0_0 ltac:(assumption)) as HA0_0.
idtac "pose proof_vfma_acc_vec".
pose proof(vfma_acc_vec N ((KS/8)*(KC/4)) ((((KS-p)/8)*(KC/4)+((KC-k)/4))+1) (N-nc) (flat_inputs Blocks Refs (KC/4)) W R_9 (n_vdupq_lane_f32 (n_vld1_f32 (win_get ((KC-k)/4) 2 (input_window Blocks Refs (KC/4) ((KS-p)/8)))) 1) R_12 R_15 ltac:(nia) HA0_0 BX1 HW1_0 ltac:(assumption)) as HA0_1.
idtac "pose proof_vfma_acc_vec".
pose proof(vfma_acc_vec N ((KS/8)*(KC/4)) (((KS-p)/8)*(KC/4)+((KC-k)/4)) (N-nc+4) (flat_inputs Blocks Refs (KC/4)) W V1_3 (n_vdupq_lane_f32 (n_vld1_f32 (win_get ((KC-k)/4) 2 (input_window Blocks Refs (KC/4) ((KS-p)/8)))) 0) R_8 R_10 ltac:(nia) PreH83 BX0 HW0_4 ltac:(assumption)) as HA4_0.
idtac "pose proof_vfma_acc_vec".
pose proof(vfma_acc_vec N ((KS/8)*(KC/4)) ((((KS-p)/8)*(KC/4)+((KC-k)/4))+1) (N-nc+4) (flat_inputs Blocks Refs (KC/4)) W R_10 (n_vdupq_lane_f32 (n_vld1_f32 (win_get ((KC-k)/4) 2 (input_window Blocks Refs (KC/4) ((KS-p)/8)))) 1) R_14 R_16 ltac:(nia) HA4_0 BX1 HW1_4 ltac:(assumption)) as HA4_1.
idtac "assert_Shift".
assert(Shift:(KC-(k-8))/4=(KC-k)/4+2).
{ replace (KC-(k-8)) with (KC-k+2*4) by ring;rewrite Z.div_add by lia;lia. }
assert(ShiftMod:(KC-(k-8)) mod 8=0).
{ replace (KC-(k-8)) with (KC-k+1*8) by ring;rewrite Z.mod_add by lia;assumption. }
replace ((((KS-p)/8)*(KC/4)+((KC-k)/4))+1+1) with (((KS-p)/8)*(KC/4)+(KC-(k-8))/4) in HA0_1 by lia.
replace ((((KS-p)/8)*(KC/4)+((KC-k)/4))+1+1) with (((KS-p)/8)*(KC/4)+(KC-(k-8))/4) in HA4_1 by lia.
pose proof(read_delta_geometry 0 KC k 2 PreH76 PreH77 PreH51 PreH78 ltac:(lia)) as [HD0 [HD1 HD2]].
repeat rewrite Z.add_0_l in HD2;repeat rewrite Z.sub_0_r in HD2.
assert(Difference:KC-k=4*((KC-k)/4)) by lia.
pose proof(mapping_entry_positive (KC/4) ZE OF Entries Refs Blocks 0 ltac:(assumption) ltac:(lia))as Entry0Positive.
entailer_with ltac:(first[assumption|reflexivity|lia|ring|nia]).
all: try change (2*4) with 8.
all: try rewrite (Z.rem_mod_nonneg (k-8) 4) by lia.
all: try rewrite (Z.rem_mod_nonneg (KC-(k-8)) 8) by lia.
all: try rewrite (Z.quot_div_nonneg (KC-(k-8)) 4) by lia.
all: first[assumption|solve[rewrite Zminus_mod,PreH78;reflexivity]|lia|nia].  Qed.
Set Printing All.
Print Assumptions proof_of_test_neon_entail_wit_2_2.
