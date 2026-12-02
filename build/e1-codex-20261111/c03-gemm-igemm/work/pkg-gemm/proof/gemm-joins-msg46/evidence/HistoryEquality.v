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
Require Import VektoRvv.RvvModel.
Require Import C03Gemm.KernelSpec C03Conditions.Conditions VektoRvv.RvvModel.
Require Import NeonLib.NeonLib.
Require Import C03Gemm.OutputState.
Require Import NeonLib.NeonLib.
Require Import C03Gemm.ProbeGeometry C03Gemm.OutputFinish C03Gemm.Progress RvvVector RvvOriginalVector C03Conditions.Conditions.
Require Import C03Msg46.History.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.

Definition native_h46_r4_main_1 (CAP N0 KC0 nc k vl BW0 w0 w1:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av1_0 av2_0 av3_0 av0_1 av1_1 av2_1 av3_1:fp32) (V0_0 V0_1 V1_0 V1_1 V2_0 V2_1 V3_0 V3_1 J46R0 J46R2 J46R4 J46R6 J46R8 J46R10 J46R12 J46R14 J46R16 J46R18 J46R20 J46R22:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9 J46T11 J46T13 J46T15 J46T17 J46T19 J46T21 J46T23:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w0 - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist (((w1 - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 8 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T9))) /\
 ((Zlength (J46T11)) = (CAP - vl )) /\
 (J46R10 = (app ((rv_vfmacc_vf_list (vl) (V0_1) (J46R2) ((bits32 (av0_0))))) (J46T11))) /\
 ((Zlength (J46T13)) = (CAP - vl )) /\
 (J46R12 = (app ((rv_vfmacc_vf_list (vl) (V1_0) (J46R0) ((bits32 (av1_0))))) (J46T13))) /\
 ((Zlength (J46T15)) = (CAP - vl )) /\
 (J46R14 = (app ((rv_vfmacc_vf_list (vl) (V1_1) (J46R2) ((bits32 (av1_0))))) (J46T15))) /\
 ((Zlength (J46T17)) = (CAP - vl )) /\
 (J46R16 = (app ((rv_vfmacc_vf_list (vl) (V2_0) (J46R0) ((bits32 (av2_0))))) (J46T17))) /\
 ((Zlength (J46T19)) = (CAP - vl )) /\
 (J46R18 = (app ((rv_vfmacc_vf_list (vl) (V2_1) (J46R2) ((bits32 (av2_0))))) (J46T19))) /\
 ((Zlength (J46T21)) = (CAP - vl )) /\
 (J46R20 = (app ((rv_vfmacc_vf_list (vl) (V3_0) (J46R0) ((bits32 (av3_0))))) (J46T21))) /\
 ((Zlength (J46T23)) = (CAP - vl )) /\
 (J46R22 = (app ((rv_vfmacc_vf_list (vl) (V3_1) (J46R2) ((bits32 (av3_0))))) (J46T23))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av3_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av3_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av3_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av3_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r4_main_2 (CAP N0 KC0 nc k vl BW0 w0 w1:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av1_0 av2_0 av3_0 av0_1 av1_1 av2_1 av3_1 av0_2 av1_2 av2_2 av3_2:fp32) (V0_0 V0_1 V1_0 V1_1 V2_0 V2_1 V3_0 V3_1 J46R0 J46R2 J46R4 J46R6 J46R8 J46R10 J46R12 J46R14 J46R16 J46R18 J46R20 J46R22 J46R24 J46R26 J46R28 J46R30 J46R32 J46R34 J46R36 J46R38 J46R40 J46R42:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9 J46T11 J46T13 J46T15 J46T17 J46T19 J46T21 J46T23 J46T25 J46T27 J46T29 J46T31 J46T33 J46T35 J46T37 J46T39 J46T41 J46T43:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w0 - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist (((w1 - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 8 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T9))) /\
 ((Zlength (J46T11)) = (CAP - vl )) /\
 (J46R10 = (app ((rv_vfmacc_vf_list (vl) (V0_1) (J46R2) ((bits32 (av0_0))))) (J46T11))) /\
 ((Zlength (J46T13)) = (CAP - vl )) /\
 (J46R12 = (app ((rv_vfmacc_vf_list (vl) (V1_0) (J46R0) ((bits32 (av1_0))))) (J46T13))) /\
 ((Zlength (J46T15)) = (CAP - vl )) /\
 (J46R14 = (app ((rv_vfmacc_vf_list (vl) (V1_1) (J46R2) ((bits32 (av1_0))))) (J46T15))) /\
 ((Zlength (J46T17)) = (CAP - vl )) /\
 (J46R16 = (app ((rv_vfmacc_vf_list (vl) (V2_0) (J46R0) ((bits32 (av2_0))))) (J46T17))) /\
 ((Zlength (J46T19)) = (CAP - vl )) /\
 (J46R18 = (app ((rv_vfmacc_vf_list (vl) (V2_1) (J46R2) ((bits32 (av2_0))))) (J46T19))) /\
 ((Zlength (J46T21)) = (CAP - vl )) /\
 (J46R20 = (app ((rv_vfmacc_vf_list (vl) (V3_0) (J46R0) ((bits32 (av3_0))))) (J46T21))) /\
 ((Zlength (J46T23)) = (CAP - vl )) /\
 (J46R22 = (app ((rv_vfmacc_vf_list (vl) (V3_1) (J46R2) ((bits32 (av3_0))))) (J46T23))) /\
 ((Zlength (J46T25)) = (CAP - vl )) /\
 (J46R24 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 16 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T25))) /\
 ((Zlength (J46T27)) = (CAP - vl )) /\
 (J46R26 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 16 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T27))) /\
 ((Zlength (J46T29)) = (CAP - vl )) /\
 (J46R28 = (app ((rv_vfmacc_vf_list (vl) (J46R8) (J46R4) ((bits32 (av0_1))))) (J46T29))) /\
 ((Zlength (J46T31)) = (CAP - vl )) /\
 (J46R30 = (app ((rv_vfmacc_vf_list (vl) (J46R10) (J46R6) ((bits32 (av0_1))))) (J46T31))) /\
 ((Zlength (J46T33)) = (CAP - vl )) /\
 (J46R32 = (app ((rv_vfmacc_vf_list (vl) (J46R12) (J46R4) ((bits32 (av1_1))))) (J46T33))) /\
 ((Zlength (J46T35)) = (CAP - vl )) /\
 (J46R34 = (app ((rv_vfmacc_vf_list (vl) (J46R14) (J46R6) ((bits32 (av1_1))))) (J46T35))) /\
 ((Zlength (J46T37)) = (CAP - vl )) /\
 (J46R36 = (app ((rv_vfmacc_vf_list (vl) (J46R16) (J46R4) ((bits32 (av2_1))))) (J46T37))) /\
 ((Zlength (J46T39)) = (CAP - vl )) /\
 (J46R38 = (app ((rv_vfmacc_vf_list (vl) (J46R18) (J46R6) ((bits32 (av2_1))))) (J46T39))) /\
 ((Zlength (J46T41)) = (CAP - vl )) /\
 (J46R40 = (app ((rv_vfmacc_vf_list (vl) (J46R20) (J46R4) ((bits32 (av3_1))))) (J46T41))) /\
 ((Zlength (J46T43)) = (CAP - vl )) /\
 (J46R42 = (app ((rv_vfmacc_vf_list (vl) (J46R22) (J46R6) ((bits32 (av3_1))))) (J46T43))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av3_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av3_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av3_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av3_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av3_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av3_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r4_main_3 (CAP N0 KC0 nc k vl BW0 w0 w1:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av1_0 av2_0 av3_0 av0_1 av1_1 av2_1 av3_1 av0_2 av1_2 av2_2 av3_2 av0_3 av1_3 av2_3 av3_3:fp32) (V0_0 V0_1 V1_0 V1_1 V2_0 V2_1 V3_0 V3_1 J46R0 J46R2 J46R4 J46R6 J46R8 J46R10 J46R12 J46R14 J46R16 J46R18 J46R20 J46R22 J46R24 J46R26 J46R28 J46R30 J46R32 J46R34 J46R36 J46R38 J46R40 J46R42 J46R44 J46R46 J46R48 J46R50 J46R52 J46R54 J46R56 J46R58 J46R60 J46R62:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9 J46T11 J46T13 J46T15 J46T17 J46T19 J46T21 J46T23 J46T25 J46T27 J46T29 J46T31 J46T33 J46T35 J46T37 J46T39 J46T41 J46T43 J46T45 J46T47 J46T49 J46T51 J46T53 J46T55 J46T57 J46T59 J46T61 J46T63:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w0 - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist (((w1 - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 8 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T9))) /\
 ((Zlength (J46T11)) = (CAP - vl )) /\
 (J46R10 = (app ((rv_vfmacc_vf_list (vl) (V0_1) (J46R2) ((bits32 (av0_0))))) (J46T11))) /\
 ((Zlength (J46T13)) = (CAP - vl )) /\
 (J46R12 = (app ((rv_vfmacc_vf_list (vl) (V1_0) (J46R0) ((bits32 (av1_0))))) (J46T13))) /\
 ((Zlength (J46T15)) = (CAP - vl )) /\
 (J46R14 = (app ((rv_vfmacc_vf_list (vl) (V1_1) (J46R2) ((bits32 (av1_0))))) (J46T15))) /\
 ((Zlength (J46T17)) = (CAP - vl )) /\
 (J46R16 = (app ((rv_vfmacc_vf_list (vl) (V2_0) (J46R0) ((bits32 (av2_0))))) (J46T17))) /\
 ((Zlength (J46T19)) = (CAP - vl )) /\
 (J46R18 = (app ((rv_vfmacc_vf_list (vl) (V2_1) (J46R2) ((bits32 (av2_0))))) (J46T19))) /\
 ((Zlength (J46T21)) = (CAP - vl )) /\
 (J46R20 = (app ((rv_vfmacc_vf_list (vl) (V3_0) (J46R0) ((bits32 (av3_0))))) (J46T21))) /\
 ((Zlength (J46T23)) = (CAP - vl )) /\
 (J46R22 = (app ((rv_vfmacc_vf_list (vl) (V3_1) (J46R2) ((bits32 (av3_0))))) (J46T23))) /\
 ((Zlength (J46T25)) = (CAP - vl )) /\
 (J46R24 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 16 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T25))) /\
 ((Zlength (J46T27)) = (CAP - vl )) /\
 (J46R26 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 16 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T27))) /\
 ((Zlength (J46T29)) = (CAP - vl )) /\
 (J46R28 = (app ((rv_vfmacc_vf_list (vl) (J46R8) (J46R4) ((bits32 (av0_1))))) (J46T29))) /\
 ((Zlength (J46T31)) = (CAP - vl )) /\
 (J46R30 = (app ((rv_vfmacc_vf_list (vl) (J46R10) (J46R6) ((bits32 (av0_1))))) (J46T31))) /\
 ((Zlength (J46T33)) = (CAP - vl )) /\
 (J46R32 = (app ((rv_vfmacc_vf_list (vl) (J46R12) (J46R4) ((bits32 (av1_1))))) (J46T33))) /\
 ((Zlength (J46T35)) = (CAP - vl )) /\
 (J46R34 = (app ((rv_vfmacc_vf_list (vl) (J46R14) (J46R6) ((bits32 (av1_1))))) (J46T35))) /\
 ((Zlength (J46T37)) = (CAP - vl )) /\
 (J46R36 = (app ((rv_vfmacc_vf_list (vl) (J46R16) (J46R4) ((bits32 (av2_1))))) (J46T37))) /\
 ((Zlength (J46T39)) = (CAP - vl )) /\
 (J46R38 = (app ((rv_vfmacc_vf_list (vl) (J46R18) (J46R6) ((bits32 (av2_1))))) (J46T39))) /\
 ((Zlength (J46T41)) = (CAP - vl )) /\
 (J46R40 = (app ((rv_vfmacc_vf_list (vl) (J46R20) (J46R4) ((bits32 (av3_1))))) (J46T41))) /\
 ((Zlength (J46T43)) = (CAP - vl )) /\
 (J46R42 = (app ((rv_vfmacc_vf_list (vl) (J46R22) (J46R6) ((bits32 (av3_1))))) (J46T43))) /\
 ((Zlength (J46T45)) = (CAP - vl )) /\
 (J46R44 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 24 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0)) )) (W))))))) (J46T45))) /\
 ((Zlength (J46T47)) = (CAP - vl )) /\
 (J46R46 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 24 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0)) )) (W))))))) (J46T47))) /\
 ((Zlength (J46T49)) = (CAP - vl )) /\
 (J46R48 = (app ((rv_vfmacc_vf_list (vl) (J46R28) (J46R24) ((bits32 (av0_2))))) (J46T49))) /\
 ((Zlength (J46T51)) = (CAP - vl )) /\
 (J46R50 = (app ((rv_vfmacc_vf_list (vl) (J46R30) (J46R26) ((bits32 (av0_2))))) (J46T51))) /\
 ((Zlength (J46T53)) = (CAP - vl )) /\
 (J46R52 = (app ((rv_vfmacc_vf_list (vl) (J46R32) (J46R24) ((bits32 (av1_2))))) (J46T53))) /\
 ((Zlength (J46T55)) = (CAP - vl )) /\
 (J46R54 = (app ((rv_vfmacc_vf_list (vl) (J46R34) (J46R26) ((bits32 (av1_2))))) (J46T55))) /\
 ((Zlength (J46T57)) = (CAP - vl )) /\
 (J46R56 = (app ((rv_vfmacc_vf_list (vl) (J46R36) (J46R24) ((bits32 (av2_2))))) (J46T57))) /\
 ((Zlength (J46T59)) = (CAP - vl )) /\
 (J46R58 = (app ((rv_vfmacc_vf_list (vl) (J46R38) (J46R26) ((bits32 (av2_2))))) (J46T59))) /\
 ((Zlength (J46T61)) = (CAP - vl )) /\
 (J46R60 = (app ((rv_vfmacc_vf_list (vl) (J46R40) (J46R24) ((bits32 (av3_2))))) (J46T61))) /\
 ((Zlength (J46T63)) = (CAP - vl )) /\
 (J46R62 = (app ((rv_vfmacc_vf_list (vl) (J46R42) (J46R26) ((bits32 (av3_2))))) (J46T63))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av3_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av3_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av3_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av3_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av3_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av3_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_3 (Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_3)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_3 (Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_3)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_3 (Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_3)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av3_3 (Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av3_3)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r4_tail_1 (CAP N0 KC0 nc k vl BW0 w:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av1_0 av2_0 av3_0 av0_1 av1_1 av2_1 av3_1:fp32) (V0_0 V1_0 V2_0 V3_0 J46R0 J46R2 J46R4 J46R6 J46R8 J46R10:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9 J46T11:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vfmacc_vf_list (vl) (V1_0) (J46R0) ((bits32 (av1_0))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vfmacc_vf_list (vl) (V2_0) (J46R0) ((bits32 (av2_0))))) (J46T9))) /\
 ((Zlength (J46T11)) = (CAP - vl )) /\
 (J46R10 = (app ((rv_vfmacc_vf_list (vl) (V3_0) (J46R0) ((bits32 (av3_0))))) (J46T11))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av3_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av3_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av3_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av3_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r4_tail_2 (CAP N0 KC0 nc k vl BW0 w:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av1_0 av2_0 av3_0 av0_1 av1_1 av2_1 av3_1 av0_2 av1_2 av2_2 av3_2:fp32) (V0_0 V1_0 V2_0 V3_0 J46R0 J46R2 J46R4 J46R6 J46R8 J46R10 J46R12 J46R14 J46R16 J46R18 J46R20:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9 J46T11 J46T13 J46T15 J46T17 J46T19 J46T21:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vfmacc_vf_list (vl) (V1_0) (J46R0) ((bits32 (av1_0))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vfmacc_vf_list (vl) (V2_0) (J46R0) ((bits32 (av2_0))))) (J46T9))) /\
 ((Zlength (J46T11)) = (CAP - vl )) /\
 (J46R10 = (app ((rv_vfmacc_vf_list (vl) (V3_0) (J46R0) ((bits32 (av3_0))))) (J46T11))) /\
 ((Zlength (J46T13)) = (CAP - vl )) /\
 (J46R12 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 16 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T13))) /\
 ((Zlength (J46T15)) = (CAP - vl )) /\
 (J46R14 = (app ((rv_vfmacc_vf_list (vl) (J46R4) (J46R2) ((bits32 (av0_1))))) (J46T15))) /\
 ((Zlength (J46T17)) = (CAP - vl )) /\
 (J46R16 = (app ((rv_vfmacc_vf_list (vl) (J46R6) (J46R2) ((bits32 (av1_1))))) (J46T17))) /\
 ((Zlength (J46T19)) = (CAP - vl )) /\
 (J46R18 = (app ((rv_vfmacc_vf_list (vl) (J46R8) (J46R2) ((bits32 (av2_1))))) (J46T19))) /\
 ((Zlength (J46T21)) = (CAP - vl )) /\
 (J46R20 = (app ((rv_vfmacc_vf_list (vl) (J46R10) (J46R2) ((bits32 (av3_1))))) (J46T21))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av3_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av3_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av3_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av3_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av3_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av3_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r4_tail_3 (CAP N0 KC0 nc k vl BW0 w:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av1_0 av2_0 av3_0 av0_1 av1_1 av2_1 av3_1 av0_2 av1_2 av2_2 av3_2 av0_3 av1_3 av2_3 av3_3:fp32) (V0_0 V1_0 V2_0 V3_0 J46R0 J46R2 J46R4 J46R6 J46R8 J46R10 J46R12 J46R14 J46R16 J46R18 J46R20 J46R22 J46R24 J46R26 J46R28 J46R30:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9 J46T11 J46T13 J46T15 J46T17 J46T19 J46T21 J46T23 J46T25 J46T27 J46T29 J46T31:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vfmacc_vf_list (vl) (V1_0) (J46R0) ((bits32 (av1_0))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vfmacc_vf_list (vl) (V2_0) (J46R0) ((bits32 (av2_0))))) (J46T9))) /\
 ((Zlength (J46T11)) = (CAP - vl )) /\
 (J46R10 = (app ((rv_vfmacc_vf_list (vl) (V3_0) (J46R0) ((bits32 (av3_0))))) (J46T11))) /\
 ((Zlength (J46T13)) = (CAP - vl )) /\
 (J46R12 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 16 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T13))) /\
 ((Zlength (J46T15)) = (CAP - vl )) /\
 (J46R14 = (app ((rv_vfmacc_vf_list (vl) (J46R4) (J46R2) ((bits32 (av0_1))))) (J46T15))) /\
 ((Zlength (J46T17)) = (CAP - vl )) /\
 (J46R16 = (app ((rv_vfmacc_vf_list (vl) (J46R6) (J46R2) ((bits32 (av1_1))))) (J46T17))) /\
 ((Zlength (J46T19)) = (CAP - vl )) /\
 (J46R18 = (app ((rv_vfmacc_vf_list (vl) (J46R8) (J46R2) ((bits32 (av2_1))))) (J46T19))) /\
 ((Zlength (J46T21)) = (CAP - vl )) /\
 (J46R20 = (app ((rv_vfmacc_vf_list (vl) (J46R10) (J46R2) ((bits32 (av3_1))))) (J46T21))) /\
 ((Zlength (J46T23)) = (CAP - vl )) /\
 (J46R22 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 24 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0)) )) (W))))))) (J46T23))) /\
 ((Zlength (J46T25)) = (CAP - vl )) /\
 (J46R24 = (app ((rv_vfmacc_vf_list (vl) (J46R14) (J46R12) ((bits32 (av0_2))))) (J46T25))) /\
 ((Zlength (J46T27)) = (CAP - vl )) /\
 (J46R26 = (app ((rv_vfmacc_vf_list (vl) (J46R16) (J46R12) ((bits32 (av1_2))))) (J46T27))) /\
 ((Zlength (J46T29)) = (CAP - vl )) /\
 (J46R28 = (app ((rv_vfmacc_vf_list (vl) (J46R18) (J46R12) ((bits32 (av2_2))))) (J46T29))) /\
 ((Zlength (J46T31)) = (CAP - vl )) /\
 (J46R30 = (app ((rv_vfmacc_vf_list (vl) (J46R20) (J46R12) ((bits32 (av3_2))))) (J46T31))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av3_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av3_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av3_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av3_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av3_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av3_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_3 (Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_3)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_3 (Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_3)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_3 (Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_3)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av3_3 (Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av3_3)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (3) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r3_main_1 (CAP N0 KC0 nc k vl BW0 w0 w1:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av1_0 av2_0 av0_1 av1_1 av2_1:fp32) (V0_0 V0_1 V1_0 V1_1 V2_0 V2_1 J46R0 J46R2 J46R4 J46R6 J46R8 J46R10 J46R12 J46R14 J46R16 J46R18:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9 J46T11 J46T13 J46T15 J46T17 J46T19:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w0 - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist (((w1 - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 8 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T9))) /\
 ((Zlength (J46T11)) = (CAP - vl )) /\
 (J46R10 = (app ((rv_vfmacc_vf_list (vl) (V0_1) (J46R2) ((bits32 (av0_0))))) (J46T11))) /\
 ((Zlength (J46T13)) = (CAP - vl )) /\
 (J46R12 = (app ((rv_vfmacc_vf_list (vl) (V1_0) (J46R0) ((bits32 (av1_0))))) (J46T13))) /\
 ((Zlength (J46T15)) = (CAP - vl )) /\
 (J46R14 = (app ((rv_vfmacc_vf_list (vl) (V1_1) (J46R2) ((bits32 (av1_0))))) (J46T15))) /\
 ((Zlength (J46T17)) = (CAP - vl )) /\
 (J46R16 = (app ((rv_vfmacc_vf_list (vl) (V2_0) (J46R0) ((bits32 (av2_0))))) (J46T17))) /\
 ((Zlength (J46T19)) = (CAP - vl )) /\
 (J46R18 = (app ((rv_vfmacc_vf_list (vl) (V2_1) (J46R2) ((bits32 (av2_0))))) (J46T19))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r3_main_2 (CAP N0 KC0 nc k vl BW0 w0 w1:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av1_0 av2_0 av0_1 av1_1 av2_1 av0_2 av1_2 av2_2:fp32) (V0_0 V0_1 V1_0 V1_1 V2_0 V2_1 J46R0 J46R2 J46R4 J46R6 J46R8 J46R10 J46R12 J46R14 J46R16 J46R18 J46R20 J46R22 J46R24 J46R26 J46R28 J46R30 J46R32 J46R34:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9 J46T11 J46T13 J46T15 J46T17 J46T19 J46T21 J46T23 J46T25 J46T27 J46T29 J46T31 J46T33 J46T35:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w0 - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist (((w1 - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 8 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T9))) /\
 ((Zlength (J46T11)) = (CAP - vl )) /\
 (J46R10 = (app ((rv_vfmacc_vf_list (vl) (V0_1) (J46R2) ((bits32 (av0_0))))) (J46T11))) /\
 ((Zlength (J46T13)) = (CAP - vl )) /\
 (J46R12 = (app ((rv_vfmacc_vf_list (vl) (V1_0) (J46R0) ((bits32 (av1_0))))) (J46T13))) /\
 ((Zlength (J46T15)) = (CAP - vl )) /\
 (J46R14 = (app ((rv_vfmacc_vf_list (vl) (V1_1) (J46R2) ((bits32 (av1_0))))) (J46T15))) /\
 ((Zlength (J46T17)) = (CAP - vl )) /\
 (J46R16 = (app ((rv_vfmacc_vf_list (vl) (V2_0) (J46R0) ((bits32 (av2_0))))) (J46T17))) /\
 ((Zlength (J46T19)) = (CAP - vl )) /\
 (J46R18 = (app ((rv_vfmacc_vf_list (vl) (V2_1) (J46R2) ((bits32 (av2_0))))) (J46T19))) /\
 ((Zlength (J46T21)) = (CAP - vl )) /\
 (J46R20 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 16 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T21))) /\
 ((Zlength (J46T23)) = (CAP - vl )) /\
 (J46R22 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 16 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T23))) /\
 ((Zlength (J46T25)) = (CAP - vl )) /\
 (J46R24 = (app ((rv_vfmacc_vf_list (vl) (J46R8) (J46R4) ((bits32 (av0_1))))) (J46T25))) /\
 ((Zlength (J46T27)) = (CAP - vl )) /\
 (J46R26 = (app ((rv_vfmacc_vf_list (vl) (J46R10) (J46R6) ((bits32 (av0_1))))) (J46T27))) /\
 ((Zlength (J46T29)) = (CAP - vl )) /\
 (J46R28 = (app ((rv_vfmacc_vf_list (vl) (J46R12) (J46R4) ((bits32 (av1_1))))) (J46T29))) /\
 ((Zlength (J46T31)) = (CAP - vl )) /\
 (J46R30 = (app ((rv_vfmacc_vf_list (vl) (J46R14) (J46R6) ((bits32 (av1_1))))) (J46T31))) /\
 ((Zlength (J46T33)) = (CAP - vl )) /\
 (J46R32 = (app ((rv_vfmacc_vf_list (vl) (J46R16) (J46R4) ((bits32 (av2_1))))) (J46T33))) /\
 ((Zlength (J46T35)) = (CAP - vl )) /\
 (J46R34 = (app ((rv_vfmacc_vf_list (vl) (J46R18) (J46R6) ((bits32 (av2_1))))) (J46T35))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r3_main_3 (CAP N0 KC0 nc k vl BW0 w0 w1:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av1_0 av2_0 av0_1 av1_1 av2_1 av0_2 av1_2 av2_2 av0_3 av1_3 av2_3:fp32) (V0_0 V0_1 V1_0 V1_1 V2_0 V2_1 J46R0 J46R2 J46R4 J46R6 J46R8 J46R10 J46R12 J46R14 J46R16 J46R18 J46R20 J46R22 J46R24 J46R26 J46R28 J46R30 J46R32 J46R34 J46R36 J46R38 J46R40 J46R42 J46R44 J46R46 J46R48 J46R50:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9 J46T11 J46T13 J46T15 J46T17 J46T19 J46T21 J46T23 J46T25 J46T27 J46T29 J46T31 J46T33 J46T35 J46T37 J46T39 J46T41 J46T43 J46T45 J46T47 J46T49 J46T51:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w0 - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist (((w1 - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 8 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T9))) /\
 ((Zlength (J46T11)) = (CAP - vl )) /\
 (J46R10 = (app ((rv_vfmacc_vf_list (vl) (V0_1) (J46R2) ((bits32 (av0_0))))) (J46T11))) /\
 ((Zlength (J46T13)) = (CAP - vl )) /\
 (J46R12 = (app ((rv_vfmacc_vf_list (vl) (V1_0) (J46R0) ((bits32 (av1_0))))) (J46T13))) /\
 ((Zlength (J46T15)) = (CAP - vl )) /\
 (J46R14 = (app ((rv_vfmacc_vf_list (vl) (V1_1) (J46R2) ((bits32 (av1_0))))) (J46T15))) /\
 ((Zlength (J46T17)) = (CAP - vl )) /\
 (J46R16 = (app ((rv_vfmacc_vf_list (vl) (V2_0) (J46R0) ((bits32 (av2_0))))) (J46T17))) /\
 ((Zlength (J46T19)) = (CAP - vl )) /\
 (J46R18 = (app ((rv_vfmacc_vf_list (vl) (V2_1) (J46R2) ((bits32 (av2_0))))) (J46T19))) /\
 ((Zlength (J46T21)) = (CAP - vl )) /\
 (J46R20 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 16 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T21))) /\
 ((Zlength (J46T23)) = (CAP - vl )) /\
 (J46R22 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 16 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T23))) /\
 ((Zlength (J46T25)) = (CAP - vl )) /\
 (J46R24 = (app ((rv_vfmacc_vf_list (vl) (J46R8) (J46R4) ((bits32 (av0_1))))) (J46T25))) /\
 ((Zlength (J46T27)) = (CAP - vl )) /\
 (J46R26 = (app ((rv_vfmacc_vf_list (vl) (J46R10) (J46R6) ((bits32 (av0_1))))) (J46T27))) /\
 ((Zlength (J46T29)) = (CAP - vl )) /\
 (J46R28 = (app ((rv_vfmacc_vf_list (vl) (J46R12) (J46R4) ((bits32 (av1_1))))) (J46T29))) /\
 ((Zlength (J46T31)) = (CAP - vl )) /\
 (J46R30 = (app ((rv_vfmacc_vf_list (vl) (J46R14) (J46R6) ((bits32 (av1_1))))) (J46T31))) /\
 ((Zlength (J46T33)) = (CAP - vl )) /\
 (J46R32 = (app ((rv_vfmacc_vf_list (vl) (J46R16) (J46R4) ((bits32 (av2_1))))) (J46T33))) /\
 ((Zlength (J46T35)) = (CAP - vl )) /\
 (J46R34 = (app ((rv_vfmacc_vf_list (vl) (J46R18) (J46R6) ((bits32 (av2_1))))) (J46T35))) /\
 ((Zlength (J46T37)) = (CAP - vl )) /\
 (J46R36 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 24 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0)) )) (W))))))) (J46T37))) /\
 ((Zlength (J46T39)) = (CAP - vl )) /\
 (J46R38 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 24 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0)) )) (W))))))) (J46T39))) /\
 ((Zlength (J46T41)) = (CAP - vl )) /\
 (J46R40 = (app ((rv_vfmacc_vf_list (vl) (J46R24) (J46R20) ((bits32 (av0_2))))) (J46T41))) /\
 ((Zlength (J46T43)) = (CAP - vl )) /\
 (J46R42 = (app ((rv_vfmacc_vf_list (vl) (J46R26) (J46R22) ((bits32 (av0_2))))) (J46T43))) /\
 ((Zlength (J46T45)) = (CAP - vl )) /\
 (J46R44 = (app ((rv_vfmacc_vf_list (vl) (J46R28) (J46R20) ((bits32 (av1_2))))) (J46T45))) /\
 ((Zlength (J46T47)) = (CAP - vl )) /\
 (J46R46 = (app ((rv_vfmacc_vf_list (vl) (J46R30) (J46R22) ((bits32 (av1_2))))) (J46T47))) /\
 ((Zlength (J46T49)) = (CAP - vl )) /\
 (J46R48 = (app ((rv_vfmacc_vf_list (vl) (J46R32) (J46R20) ((bits32 (av2_2))))) (J46T49))) /\
 ((Zlength (J46T51)) = (CAP - vl )) /\
 (J46R50 = (app ((rv_vfmacc_vf_list (vl) (J46R34) (J46R22) ((bits32 (av2_2))))) (J46T51))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_3 (Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_3)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_3 (Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_3)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_3 (Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_3)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r3_tail_1 (CAP N0 KC0 nc k vl BW0 w:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av1_0 av2_0 av0_1 av1_1 av2_1:fp32) (V0_0 V1_0 V2_0 J46R0 J46R2 J46R4 J46R6 J46R8:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vfmacc_vf_list (vl) (V1_0) (J46R0) ((bits32 (av1_0))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vfmacc_vf_list (vl) (V2_0) (J46R0) ((bits32 (av2_0))))) (J46T9))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r3_tail_2 (CAP N0 KC0 nc k vl BW0 w:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av1_0 av2_0 av0_1 av1_1 av2_1 av0_2 av1_2 av2_2:fp32) (V0_0 V1_0 V2_0 J46R0 J46R2 J46R4 J46R6 J46R8 J46R10 J46R12 J46R14 J46R16:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9 J46T11 J46T13 J46T15 J46T17:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vfmacc_vf_list (vl) (V1_0) (J46R0) ((bits32 (av1_0))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vfmacc_vf_list (vl) (V2_0) (J46R0) ((bits32 (av2_0))))) (J46T9))) /\
 ((Zlength (J46T11)) = (CAP - vl )) /\
 (J46R10 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 16 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T11))) /\
 ((Zlength (J46T13)) = (CAP - vl )) /\
 (J46R12 = (app ((rv_vfmacc_vf_list (vl) (J46R4) (J46R2) ((bits32 (av0_1))))) (J46T13))) /\
 ((Zlength (J46T15)) = (CAP - vl )) /\
 (J46R14 = (app ((rv_vfmacc_vf_list (vl) (J46R6) (J46R2) ((bits32 (av1_1))))) (J46T15))) /\
 ((Zlength (J46T17)) = (CAP - vl )) /\
 (J46R16 = (app ((rv_vfmacc_vf_list (vl) (J46R8) (J46R2) ((bits32 (av2_1))))) (J46T17))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r3_tail_3 (CAP N0 KC0 nc k vl BW0 w:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av1_0 av2_0 av0_1 av1_1 av2_1 av0_2 av1_2 av2_2 av0_3 av1_3 av2_3:fp32) (V0_0 V1_0 V2_0 J46R0 J46R2 J46R4 J46R6 J46R8 J46R10 J46R12 J46R14 J46R16 J46R18 J46R20 J46R22 J46R24:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9 J46T11 J46T13 J46T15 J46T17 J46T19 J46T21 J46T23 J46T25:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vfmacc_vf_list (vl) (V1_0) (J46R0) ((bits32 (av1_0))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vfmacc_vf_list (vl) (V2_0) (J46R0) ((bits32 (av2_0))))) (J46T9))) /\
 ((Zlength (J46T11)) = (CAP - vl )) /\
 (J46R10 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 16 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T11))) /\
 ((Zlength (J46T13)) = (CAP - vl )) /\
 (J46R12 = (app ((rv_vfmacc_vf_list (vl) (J46R4) (J46R2) ((bits32 (av0_1))))) (J46T13))) /\
 ((Zlength (J46T15)) = (CAP - vl )) /\
 (J46R14 = (app ((rv_vfmacc_vf_list (vl) (J46R6) (J46R2) ((bits32 (av1_1))))) (J46T15))) /\
 ((Zlength (J46T17)) = (CAP - vl )) /\
 (J46R16 = (app ((rv_vfmacc_vf_list (vl) (J46R8) (J46R2) ((bits32 (av2_1))))) (J46T17))) /\
 ((Zlength (J46T19)) = (CAP - vl )) /\
 (J46R18 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 24 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0)) )) (W))))))) (J46T19))) /\
 ((Zlength (J46T21)) = (CAP - vl )) /\
 (J46R20 = (app ((rv_vfmacc_vf_list (vl) (J46R12) (J46R10) ((bits32 (av0_2))))) (J46T21))) /\
 ((Zlength (J46T23)) = (CAP - vl )) /\
 (J46R22 = (app ((rv_vfmacc_vf_list (vl) (J46R14) (J46R10) ((bits32 (av1_2))))) (J46T23))) /\
 ((Zlength (J46T25)) = (CAP - vl )) /\
 (J46R24 = (app ((rv_vfmacc_vf_list (vl) (J46R16) (J46R10) ((bits32 (av2_2))))) (J46T25))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_3 (Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_3)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_3 (Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_3)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av2_3 (Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av2_3)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (2) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r2_main_1 (CAP N0 KC0 nc k vl BW0 w0 w1:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av1_0 av0_1 av1_1:fp32) (V0_0 V0_1 V1_0 V1_1 J46R0 J46R2 J46R4 J46R6 J46R8 J46R10 J46R12 J46R14:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9 J46T11 J46T13 J46T15:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w0 - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist (((w1 - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 8 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T9))) /\
 ((Zlength (J46T11)) = (CAP - vl )) /\
 (J46R10 = (app ((rv_vfmacc_vf_list (vl) (V0_1) (J46R2) ((bits32 (av0_0))))) (J46T11))) /\
 ((Zlength (J46T13)) = (CAP - vl )) /\
 (J46R12 = (app ((rv_vfmacc_vf_list (vl) (V1_0) (J46R0) ((bits32 (av1_0))))) (J46T13))) /\
 ((Zlength (J46T15)) = (CAP - vl )) /\
 (J46R14 = (app ((rv_vfmacc_vf_list (vl) (V1_1) (J46R2) ((bits32 (av1_0))))) (J46T15))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r2_main_2 (CAP N0 KC0 nc k vl BW0 w0 w1:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av1_0 av0_1 av1_1 av0_2 av1_2:fp32) (V0_0 V0_1 V1_0 V1_1 J46R0 J46R2 J46R4 J46R6 J46R8 J46R10 J46R12 J46R14 J46R16 J46R18 J46R20 J46R22 J46R24 J46R26:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9 J46T11 J46T13 J46T15 J46T17 J46T19 J46T21 J46T23 J46T25 J46T27:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w0 - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist (((w1 - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 8 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T9))) /\
 ((Zlength (J46T11)) = (CAP - vl )) /\
 (J46R10 = (app ((rv_vfmacc_vf_list (vl) (V0_1) (J46R2) ((bits32 (av0_0))))) (J46T11))) /\
 ((Zlength (J46T13)) = (CAP - vl )) /\
 (J46R12 = (app ((rv_vfmacc_vf_list (vl) (V1_0) (J46R0) ((bits32 (av1_0))))) (J46T13))) /\
 ((Zlength (J46T15)) = (CAP - vl )) /\
 (J46R14 = (app ((rv_vfmacc_vf_list (vl) (V1_1) (J46R2) ((bits32 (av1_0))))) (J46T15))) /\
 ((Zlength (J46T17)) = (CAP - vl )) /\
 (J46R16 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 16 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T17))) /\
 ((Zlength (J46T19)) = (CAP - vl )) /\
 (J46R18 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 16 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T19))) /\
 ((Zlength (J46T21)) = (CAP - vl )) /\
 (J46R20 = (app ((rv_vfmacc_vf_list (vl) (J46R8) (J46R4) ((bits32 (av0_1))))) (J46T21))) /\
 ((Zlength (J46T23)) = (CAP - vl )) /\
 (J46R22 = (app ((rv_vfmacc_vf_list (vl) (J46R10) (J46R6) ((bits32 (av0_1))))) (J46T23))) /\
 ((Zlength (J46T25)) = (CAP - vl )) /\
 (J46R24 = (app ((rv_vfmacc_vf_list (vl) (J46R12) (J46R4) ((bits32 (av1_1))))) (J46T25))) /\
 ((Zlength (J46T27)) = (CAP - vl )) /\
 (J46R26 = (app ((rv_vfmacc_vf_list (vl) (J46R14) (J46R6) ((bits32 (av1_1))))) (J46T27))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r2_main_3 (CAP N0 KC0 nc k vl BW0 w0 w1:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av1_0 av0_1 av1_1 av0_2 av1_2 av0_3 av1_3:fp32) (V0_0 V0_1 V1_0 V1_1 J46R0 J46R2 J46R4 J46R6 J46R8 J46R10 J46R12 J46R14 J46R16 J46R18 J46R20 J46R22 J46R24 J46R26 J46R28 J46R30 J46R32 J46R34 J46R36 J46R38:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9 J46T11 J46T13 J46T15 J46T17 J46T19 J46T21 J46T23 J46T25 J46T27 J46T29 J46T31 J46T33 J46T35 J46T37 J46T39:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w0 - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist (((w1 - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 8 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T9))) /\
 ((Zlength (J46T11)) = (CAP - vl )) /\
 (J46R10 = (app ((rv_vfmacc_vf_list (vl) (V0_1) (J46R2) ((bits32 (av0_0))))) (J46T11))) /\
 ((Zlength (J46T13)) = (CAP - vl )) /\
 (J46R12 = (app ((rv_vfmacc_vf_list (vl) (V1_0) (J46R0) ((bits32 (av1_0))))) (J46T13))) /\
 ((Zlength (J46T15)) = (CAP - vl )) /\
 (J46R14 = (app ((rv_vfmacc_vf_list (vl) (V1_1) (J46R2) ((bits32 (av1_0))))) (J46T15))) /\
 ((Zlength (J46T17)) = (CAP - vl )) /\
 (J46R16 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 16 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T17))) /\
 ((Zlength (J46T19)) = (CAP - vl )) /\
 (J46R18 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 16 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T19))) /\
 ((Zlength (J46T21)) = (CAP - vl )) /\
 (J46R20 = (app ((rv_vfmacc_vf_list (vl) (J46R8) (J46R4) ((bits32 (av0_1))))) (J46T21))) /\
 ((Zlength (J46T23)) = (CAP - vl )) /\
 (J46R22 = (app ((rv_vfmacc_vf_list (vl) (J46R10) (J46R6) ((bits32 (av0_1))))) (J46T23))) /\
 ((Zlength (J46T25)) = (CAP - vl )) /\
 (J46R24 = (app ((rv_vfmacc_vf_list (vl) (J46R12) (J46R4) ((bits32 (av1_1))))) (J46T25))) /\
 ((Zlength (J46T27)) = (CAP - vl )) /\
 (J46R26 = (app ((rv_vfmacc_vf_list (vl) (J46R14) (J46R6) ((bits32 (av1_1))))) (J46T27))) /\
 ((Zlength (J46T29)) = (CAP - vl )) /\
 (J46R28 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 24 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0)) )) (W))))))) (J46T29))) /\
 ((Zlength (J46T31)) = (CAP - vl )) /\
 (J46R30 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 24 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0)) )) (W))))))) (J46T31))) /\
 ((Zlength (J46T33)) = (CAP - vl )) /\
 (J46R32 = (app ((rv_vfmacc_vf_list (vl) (J46R20) (J46R16) ((bits32 (av0_2))))) (J46T33))) /\
 ((Zlength (J46T35)) = (CAP - vl )) /\
 (J46R34 = (app ((rv_vfmacc_vf_list (vl) (J46R22) (J46R18) ((bits32 (av0_2))))) (J46T35))) /\
 ((Zlength (J46T37)) = (CAP - vl )) /\
 (J46R36 = (app ((rv_vfmacc_vf_list (vl) (J46R24) (J46R16) ((bits32 (av1_2))))) (J46T37))) /\
 ((Zlength (J46T39)) = (CAP - vl )) /\
 (J46R38 = (app ((rv_vfmacc_vf_list (vl) (J46R26) (J46R18) ((bits32 (av1_2))))) (J46T39))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_3 (Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_3)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_3 (Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_3)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r2_tail_1 (CAP N0 KC0 nc k vl BW0 w:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av1_0 av0_1 av1_1:fp32) (V0_0 V1_0 J46R0 J46R2 J46R4 J46R6:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vfmacc_vf_list (vl) (V1_0) (J46R0) ((bits32 (av1_0))))) (J46T7))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r2_tail_2 (CAP N0 KC0 nc k vl BW0 w:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av1_0 av0_1 av1_1 av0_2 av1_2:fp32) (V0_0 V1_0 J46R0 J46R2 J46R4 J46R6 J46R8 J46R10 J46R12:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9 J46T11 J46T13:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vfmacc_vf_list (vl) (V1_0) (J46R0) ((bits32 (av1_0))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 16 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T9))) /\
 ((Zlength (J46T11)) = (CAP - vl )) /\
 (J46R10 = (app ((rv_vfmacc_vf_list (vl) (J46R4) (J46R2) ((bits32 (av0_1))))) (J46T11))) /\
 ((Zlength (J46T13)) = (CAP - vl )) /\
 (J46R12 = (app ((rv_vfmacc_vf_list (vl) (J46R6) (J46R2) ((bits32 (av1_1))))) (J46T13))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r2_tail_3 (CAP N0 KC0 nc k vl BW0 w:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av1_0 av0_1 av1_1 av0_2 av1_2 av0_3 av1_3:fp32) (V0_0 V1_0 J46R0 J46R2 J46R4 J46R6 J46R8 J46R10 J46R12 J46R14 J46R16 J46R18:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9 J46T11 J46T13 J46T15 J46T17 J46T19:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vfmacc_vf_list (vl) (V1_0) (J46R0) ((bits32 (av1_0))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 16 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T9))) /\
 ((Zlength (J46T11)) = (CAP - vl )) /\
 (J46R10 = (app ((rv_vfmacc_vf_list (vl) (J46R4) (J46R2) ((bits32 (av0_1))))) (J46T11))) /\
 ((Zlength (J46T13)) = (CAP - vl )) /\
 (J46R12 = (app ((rv_vfmacc_vf_list (vl) (J46R6) (J46R2) ((bits32 (av1_1))))) (J46T13))) /\
 ((Zlength (J46T15)) = (CAP - vl )) /\
 (J46R14 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 24 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0)) )) (W))))))) (J46T15))) /\
 ((Zlength (J46T17)) = (CAP - vl )) /\
 (J46R16 = (app ((rv_vfmacc_vf_list (vl) (J46R10) (J46R8) ((bits32 (av0_2))))) (J46T17))) /\
 ((Zlength (J46T19)) = (CAP - vl )) /\
 (J46R18 = (app ((rv_vfmacc_vf_list (vl) (J46R12) (J46R8) ((bits32 (av1_2))))) (J46T19))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_3 (Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_3)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av1_3 (Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av1_3)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (1) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r1_main_1 (CAP N0 KC0 nc k vl BW0 w0 w1:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av0_1:fp32) (V0_0 V0_1 J46R0 J46R2 J46R4 J46R6 J46R8 J46R10:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9 J46T11:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w0 - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist (((w1 - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 8 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T9))) /\
 ((Zlength (J46T11)) = (CAP - vl )) /\
 (J46R10 = (app ((rv_vfmacc_vf_list (vl) (V0_1) (J46R2) ((bits32 (av0_0))))) (J46T11))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r1_main_2 (CAP N0 KC0 nc k vl BW0 w0 w1:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av0_1 av0_2:fp32) (V0_0 V0_1 J46R0 J46R2 J46R4 J46R6 J46R8 J46R10 J46R12 J46R14 J46R16 J46R18:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9 J46T11 J46T13 J46T15 J46T17 J46T19:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w0 - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist (((w1 - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 8 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T9))) /\
 ((Zlength (J46T11)) = (CAP - vl )) /\
 (J46R10 = (app ((rv_vfmacc_vf_list (vl) (V0_1) (J46R2) ((bits32 (av0_0))))) (J46T11))) /\
 ((Zlength (J46T13)) = (CAP - vl )) /\
 (J46R12 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 16 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T13))) /\
 ((Zlength (J46T15)) = (CAP - vl )) /\
 (J46R14 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 16 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T15))) /\
 ((Zlength (J46T17)) = (CAP - vl )) /\
 (J46R16 = (app ((rv_vfmacc_vf_list (vl) (J46R8) (J46R4) ((bits32 (av0_1))))) (J46T17))) /\
 ((Zlength (J46T19)) = (CAP - vl )) /\
 (J46R18 = (app ((rv_vfmacc_vf_list (vl) (J46R10) (J46R6) ((bits32 (av0_1))))) (J46T19))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r1_main_3 (CAP N0 KC0 nc k vl BW0 w0 w1:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av0_1 av0_2 av0_3:fp32) (V0_0 V0_1 J46R0 J46R2 J46R4 J46R6 J46R8 J46R10 J46R12 J46R14 J46R16 J46R18 J46R20 J46R22 J46R24 J46R26:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9 J46T11 J46T13 J46T15 J46T17 J46T19 J46T21 J46T23 J46T25 J46T27:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w0 - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist (((w1 - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 8 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T9))) /\
 ((Zlength (J46T11)) = (CAP - vl )) /\
 (J46R10 = (app ((rv_vfmacc_vf_list (vl) (V0_1) (J46R2) ((bits32 (av0_0))))) (J46T11))) /\
 ((Zlength (J46T13)) = (CAP - vl )) /\
 (J46R12 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 16 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T13))) /\
 ((Zlength (J46T15)) = (CAP - vl )) /\
 (J46R14 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 16 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T15))) /\
 ((Zlength (J46T17)) = (CAP - vl )) /\
 (J46R16 = (app ((rv_vfmacc_vf_list (vl) (J46R8) (J46R4) ((bits32 (av0_1))))) (J46T17))) /\
 ((Zlength (J46T19)) = (CAP - vl )) /\
 (J46R18 = (app ((rv_vfmacc_vf_list (vl) (J46R10) (J46R6) ((bits32 (av0_1))))) (J46T19))) /\
 ((Zlength (J46T21)) = (CAP - vl )) /\
 (J46R20 = (app ((rv_vle_f32_list (vl) ((sublist ((((w0 + (4 * 24 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0)) )) (W))))))) (J46T21))) /\
 ((Zlength (J46T23)) = (CAP - vl )) /\
 (J46R22 = (app ((rv_vle_f32_list (vl) ((sublist ((((w1 + (4 * 24 ) ) - (BW0 + (32 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) ) ) ÷ 4 )) ((Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0))) ((sublist ((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) )) (((8 * (((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) + (Znth ((((((((N0 - nc ) ÷ 8 ) + 1 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0)) )) (W))))))) (J46T23))) /\
 ((Zlength (J46T25)) = (CAP - vl )) /\
 (J46R24 = (app ((rv_vfmacc_vf_list (vl) (J46R16) (J46R12) ((bits32 (av0_2))))) (J46T25))) /\
 ((Zlength (J46T27)) = (CAP - vl )) /\
 (J46R26 = (app ((rv_vfmacc_vf_list (vl) (J46R18) (J46R14) ((bits32 (av0_2))))) (J46T27))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_3 (Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_3)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r1_tail_1 (CAP N0 KC0 nc k vl BW0 w:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av0_1:fp32) (V0_0 J46R0 J46R2 J46R4:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T5))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r1_tail_2 (CAP N0 KC0 nc k vl BW0 w:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av0_1 av0_2:fp32) (V0_0 J46R0 J46R2 J46R4 J46R6 J46R8:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 16 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vfmacc_vf_list (vl) (J46R4) (J46R2) ((bits32 (av0_1))))) (J46T9))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))).

Definition native_h46_r1_tail_3 (CAP N0 KC0 nc k vl BW0 w:Z) (A:list (list fp32)) (W:list fp32) (M:list Z) (av0_0 av0_1 av0_2 av0_3:fp32) (V0_0 J46R0 J46R2 J46R4 J46R6 J46R8 J46R10 J46R12:list Z) : Prop :=
 exists (J46T1 J46T3 J46T5 J46T7 J46T9 J46T11 J46T13:list Z),
 ((Zlength (J46T1)) = (CAP - vl )) /\
 (J46R0 = (app ((rv_vle_f32_list (vl) ((sublist (((w - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 0 )) (M) (0)) )) (W))))))) (J46T1))) /\
 ((Zlength (J46T3)) = (CAP - vl )) /\
 (J46R2 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 8 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 1 )) (M) (0)) )) (W))))))) (J46T3))) /\
 ((Zlength (J46T5)) = (CAP - vl )) /\
 (J46R4 = (app ((rv_vfmacc_vf_list (vl) (V0_0) (J46R0) ((bits32 (av0_0))))) (J46T5))) /\
 ((Zlength (J46T7)) = (CAP - vl )) /\
 (J46R6 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 16 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 2 )) (M) (0)) )) (W))))))) (J46T7))) /\
 ((Zlength (J46T9)) = (CAP - vl )) /\
 (J46R8 = (app ((rv_vfmacc_vf_list (vl) (J46R4) (J46R2) ((bits32 (av0_1))))) (J46T9))) /\
 ((Zlength (J46T11)) = (CAP - vl )) /\
 (J46R10 = (app ((rv_vle_f32_list (vl) ((sublist ((((w + (4 * 24 ) ) - (BW0 + (32 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) ) ) ÷ 4 )) ((Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0))) ((sublist ((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) )) (((8 * ((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 ) ) + (Znth (((((((N0 - nc ) ÷ 8 ) * ((KC0 ÷ 4 ) + 1 ) ) + 1 ) + ((KC0 - k ) ÷ 4 ) ) + 3 )) (M) (0)) )) (W))))))) (J46T11))) /\
 ((Zlength (J46T13)) = (CAP - vl )) /\
 (J46R12 = (app ((rv_vfmacc_vf_list (vl) (J46R8) (J46R6) ((bits32 (av0_2))))) (J46T13))) /\
 (fp32_eq av0_0 (Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_0)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 0 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_1 (Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_1)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 1 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_2 (Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_2)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 2 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))) /\
 (fp32_eq av0_3 (Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))) /\
 ((bits32 (av0_3)) = (bits32 ((Znth ((((KC0 - k ) ÷ 4 ) + 3 )) ((Znth (0) (A) ((@nil fp32)))) (fp32_zero))))).
Lemma equal_h46_r4_main_1 : @h46_r4_main_1 = @native_h46_r4_main_1.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r4_main_1.

Lemma equal_h46_r4_main_2 : @h46_r4_main_2 = @native_h46_r4_main_2.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r4_main_2.

Lemma equal_h46_r4_main_3 : @h46_r4_main_3 = @native_h46_r4_main_3.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r4_main_3.

Lemma equal_h46_r4_tail_1 : @h46_r4_tail_1 = @native_h46_r4_tail_1.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r4_tail_1.

Lemma equal_h46_r4_tail_2 : @h46_r4_tail_2 = @native_h46_r4_tail_2.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r4_tail_2.

Lemma equal_h46_r4_tail_3 : @h46_r4_tail_3 = @native_h46_r4_tail_3.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r4_tail_3.

Lemma equal_h46_r3_main_1 : @h46_r3_main_1 = @native_h46_r3_main_1.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r3_main_1.

Lemma equal_h46_r3_main_2 : @h46_r3_main_2 = @native_h46_r3_main_2.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r3_main_2.

Lemma equal_h46_r3_main_3 : @h46_r3_main_3 = @native_h46_r3_main_3.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r3_main_3.

Lemma equal_h46_r3_tail_1 : @h46_r3_tail_1 = @native_h46_r3_tail_1.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r3_tail_1.

Lemma equal_h46_r3_tail_2 : @h46_r3_tail_2 = @native_h46_r3_tail_2.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r3_tail_2.

Lemma equal_h46_r3_tail_3 : @h46_r3_tail_3 = @native_h46_r3_tail_3.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r3_tail_3.

Lemma equal_h46_r2_main_1 : @h46_r2_main_1 = @native_h46_r2_main_1.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r2_main_1.

Lemma equal_h46_r2_main_2 : @h46_r2_main_2 = @native_h46_r2_main_2.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r2_main_2.

Lemma equal_h46_r2_main_3 : @h46_r2_main_3 = @native_h46_r2_main_3.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r2_main_3.

Lemma equal_h46_r2_tail_1 : @h46_r2_tail_1 = @native_h46_r2_tail_1.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r2_tail_1.

Lemma equal_h46_r2_tail_2 : @h46_r2_tail_2 = @native_h46_r2_tail_2.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r2_tail_2.

Lemma equal_h46_r2_tail_3 : @h46_r2_tail_3 = @native_h46_r2_tail_3.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r2_tail_3.

Lemma equal_h46_r1_main_1 : @h46_r1_main_1 = @native_h46_r1_main_1.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r1_main_1.

Lemma equal_h46_r1_main_2 : @h46_r1_main_2 = @native_h46_r1_main_2.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r1_main_2.

Lemma equal_h46_r1_main_3 : @h46_r1_main_3 = @native_h46_r1_main_3.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r1_main_3.

Lemma equal_h46_r1_tail_1 : @h46_r1_tail_1 = @native_h46_r1_tail_1.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r1_tail_1.

Lemma equal_h46_r1_tail_2 : @h46_r1_tail_2 = @native_h46_r1_tail_2.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r1_tail_2.

Lemma equal_h46_r1_tail_3 : @h46_r1_tail_3 = @native_h46_r1_tail_3.
Proof. reflexivity. Qed.
Print Assumptions equal_h46_r1_tail_3.
