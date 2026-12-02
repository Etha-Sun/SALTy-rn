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
Require Import NeonLib.NeonLib.
Require Import C03Gemm.OutputState.
Require Import NeonLib.NeonLib.
Require Import FloatIndirect.InputMapping C03Gemm.RowsHeap IgemmCursor.
Require Import C03Gemm.KernelSpec C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress IgemmModel.
Require Import RvvVector RvvOriginalVector IgemmConditions.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.


Require Import C03Msg33Rvv512.unit_goal C03Msg33Rvv512.Layouts C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03Msg27Support.AddressEq.

Require Import C03Msg27Support.EntryFacts C03Msg27Support.RvvPacked C03Msg29bSupport.IgemmBounds.
Ltac rvv_head t := lazymatch t with ?f ?x=>rvv_head f|_=>constr:(t)end.
Ltac rvv_list_head h := first[constr_eq h rv_vfmacc_vf_list|constr_eq h rv_vle_f32_list|constr_eq h rv_vfmin_vv_list|constr_eq h rv_vfmax_vv_list].
Ltac abstract_rvv_values :=
 repeat multimatch goal with |-context[app ?x ?t]=>let h:=rvv_head x in rvv_list_head h;
  let V:=fresh "RememberedVector"in let E:=fresh "VectorEquation"in remember(app x t)as V eqn:E in *;clear E end;
 repeat multimatch goal with |-context[rv_vfmv_v_f_list ?n ?f]=>
  let V:=fresh "RememberedBound"in let E:=fresh "BoundEquation"in remember(rv_vfmv_v_f_list n f)as V eqn:E in *;clear E end.
Lemma proof_of_test_rvv_entail_wit_2:C03Msg33Rvv512.unit_goal.test_rvv_entail_wit_2.
Proof. unfold C03Msg33Rvv512.unit_goal.test_rvv_entail_wit_2;lazymatch goal with |-or _ _=>left|_=>idtac end;intros.
try subst kc_pre;try subst ks_pre;try subst nc_pre;try subst w_pre;try subst a_pre;try subst c_pre;try subst params_pre.
pose proof(Z.quot_pos KC 4 ltac:(lia)ltac:(lia))as HK.
pose proof(Z.quot_pos KS 8 ltac:(lia)ltac:(lia))as HE.
pose proof(Z.quot_le_lower_bound KS 8 1 ltac:(lia)ltac:(lia))as HEPos.
pose proof(Z.quot_le_lower_bound(N+7)8 1 ltac:(lia)ltac:(lia))as HPanels.
match goal with HV:vsl_ok ?cap vf4 |- _=>pose proof(C03Msg27Support.EntryFacts.vsl_small_exact cap vf4 8 HV ltac:(lia))as HV8 end.
rewrite HV8 in *.
match goal with HC:ig_cursor N (KC ÷ 4)(KS ÷ 8)BA BW BC nc BA w c |- _=>pose proof(ig_cursor_active N (KC ÷ 4)(KS ÷ 8)BA BW BC nc BA w c ltac:(lia)HC)as[HAlign[HAA[HCC HWW]]]end.
set(Depth:=(KS ÷ 8)*(KC ÷ 4))in *.
assert(HDepth:0<=Depth)by(unfold Depth;apply Z.mul_nonneg_nonneg;assumption).
rewrite(Z.quot_div_nonneg(N-nc)8)in * by lia.
rewrite(Z.quot_div_nonneg(N+7)8)in * by lia.
assert(HTile:tile_stride=8*(Depth+1))by assumption.
assert(HSpan:BW+4*((N+7)/8)*tile_stride<=UINT64_MAX)by(rewrite HTile;nia).
assert(HTilePos:0<tile_stride)by(rewrite HTile;lia).
assert(HBW:0<BW)by lia.
assert(HTileWord:0<=4*tile_stride<2^64)by(clear -HSpan HTilePos HPanels HBW;change UINT64_MAX with(2^64-1)in *;nia).
rewrite(unsigned_last_nbits_eq (2*tile_stride)64 ltac:(clear -HTileWord;lia))in *.
rewrite(unsigned_last_nbits_eq (3*tile_stride)64 ltac:(clear -HTileWord;lia))in *.
repeat multimatch goal with H : ?x = ?e |- _=>is_var x;let t:=type of x in constr_eq t Z;subst x end.
repeat rewrite sizeof_float in *;repeat rewrite sizeof_ptr in *.
qcp_zero_normalize.
repeat multimatch goal with |-context[Z.quot ?e 4]=>let E:=fresh in assert(E:e=0)by ring;rewrite E in *;repeat rewrite Z.quot_0_l in * by lia end.
qcp_zero_normalize;normalize_register_fields.
assert(HPanel:8*((N-nc)/8)=N-nc)by(pose proof(Z.div_mod(N-nc)8 ltac:(lia));lia).
match goal with |- ?P |-- _ =>
 let V3:=multimatch P with context[UIntArray.full ?p ?n ?V]=>lazymatch p with context["vacc3"]=>constr:(V)end end in
 let V2:=multimatch P with context[UIntArray.full ?p ?n ?V]=>lazymatch p with context["vacc2"]=>constr:(V)end end in
 let V1:=multimatch P with context[UIntArray.full ?p ?n ?V]=>lazymatch p with context["vacc1"]=>constr:(V)end end in
 let V0:=multimatch P with context[UIntArray.full ?p ?n ?V]=>lazymatch p with context["vacc0"]=>constr:(V)end end in
 Exists V3 V2 V1 V0
end.
assert(HB0:0<=((N-nc)/8+0)<GemmModel.panel_count N)by(unfold GemmModel.panel_count;pose proof(remaining_panel_group_bounds N nc 0 0 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia));rewrite(Z.quot_div_nonneg(N-nc)8)in * by lia;rewrite(Z.quot_div_nonneg(N+7)8)in * by lia;lia).
 match goal with HWF:packed_wf N Depth W ?Masks |- _=>pose proof(C03Msg27Support.RvvPacked.rvv_packed_bias_vec N Depth ((N-nc)/8+0) 0 8 (flat_inputs Blocks Refs (KC ÷ 4)) W Masks T_3 ltac:(lia)HDepth HB0 ltac:(lia)ltac:(lia)ltac:(lia)HWF)as HSeed0 end.
 replace(8*((N-nc)/8+0)+0)with(N-nc+0)in HSeed0 by lia.
assert(HB1:0<=((N-nc)/8+1)<GemmModel.panel_count N)by(unfold GemmModel.panel_count;pose proof(remaining_panel_group_bounds N nc 1 0 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia));rewrite(Z.quot_div_nonneg(N-nc)8)in * by lia;rewrite(Z.quot_div_nonneg(N+7)8)in * by lia;lia).
 match goal with HWF:packed_wf N Depth W ?Masks |- _=>pose proof(C03Msg27Support.RvvPacked.rvv_packed_bias_vec N Depth ((N-nc)/8+1) 0 8 (flat_inputs Blocks Refs (KC ÷ 4)) W Masks T_4 ltac:(lia)HDepth HB1 ltac:(lia)ltac:(lia)ltac:(lia)HWF)as HSeed1 end.
 replace(8*((N-nc)/8+1)+0)with(N-nc+8)in HSeed1 by lia.
assert(HB2:0<=((N-nc)/8+2)<GemmModel.panel_count N)by(unfold GemmModel.panel_count;pose proof(remaining_panel_group_bounds N nc 2 0 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia));rewrite(Z.quot_div_nonneg(N-nc)8)in * by lia;rewrite(Z.quot_div_nonneg(N+7)8)in * by lia;lia).
 match goal with HWF:packed_wf N Depth W ?Masks |- _=>pose proof(C03Msg27Support.RvvPacked.rvv_packed_bias_vec N Depth ((N-nc)/8+2) 0 8 (flat_inputs Blocks Refs (KC ÷ 4)) W Masks T_5 ltac:(lia)HDepth HB2 ltac:(lia)ltac:(lia)ltac:(lia)HWF)as HSeed2 end.
 replace(8*((N-nc)/8+2)+0)with(N-nc+16)in HSeed2 by lia.
assert(HB3:0<=((N-nc)/8+3)<GemmModel.panel_count N)by(unfold GemmModel.panel_count;pose proof(remaining_panel_group_bounds N nc 3 0 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia));rewrite(Z.quot_div_nonneg(N-nc)8)in * by lia;rewrite(Z.quot_div_nonneg(N+7)8)in * by lia;lia).
 match goal with HWF:packed_wf N Depth W ?Masks |- _=>pose proof(C03Msg27Support.RvvPacked.rvv_packed_bias_vec N Depth ((N-nc)/8+3) 0 8 (flat_inputs Blocks Refs (KC ÷ 4)) W Masks T_6 ltac:(lia)HDepth HB3 ltac:(lia)ltac:(lia)ltac:(lia)HWF)as HSeed3 end.
 replace(8*((N-nc)/8+3)+0)with(N-nc+24)in HSeed3 by lia.
qcp_zero_normalize;normalize_register_fields.
rewrite(Z.rem_mod_nonneg(N-nc)8)in * by lia.
abstract_rvv_values.
repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros.
- unfold derivable1,andp,coq_prop;intros;repeat first[assumption|reflexivity|apply conj];lazymatch goal with |-@eq Z _ _=>ring|_=>lia end.

- cancel_checked.
 Qed.
