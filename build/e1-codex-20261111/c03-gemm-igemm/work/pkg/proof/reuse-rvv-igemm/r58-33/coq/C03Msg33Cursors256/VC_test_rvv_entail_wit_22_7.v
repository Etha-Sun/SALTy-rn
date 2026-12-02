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


Require Import C03Msg33Rvv256.unit_goal C03Msg33Rvv256.Layouts C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03Msg27Support.AddressEq.

Require Import C03Msg27Support.EntryFacts C03Msg27Support.RvvPacked C03Msg29bSupport.IgemmBounds.
Ltac rvv_head t := lazymatch t with ?f ?x=>rvv_head f|_=>constr:(t)end.
Ltac rvv_list_head h := first[constr_eq h rv_vfmacc_vf_list|constr_eq h rv_vle_f32_list|constr_eq h rv_vfmin_vv_list|constr_eq h rv_vfmax_vv_list].
Ltac abstract_rvv_values :=
 repeat multimatch goal with |-context[app ?x ?t]=>let h:=rvv_head x in rvv_list_head h;
  let V:=fresh "RememberedVector"in let E:=fresh "VectorEquation"in remember(app x t)as V eqn:E in *;clear E end;
 repeat multimatch goal with |-context[rv_vfmv_v_f_list ?n ?f]=>
  let V:=fresh "RememberedBound"in let E:=fresh "BoundEquation"in remember(rv_vfmv_v_f_list n f)as V eqn:E in *;clear E end.
Lemma checked_cursor_advance : forall n k e ba bw bc nc w c tile m,
 0<m -> 8*m<=nc -> ig_cursor n k e ba bw bc nc ba w c ->
 tile=8*(e*k+1) ->
 ig_cursor n k e ba bw bc (nc-8*m) ba (w+4*m*tile) (c+32*m).
Proof.
 intros n k e ba bw bc nc w c tile m HM HC HCur HT.
 destruct(Z.eq_dec(nc-8*m)0)as[HZ|HN];[apply ig_cursor_done;exact HZ|].
 pose proof(ig_cursor_active n k e ba bw bc nc ba w c ltac:(lia)HCur)as[HA[_[HBC HW]]].
 unfold ig_cursor;right;split;[lia|].
 replace(n-(nc-8*m))with((n-nc)+m*8)by ring.
 rewrite Z.mod_add,Z.div_add by lia.
 repeat split;try assumption;try reflexivity;try nia.
Qed.
Ltac leave_out_state l := lazymatch l with
| nil => idtac
| cons(norm_asrt ?v)?tail =>
 first[lazymatch v with out_state _ _ _ _ _ _ _ _ _ _ => idtac end|
 let cell:=fresh "cell"in let E:=fresh in remember v as cell eqn:E;clear E];leave_out_state tail
end.
Ltac opaque_except_output := match goal with |-?P |-- _=>let leaves:=All_listasrts P in leave_out_state leaves end.
Lemma proof_of_test_rvv_entail_wit_22_7:C03Msg33Rvv256.unit_goal.test_rvv_entail_wit_22_7.
Proof. unfold C03Msg33Rvv256.unit_goal.test_rvv_entail_wit_22_7;left;intros.
pose proof(Z.quot_pos KC 4 ltac:(lia)ltac:(lia))as HK.
pose proof(Z.quot_pos KS 8 ltac:(lia)ltac:(lia))as HE.
pose proof(Z.quot_le_lower_bound(N+7)8 1 ltac:(lia)ltac:(lia))as HPanels.
assert(HDepth:0<=(KS ÷ 8)*(KC ÷ 4))by(apply Z.mul_nonneg_nonneg;assumption).
assert(HTile:tile_stride_3=8*((KS ÷ 8)*(KC ÷ 4)+1))by assumption.
assert(HSpan:BW+4*((N+7)÷8)*tile_stride_3<=UINT64_MAX)by(rewrite HTile;nia).
assert(HTilePos:0<tile_stride_3)by(rewrite HTile;lia).
assert(HBW:0<BW)by lia.
assert(HTileWord:0<=4*tile_stride_3<2^64)by(clear -HSpan HTilePos HPanels HBW;change UINT64_MAX with(2^64-1)in *;nia).

assert(HCur:ig_cursor N (KC ÷ 4)(KS ÷ 8)BA BW BC nc_3 BA w_3 (BC+4*(N-nc_3)))by(
 unfold ig_cursor;right;rewrite<-(Z.rem_mod_nonneg(N-nc_3)8)by lia;rewrite<-(Z.quot_div_nonneg(N-nc_3)8)by lia;repeat first[assumption|reflexivity|apply conj];lia).
pose proof(checked_cursor_advance N (KC ÷ 4)(KS ÷ 8)BA BW BC nc_3 w_3 (BC+4*(N-nc_3)) tile_stride_3 1 ltac:(lia)ltac:(lia)HCur HTile)as HAdvance.
repeat rewrite sizeof_float in *.
assert(HCN:CN=32)by assumption.
assert(HCSpan:BC+4*N<=UINT64_MAX)by assumption.
assert(HNC:8<=nc_3<=N)by lia.
assert(HBC:0<BC)by assumption.
assert(HCWord:0<=BC+4*(N-nc_3+0)+CN<2^64)by(clear -HCSpan HNC HBC HCN;change UINT64_MAX with(2^64-1)in *;nia).
rewrite(unsigned_last_nbits_eq (BC+4*(N-nc_3+0)+CN)64 HCWord).
match goal with |- _ |-- ?Q => multimatch Q with context[ig_cursor N (KC ÷ 4)(KS ÷ 8)BA BW BC ?count BA ?ww ?cc]=>
 assert(HCursor:ig_cursor N (KC ÷ 4)(KS ÷ 8)BA BW BC count BA ww cc)by(
 replace count with(nc_3-8*1)by ring;replace ww with(w_3+4*1*tile_stride_3)by ring;replace cc with(BC+4*(N-nc_3)+32*1)by(clear -HCN;lia);exact HAdvance)
end end.
repeat rewrite Z.min_r in * by lia.
try unfold UndefStructPredvfloat32m4_t;normalize_register_fields.
repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros.
- pure_checked.
- opaque_except_output;
match goal with |- ?P |-- ?Q =>
 multimatch P with context[out_state ?mr ?bc ?sc ?n ?k ?A ?W ?lo ?hi (uniform ?a)] =>
 multimatch Q with context[out_state mr bc sc n k A W lo hi (uniform ?b)] =>
 let E:=fresh in assert(E:a=b)by lia;rewrite E
 end end end;cancel_checked.
Qed.
