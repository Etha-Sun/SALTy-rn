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


Require Import C03IgemmNew.unit_goal C03IgemmNew.Layouts C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03Msg29bNeonAddress.AddressEq C03Msg35Support.ExtraTactics C03Msg35Support.Math C03Msg35Support.MappingCongruence C03Msg35Support.MappingFacts C03Msg35Support.TailParts C03Msg35Support.SingleFma C03Msg35Support.PanelCursor C03Msg35Support.CounterStep C03Msg35Support.SingleCursor.
Lemma proof_of_test_neon_entail_wit_4_2 : C03IgemmNew.unit_goal.test_neon_entail_wit_4_2.
Proof. unfold C03IgemmNew.unit_goal.test_neon_entail_wit_4_2;lazymatch goal with |-or _ _=>left|_=>idtac end;intros.
repeat multimatch goal with H : ?x = ?e |- _=>is_var x;let t:=type of x in constr_eq t Z;subst x end.
repeat rewrite sizeof_float in *;repeat rewrite sizeof_ptr in *;try(change Arch64.ptr_size_Z with 8 in *).
first[solve[exfalso;lia]|idtac];derive_entry_bounds;derive_read_width 0;derive_read_width 1;derive_read_width 2;normalize_selected_cc;
repeat multimatch goal with H : ?x = ?e |- _=>is_var x;let t:=type of x in constr_eq t Z;subst x end;repeat rewrite selected_zero in *;repeat rewrite selected_no_offset in *;
repeat multimatch goal with H : Znth ?j ?es 0 = ?z |- _=>progress rewrite H in * end;
try(match goal with HM:input_mapping ?K ?z ?off ?es ?refs ?blocks,HL:Zlength ?refs= ?n|-_=>
 let HH:=fresh in assert(HH:0<Znth 0 es 0)by(eapply mapping_entry_positive;[exact HM|rewrite HL;rewrite Z.quot_div_nonneg by lia;split;[lia|apply Z.div_str_pos;lia]])end);
qcp_zero_normalize;repeat rewrite FloatArray.undef_full_empty in *;repeat rewrite UIntArray.undef_full_empty in *;try unfold UndefStructPredfloat32x4_t,UndefStructPredfloat32x2_t;normalize_register_fields.
Exists R_16 R_15.
repeat multimatch goal with |-?P |-- ?Q=>multimatch Q with context[UIntArray.full ?addr ?width ?v]=>is_evar v;multimatch P with context[UIntArray.full addr width ?actual]=>unify v actual end end end;
repeat multimatch goal with |-?P |-- ?Q=>multimatch Q with context[store_ptr ?addr ?v]=>is_evar v;multimatch P with context[store_ptr addr ?actual]=>unify v actual end end end;
first[solve[exfalso;lia]|idtac];repeat rewrite Z.mul_1_r in *;repeat rewrite Z.mul_1_l in *;
try(multimatch goal with |-context[unsigned_last_nbits(?counter-8)64]=>
 pose proof(Z.quot_rem counter 8 ltac:(lia))as HCounterDiv;
 assert(HCounterMin:8<=counter)by lia;
 assert(HCounterRem:Z.rem(counter-8)8=0)by(apply count_decrement;lia);
 rewrite(unsigned_last_nbits_eq(counter-8)64 ltac:(change(0<=counter-8<18446744073709551616);lia))in *;
 pose proof(quotient_advance KS counter 8 ltac:(lia)ltac:(lia))as HCounterAdvance;
 rewrite HCounterAdvance in * end);
repeat multimatch goal with
| H:context[unsigned_last_nbits ?x 64]|-_=>progress rewrite(unsigned_last_nbits_eq x 64 ltac:(change(0<=x<18446744073709551616);lia))in H
| |-context[unsigned_last_nbits ?x 64]=>progress rewrite(unsigned_last_nbits_eq x 64 ltac:(change(0<=x<18446744073709551616);lia))
end;
repeat rewrite Z.sub_0_r in *;repeat rewrite Z.mul_1_r in *;repeat rewrite Z.mul_1_l in *;
try(pose proof(Z.quot_rem KS 8 ltac:(lia)));try(pose proof(Z.quot_rem KC 4 ltac:(lia)));
repeat multimatch goal with HB:Z.land ?n 2<>0|-_=>fresh_fact(2*(n÷2)=4*(n÷4)+2)ltac:(apply split_two_set;lia)end;
repeat multimatch goal with HB:Z.land ?n 2=0|-_=>fresh_fact(2*(n÷2)=4*(n÷4))ltac:(apply split_two_clear;lia)end;
repeat multimatch goal with HB:Z.land ?n 1<>0|-_=>fresh_fact(2*(n÷2)+1=n)ltac:(apply split_one_set;lia)end;
repeat multimatch goal with HB:Z.land ?n 1=0|-_=>fresh_fact(2*(n÷2)=n)ltac:(apply split_one_clear;lia)end;
try(multimatch goal with HF:n_vfmaq_f32_rel ?cc(n_vld1q_dup_f32(win_get ?d 1(input_window ?blocks ?refs ?K ?e)))?yy ?rr,HM:input_mapping ?K ?z ?off ?es ?refs ?blocks|-_=>pose proof(mapped_input_address K z off es refs blocks e HM ltac:(lia))as HEq;rewrite HEq in * end);
qcp_zero_normalize;
try(pose proof(panel_bounds N nc_2 ltac:(lia))as HPanel);
try(pose proof(panel_base N nc_2 ltac:(assumption))as HBase);
repeat multimatch goal with
 HF:n_vfmaq_f32_rel ?cv (n_vld1q_dup_f32(win_get ?d 1(input_window ?blocks ?refs ?K ?entry))) ?yv ?rv,
 HA:acc_vec ?n ?depth ?step ?col(flat_inputs ?blocks ?refs ?K)?ww ?cv,
 HM:input_mapping ?K ?zz ?off ?es ?refs ?blocks,
 HL:n_vld1q_f32_part_rel ?idx(Znth ?g ?mm 0)?pref ?yv,
 HW:packed_wf ?n ?depth ?ww ?mm|-_=>
 fresh_fact(acc_vec n depth(entry*K+d+1)col(flat_inputs blocks refs K)ww rv)ltac:(
  let bb:=constr:((N-nc_2)÷8)in
  assert(HG:g=bb*(depth+1)+1+(entry*K+d))by ring;
  assert(HD:depth=K*Zlength refs)by(match goal with HH:Zlength refs= ?e|-_=>rewrite HH;ring end);
  assert(HKC:0<K)by(rewrite Z.quot_div_nonneg by lia;apply Z.div_str_pos;lia);
  pose proof HL as HLoad;rewrite HG in HLoad;
  replace col with(8*bb+idx)by lia;
  eapply(packed_single_fma n depth bb idx K zz off es refs blocks entry d ww mm cv yv rv);
  [lia|exact HKC|exact HD|exact HM|lia|lia|exact HPanel|lia|lia|exact HW|
   replace(entry*K+d)with step by ring;replace(8*bb+idx)with col by lia;exact HA|
   exact HLoad|exact HF])
end;
repeat multimatch goal with HM:input_mapping ?K ?z ?off ?es ?refs ?blocks|-?P |-- _=>multimatch P with context[FloatArray.full(input_address blocks refs ?e)K(input_window blocks refs K ?e)]=>sep_apply(close_mapped_input K z off es refs blocks e HM ltac:(lia))end end;
try(pose proof(Z.quot_rem k_2 4 ltac:(lia)));
try(assert(HSingleK:k_2=0\/k_2=4)by(pose proof(Z.quot_pos k_2 4 ltac:(lia)ltac:(lia));lia));

repeat multimatch goal with HH:acc_vec ?n ?k_2 ?k_2 ?col ?aa ?ww ?vv|-_=>fresh_fact(result_vec 4 n k_2 col aa ww (clamped_vec vv lo hi)lo hi)ltac:(apply clamp_result_vec;exact HH)end;
repeat multimatch goal with HH:result_vec 4 ?n ?k_2 ?col ?aa ?ww ?vv ?lo ?hi|-_=>fresh_fact(result_vec 2 n k_2 col aa ww(n_vget_low_f32 vv)lo hi)ltac:(apply low_result_vec;exact HH)end;
repeat multimatch goal with HH:result_vec 4 ?n ?k_2 ?col ?aa ?ww ?vv ?lo ?hi|-_=>fresh_fact(result_vec 2 n k_2 (col+2) aa ww(n_vget_high_f32 vv)lo hi)ltac:(apply high_result_vec;exact HH)end;
try unfold clamped_vec in *;
repeat multimatch goal with |-?P |-- ?Q=>multimatch Q with context[out_state ?mr ?c ?cm ?n ?k_2 ?aa ?ww ?lo ?hi(uniform ?r)]=>multimatch P with context[out_state mr c cm n k_2 aa ww lo hi(uniform ?l)]=>let HH:=fresh in assert(HH:uniform r=uniform l)by(f_equal;lia);progress rewrite HH end end end;
repeat multimatch goal with |-?P |-- ?Q=>multimatch Q with context[store_ptr ?p_2 ?v]=>multimatch P with context[store_ptr p_2 ?w]=>let HH:=fresh in assert(HH:store_ptr p_2 v=store_ptr p_2 w)by(f_equal;ring_simplify;lia);progress rewrite HH end end end;
assert(HKlast:k_2=4)by lia;
pose proof(single_cursor_step KS p_2 KC k_2 ltac:(lia)ltac:(lia)HKlast)as HSingleDepth;
rewrite HCounterAdvance in HSingleDepth;
assert(HAcc0:acc_vec N((KS÷8)*(KC÷4))(((KS-p_2)÷8+1)*(KC÷4))(N-nc_2)(flat_inputs Blocks Refs(KC÷4))W R_15)by(rewrite HSingleDepth;assumption);
assert(HAcc1:acc_vec N((KS÷8)*(KC÷4))(((KS-p_2)÷8+1)*(KC÷4))(N-nc_2+4)(flat_inputs Blocks Refs(KC÷4))W R_16)by(rewrite HSingleDepth;assumption);
repeat progress rewrite <-logic_equiv_andp_assoc;
apply _derivable1_andp_intros.
- unfold derivable1,andp,coq_prop;intros;repeat first[assumption|reflexivity|apply conj];try lia.
 all:try(match goal with |-acc_vec ?n ?depth ?d ?col ?aa ?ww ?vv=>multimatch goal with HA:acc_vec n depth ?d2 ?col2 aa ww vv|-_=>replace d with d2 by(ring_simplify;nia);replace col with col2 by lia;exact HA end end).
 all:try(ring_simplify;nia).
- cancel_checked.

Qed.
