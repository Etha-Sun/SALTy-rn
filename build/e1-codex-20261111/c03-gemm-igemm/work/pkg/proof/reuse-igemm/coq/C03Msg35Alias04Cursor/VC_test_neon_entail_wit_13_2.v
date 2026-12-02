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


Require Import C03Msg35Alias04.unit_goal C03IgemmNew.Layouts C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03Msg29bNeonAddress.AddressEq C03Msg35Support.ExtraTactics C03Msg35Support.Math C03Msg35Support.MappingCongruence C03Msg35Support.MappingFacts C03Msg35Support.TailParts C03Msg35Support.PanelCursor C03IgemmSupport.PackedLoad C03Msg35Support.BiasHistory C03Msg35Support.CounterStep.
Lemma proof_of_test_neon_entail_wit_13_2 : C03Msg35Alias04.unit_goal.test_neon_entail_wit_13_2.
Proof. unfold C03Msg35Alias04.unit_goal.test_neon_entail_wit_13_2;lazymatch goal with |-or _ _=>left|_=>idtac end;intros.
repeat multimatch goal with H : ?x = ?e |- _=>is_var x;let t:=type of x in constr_eq t Z;subst x end.
repeat rewrite sizeof_float in *;repeat rewrite sizeof_ptr in *;try(change Arch64.ptr_size_Z with 8 in *).
derive_entry_bounds;derive_read_width 0;derive_read_width 1;derive_read_width 2;normalize_selected_cc;
repeat multimatch goal with H : ?x = ?e |- _=>is_var x;let t:=type of x in constr_eq t Z;subst x end;repeat rewrite selected_zero in *;repeat rewrite selected_no_offset in *;
repeat multimatch goal with H : Znth ?j ?es 0 = ?z |- _=>progress rewrite H in * end;
try(match goal with HM:input_mapping ?K ?z ?off ?es ?refs ?blocks,HL:Zlength ?refs= ?n|-_=>
 let HH:=fresh in assert(HH:0<Znth 0 es 0)by(eapply mapping_entry_positive;[exact HM|rewrite HL;rewrite Z.quot_div_nonneg by lia;split;[lia|apply Z.div_str_pos;lia]])end);
qcp_zero_normalize;repeat rewrite FloatArray.undef_full_empty in *;repeat rewrite UIntArray.undef_full_empty in *;try unfold UndefStructPredfloat32x4_t,UndefStructPredfloat32x2_t;normalize_register_fields.
try(pose proof(panel_bounds N nc ltac:(lia))as HPanel);
try(pose proof(panel_base N nc ltac:(assumption))as HBase);
repeat multimatch goal with
 HL:n_vld1q_f32_part_rel ?idx(Znth ?g ?mm 0)?pref ?vv,
 HW:packed_wf ?n ?depth ?ww ?mm|-_=>
 fresh_fact(acc_vec n depth 0 (N-nc+idx)(flat_inputs Blocks Refs (KC÷4))ww vv)ltac:(
 let bb:=constr:((N-nc)÷8)in
 assert(HG:g=bb*(depth+1))by ring;
 assert(HD:0<=depth)by(apply Z.mul_nonneg_nonneg;apply Z.quot_pos;lia);
 pose proof HL as HLoad;rewrite HG in HLoad;
 pose proof(packed_bias_vec n depth bb idx (flat_inputs Blocks Refs (KC÷4))ww mm vv ltac:(lia)HD HPanel ltac:(lia)ltac:(lia)HW HLoad)as HB;
 rewrite HBase in HB;exact HB)
end;
try(match goal with HW:packed_wf N ?depth W M|-_=>
 pose proof(initial_load_rel N depth W M 0 ltac:(lia)ltac:(apply Z.mul_nonneg_nonneg;apply Z.quot_pos;lia)HW ltac:(lia))as HInitial0;
 pose proof(initial_load_rel N depth W M 4 ltac:(lia)ltac:(apply Z.mul_nonneg_nonneg;apply Z.quot_pos;lia)HW ltac:(lia))as HInitial4;destruct HInitial0 as[HIP0 HIM0];destruct HInitial4 as[HIP4 HIM4]end);
try(pose proof(cursor_next N (KC÷4)(KS÷8)BA BW BC nc ltac:(lia)ltac:(assumption))as HCursor);
try(match goal with HM:input_mapping ?K ?z ?off ?es ?refs ?blocks,HL:Zlength ?refs= ?E|-_=>
 pose proof(mapped_input_address K z off es refs blocks 0 HM ltac:(rewrite HL;rewrite Z.quot_div_nonneg by lia;split;[lia|apply Z.div_str_pos;lia]))as HMap0 end);

Right.

repeat match goal with |- _ |-- (@exp ?T ?Q)=>Exists (_:T)end;
repeat multimatch goal with |-?P |-- ?Q=>multimatch Q with context[UIntArray.full ?addr ?width ?v]=>is_evar v;multimatch P with context[UIntArray.full addr width ?actual]=>unify v actual end end end;
repeat multimatch goal with |-?P |-- ?Q=>multimatch Q with context[store_ptr ?addr ?v]=>is_evar v;multimatch P with context[store_ptr addr ?actual]=>unify v actual end end end;
repeat multimatch goal with
| H:context[unsigned_last_nbits ?x 64]|-_=>progress rewrite(unsigned_last_nbits_eq x 64 ltac:(change(0<=x<18446744073709551616);lia))in H
| |-context[unsigned_last_nbits ?x 64]=>progress rewrite(unsigned_last_nbits_eq x 64 ltac:(change(0<=x<18446744073709551616);lia))
end;
repeat rewrite add_sub_cancel in *;repeat rewrite Z.sub_0_r in *;repeat rewrite Z.mul_1_r in *;repeat rewrite Z.mul_1_l in *;
try(pose proof(Z.quot_rem KS 8 ltac:(lia)));try(pose proof(Z.quot_rem KC 4 ltac:(lia)));
repeat multimatch goal with HB:Z.land ?n 2<>0|-_=>fresh_fact(2*(n÷2)=4*(n÷4)+2)ltac:(apply split_two_set;lia)end;
repeat multimatch goal with HB:Z.land ?n 2=0|-_=>fresh_fact(2*(n÷2)=4*(n÷4))ltac:(apply split_two_clear;lia)end;
repeat multimatch goal with HB:Z.land ?n 1<>0|-_=>fresh_fact(2*(n÷2)+1=n)ltac:(apply split_one_set;lia)end;
repeat multimatch goal with HB:Z.land ?n 1=0|-_=>fresh_fact(2*(n÷2)=n)ltac:(apply split_one_clear;lia)end;
repeat multimatch goal with HH:acc_vec ?n ?k ?k ?col ?aa ?ww ?vv|-_=>fresh_fact(result_vec 4 n k col aa ww (clamped_vec vv lo hi)lo hi)ltac:(apply clamp_result_vec;exact HH)end;
repeat multimatch goal with HH:result_vec 4 ?n ?k ?col ?aa ?ww ?vv ?lo ?hi|-_=>fresh_fact(result_vec 2 n k col aa ww(n_vget_low_f32 vv)lo hi)ltac:(apply low_result_vec;exact HH)end;
repeat multimatch goal with HH:result_vec 4 ?n ?k ?col ?aa ?ww ?vv ?lo ?hi|-_=>fresh_fact(result_vec 2 n k (col+2) aa ww(n_vget_high_f32 vv)lo hi)ltac:(apply high_result_vec;exact HH)end;
try unfold clamped_vec in *;
repeat multimatch goal with |-?P |-- ?Q=>multimatch Q with context[out_state ?mr ?c ?cm ?n ?k ?aa ?ww ?lo ?hi(uniform ?r)]=>multimatch P with context[out_state mr c cm n k aa ww lo hi(uniform ?l)]=>let HH:=fresh in assert(HH:uniform r=uniform l)by(f_equal;lia);progress rewrite HH end end end;
repeat multimatch goal with |-?P |-- ?Q=>multimatch Q with context[store_ptr ?p ?v]=>multimatch P with context[store_ptr p ?w]=>let HH:=fresh in assert(HH:store_ptr p v=store_ptr p w)by(f_equal;ring_simplify;lia);progress rewrite HH end end end;
first[structural_checked|entailer_with ltac:(first[assumption|reflexivity|congruence|lia|ring_simplify;lia|match goal with|-ig_cursor ?n ?k ?e ?ba ?bw ?bc ?c ?a ?w ?out=>apply ig_cursor_done;lia end|match goal with |-result_vec ?count ?n ?k ?col ?aa ?ww ?v ?lo ?hi=>multimatch goal with HH:result_vec count n k ?col2 aa ww v lo hi|-_=>replace col with col2 by lia;exact HH end end])].

Qed.
