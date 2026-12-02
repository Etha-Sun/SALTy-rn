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


Require Import C03Msg35Alias04.unit_goal C03IgemmNew.Layouts C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03Msg29bNeonAddress.AddressEq C03Msg35Support.ExtraTactics C03Msg35Support.Math C03Msg35Support.MappingCongruence C03Msg35Support.MappingFacts C03Msg35Support.TailParts C03Msg35Support.PanelCursor C03IgemmSupport.PackedLoad C03Msg35Support.BiasHistory C03Msg35Support.CounterStep C03Msg35Support.InitialBounds.
Local Opaque input_pool packed_heap packed_wf input_mapping out_state output_done acc_vec result_vec input_window_frame input_window flat_inputs win_get n_vld1q_f32_part_rel n_vld1q_f32_mix_rel n_vfmaq_f32_rel.
Lemma proof_of_test_neon_entail_wit_12_3 : C03Msg35Alias04.unit_goal.test_neon_entail_wit_12_3.
Proof. unfold C03Msg35Alias04.unit_goal.test_neon_entail_wit_12_3;lazymatch goal with |-or _ _=>left|_=>idtac end;intros params_pre zero_pre a_offset_pre cn_stride_pre cm_stride_pre c_pre w_pre a_pre ks_pre kc_pre nc_pre mr_pre hi lo M W Blocks Refs Entries BP ZE OF CN SC BC BW BA KS KC N MR V0_3 V1_3 c0_2 nc_2 p a w V V_2 V_3 V_4 a_2 w_2 c0 nc R_5 R_6 R_7 R_8 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136.
repeat multimatch goal with H : ?x = ?e |- _=>is_var x;let t:=type of x in constr_eq t Z;tryif(first[constr_eq x MR|constr_eq x N|constr_eq x KC|constr_eq x KS|constr_eq x BA|constr_eq x BW|constr_eq x BC|constr_eq x SC|constr_eq x CN|constr_eq x OF|constr_eq x ZE|constr_eq x BP])then fail else subst x end.
repeat rewrite sizeof_float in *;repeat rewrite sizeof_ptr in *;try(change Arch64.ptr_size_Z with 8 in *).
derive_entry_bounds;derive_read_width 0;derive_read_width 1;derive_read_width 2;normalize_selected_cc;
repeat multimatch goal with H : ?x = ?e |- _=>is_var x;let t:=type of x in constr_eq t Z;tryif(first[constr_eq x MR|constr_eq x N|constr_eq x KC|constr_eq x KS|constr_eq x BA|constr_eq x BW|constr_eq x BC|constr_eq x SC|constr_eq x CN|constr_eq x OF|constr_eq x ZE|constr_eq x BP])then fail else subst x end;repeat rewrite selected_zero in *;repeat rewrite selected_no_offset in *;
repeat multimatch goal with H : Znth ?j ?es 0 = ?z |- _=>progress rewrite H in * end;
try(match goal with HM:input_mapping ?K ?z ?off ?es ?refs ?blocks,HL:Zlength ?refs= ?n|-_=>
 let HH:=fresh in assert(HH:0<Znth 0 es 0)by(eapply mapping_entry_positive;[exact HM|rewrite HL;rewrite Z.quot_div_nonneg by lia;split;[lia|apply Z.div_str_pos;lia]])end);
qcp_zero_normalize;repeat rewrite FloatArray.undef_full_empty in *;repeat rewrite UIntArray.undef_full_empty in *;try unfold UndefStructPredfloat32x4_t,UndefStructPredfloat32x2_t;normalize_register_fields.
try(pose proof(panel_bounds N nc ltac:(lia))as HPanel);
try(pose proof(panel_base N nc ltac:(assumption))as HBase);
assert(HDepth:0<=((KS÷8)*(KC÷4)))by(apply Z.mul_nonneg_nonneg;apply Z.quot_pos;lia);
pose proof(packed_bias_vec N ((KS÷8)*(KC÷4))((N-nc)÷8)0(flat_inputs Blocks Refs(KC÷4))W M R_6 ltac:(lia)HDepth HPanel ltac:(lia)ltac:(lia) ltac:(assumption) ltac:(assumption))as HAccZero;
pose proof(packed_bias_vec N ((KS÷8)*(KC÷4))((N-nc)÷8)4(flat_inputs Blocks Refs(KC÷4))W M R_8 ltac:(lia)HDepth HPanel ltac:(lia)ltac:(lia) ltac:(assumption) ltac:(assumption))as HAccFour;
rewrite HBase in HAccZero,HAccFour;rewrite Z.add_0_r in HAccZero;
pose proof(initial_prefix_bounds N ((KS÷8)*(KC÷4))W M ltac:(lia)HDepth ltac:(assumption))as HMaskZero;
pose proof(ig_cursor_initial N(KC÷4)(KS÷8)BA BW BC ltac:(lia))as HInitialCursor;
try(match goal with HW:packed_wf N ?depth W M|-_=>
 pose proof(initial_load_rel N depth W M 0 ltac:(lia)ltac:(apply Z.mul_nonneg_nonneg;apply Z.quot_pos;lia)HW ltac:(lia))as HInitial0;
 pose proof(initial_load_rel N depth W M 4 ltac:(lia)ltac:(apply Z.mul_nonneg_nonneg;apply Z.quot_pos;lia)HW ltac:(lia))as HInitial4;destruct HInitial0 as[HIP0 HIM0];destruct HInitial4 as[HIP4 HIM4]end);
try(pose proof(cursor_next N (KC÷4)(KS÷8)BA BW BC nc ltac:(lia)ltac:(assumption))as HCursor);
try(match goal with HM:input_mapping ?K ?z ?off ?es ?refs ?blocks,HL:Zlength ?refs= ?E|-_=>
 pose proof(mapped_input_address K z off es refs blocks 0 HM ltac:(rewrite HL;rewrite Z.quot_div_nonneg by lia;split;[lia|apply Z.div_str_pos;lia]))as HMap0 end);

match goal with HM:input_mapping ?K ?z ?off Entries Refs Blocks|-_=>first[let HN:=fresh in assert(HN:Znth 0 Entries 0<>z)by congruence;Left|Right]end;Exists (_:list Z)(_:list Z)(initial_load 0 W M)(initial_load 0 W M)(initial_load 4 W M)(initial_load 4 W M).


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
