FACTS = 'eqfacts input_a_pre input_b_pre A B azp bzp omin omax ozp'
PURE = 'unfold @G@; right; intros; ' + FACTS + '; eqpure batch_pre'
AUX = ('unfold @G@, @G@_aux; intros _; intros; ' + FACTS +
       '; eqpeel batch_pre shift am azp bm bzp')
SA = 'sublist 0 batch_pre A'
SB = 'sublist 0 batch_pre B'
RET = ('unfold @G@; left; intros; ' + FACTS +
       '; rrng input_a_pre input_b_pre ((batch_pre + 7) ÷ 8) A B'
       '; eapply (derivable1s_exp_r _ _ (nl_vadd azp bzp am bm shift ozp omin omax (' + SA + ') (' + SB + '))); cbv beta'
       '; eapply (derivable1s_exp_r _ _ (av_vadd bias am bm shift ozp omin omax (' + SA + ') (' + SB + '))); cbv beta'
       '; apply _derivable1_andp_intros'
       '; [ apply dump_pure; unfold VektoSpec.Observation.outputs_related; apply eq_ret_pure; first [ assumption | lia ]'
       ' | eqlen batch_pre; first [ rspatial | rsp ident:(output_pre) ] ]')
MANUAL = {
    "partial_solve_wit_1_pure": PURE,
    "partial_solve_wit_2_pure": PURE,
    "partial_solve_wit_1": AUX,
    "partial_solve_wit_2": AUX,
    "return_wit_1": RET,
}
