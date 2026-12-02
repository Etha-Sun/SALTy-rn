GEN = 'unfold @G@; intros; first [ rcontra | rdisj ltac:(rpeel) ]'
E2 = """unfold @G@; left; intros;
rrng input_a_pre input_b_pre kk A B;
match goal with
| H : av_pref _ _ _ _ _ _ _ _ _ ?k ?L |- context[CharArray.full ?o 16 ?X] =>
  eapply (derivable1s_exp_r _ _ (L ++ X)); cbv beta;
  eapply (derivable1s_exp_r _ _ (k + 16)); cbv beta
end; rpeel"""
W22 = 'unfold @G@; first [ (left; intros; rdisj ltac:(rwit2 L_2 k_2; rpeel)) | (intros; rdisj ltac:(rwit2 L_2 k_2; rpeel)) ]'
CASE7 = 'unfold @G@; intros; rcase7; (rewrite ?Z.add_0_r; replace (batch_pre - batch) with k_2 by lia); (try rewrite E); rdisj ltac:(rwit2 L_2 k_2; rpeel)'
MANUAL = {
    'entail_wit_1': 'unfold @G@; first [ (left; intros; rdisj ltac:(rwit2 (@nil Z) 0; rpeel)) | (intros; rdisj ltac:(rwit2 (@nil Z) 0; rpeel)) ]',
    'entail_wit_2': E2,
    'entail_wit_3': W22,
    'entail_wit_4': CASE7,
    'entail_wit_10': W22,
}
for a in ['5_1', '5_2', '5_3', '5_4', '6_5', '6_6', '6_7', '7_1', '7_2', '7_3', '7_4', '7_5', '7_6', '7_7', '8_1', '8_2', '11_1', '11_2', '11_3']:
    MANUAL['entail_wit_' + a] = GEN
A7 = 'batch batch_pre input_a_pre input_b_pre kk A B'
def _tb(b):
    return 'unfold @G@; first [ (left; intros; %s %s) | (right; intros; %s %s) | (intros; rdisj ltac:(%s %s)) ]' % (b, A7, b, A7, b, A7)
TB7 = _tb('body7')
TB8 = _tb('body8')
T11A = 'unfold @G@; intros; rdisj ltac:(body11a %s L_2 k_2)' % A7
T11B = 'unfold @G@; intros; rdisj ltac:(body11b %s output L_2 k_2 retval)' % A7
T11C = 'unfold @G@; intros; rdisj ltac:(body11c %s L_2 k_2)' % A7
RW = 'unfold @G@; right; intros; apply _derivable1_andp_intros; [ | apply derivable1_andp_elim2 ]; apply dump_pure; assert (Hk : k = batch_pre) by lia; subst k; eapply pref_final; [ lia | assumption ]'
for a in ['6_5', '6_6', '6_7', '7_1', '7_2', '7_3', '7_4', '7_5', '7_6', '7_7']:
    MANUAL['entail_wit_' + a] = TB7
for a in ['8_1', '8_2', '9']:
    MANUAL['entail_wit_' + a] = TB8
MANUAL['entail_wit_11_1'] = T11A
MANUAL['entail_wit_11_2'] = T11B
MANUAL['entail_wit_11_3'] = T11C
for a in ['1', '2', '3']:
    MANUAL['return_wit_' + a] = RW
