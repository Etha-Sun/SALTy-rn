FIN = 'first [ ua_conv | pref_chain | (simpl in *; lia) ]'
FIN5 = 'first [ (simpl in *; lia) | (rewrite E; reflexivity) | (simpl in *; rewrite E; reflexivity) ]'

MANUAL = {}

MANUAL['entail_wit_1'] = (
    'unfold @G@; left; intros; pre_process; subst; Exists (nil : list fp32) 0; entailer!; '
    'first [ apply cvt_pref_a_nil | lia | (eapply derivable1_trans; [ | apply (proj2 (FloatArray.full_empty output_pre 0)) ]; entailer!) ]')

MANUAL['entail_wit_2'] = (
    'unfold @G@; left; intros; pre_process; subst; '
    'replace (batch_pre - (batch_pre - k_2)) with k_2 by lia; '
    'fa_chain output_pre k_2 L_2; loop_exists output_pre; entailer!; ' + FIN)

MANUAL['entail_wit_3'] = 'unfold @G@; intros; pre_process; subst; Exists L_2 k_2; entailer!'

MANUAL['entail_wit_4'] = (
    'unfold @G@; left; intros; pre_process; subst; '
    'replace (batch_pre - (batch_pre - k_2)) with k_2 by lia; '
    'fa_chain output_pre k_2 L_2; loop_exists output_pre; entailer!; ' + FIN)


def _w5(n):
    pick = 'apply orp_l; ' * (7 - n) + ('apply orp_r; ' if n >= 2 else '')
    return '(%sExists L_2 k_2; entailer!; %s)' % (pick, FIN5)


MANUAL['entail_wit_5'] = (
    'unfold @G@; intros; pre_process; subst; '
    'assert (batch_pre - k_2 = 1 \\/ batch_pre - k_2 = 2 \\/ batch_pre - k_2 = 3 \\/ batch_pre - k_2 = 4 \\/ '
    'batch_pre - k_2 = 5 \\/ batch_pre - k_2 = 6 \\/ batch_pre - k_2 = 7) as Hc by (simpl in *; lia); '
    'destruct Hc as [E|[E|[E|[E|[E|[E|E]]]]]]; [ ' + ' | '.join(_w5(n) for n in range(1, 8)) + ' ]')

for i in range(1, 9):
    MANUAL['return_wit_%d' % i] = 'unfold @G@; ret_tac output_pre batch_pre zp sc X'

for n in (114, 121, 122, 123, 124):
    MANUAL['partial_solve_wit_%d' % n] = (
        'unfold @G@; vc_unf; pre_fast; subst; vc_u2u; vc_exs; entailer!; vc_undef_addr; try cancel')
