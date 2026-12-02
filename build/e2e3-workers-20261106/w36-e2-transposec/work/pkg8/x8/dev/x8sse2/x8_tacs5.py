"""tactics for the store-cut entailments (wits 4..20) of stage 1; imported by x8_tacs at the end"""
from x8_tacs import TACS, GEO8

EXR8 = '; '.join('exw "v%d_%d"' % (s, r) for s in (1, 2, 3, 4) for r in range(15, -1, -1))
GEO5 = ('try (pose proof (Z.mul_nonneg_nonneg g_2 OS ltac:(lia) ltac:(lia))); '
        'try (assert (HR : 0 <= rem) by (vc_min; sbst; lia); pose proof (Z.mul_nonneg_nonneg rem OS HR ltac:(lia)))')
LN = 'first [ lia | (f_equal; lia) | nia ]'
PA = '(vc_min; sbst; ' + LN + ')'
PURE = '(sbst; vc_min; sbst; vc_ulsub8; vc_ulin8; (try (repeat rewrite <- Z.add_assoc)); vc_ulin8; (try vc_ulg); ' + LN + ')'
ZS = '(repeat rewrite Zlength_xt_put; rewrite Zlength_xt_part; lia)'
ZV = '(rewrite Zlength_x86_store_bytes_u by lia; reflexivity)'
STEP = '(eapply xt8_step; [ assumption | assumption | assumption | ' + PA + ' | ' + PA + ' | ' + ZS + ' | ' + ZV + ' | ' + PURE + ' ])'
CLS5 = 'first [ ' + STEP + ' | ' + PURE + ' | ' + PA + ' | lia ]'
TACS['e5'] = 'left; intros; vc_sz; ' + GEO8 + '; ' + GEO5 + '; ' + EXR8 + '; Exists g_2; entailer_with ltac:(' + CLS5 + ')'

import x8_tacs20  # noqa: E402,F401
