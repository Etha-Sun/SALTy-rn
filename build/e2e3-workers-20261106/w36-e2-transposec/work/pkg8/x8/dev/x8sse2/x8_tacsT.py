"""entail tactics of the tail of the x8 unit (stage 2); imported by x8_tacsE"""
import re
import x8_tacs
from x8_tacs import TACS, GEO8, FRI
from x8_tacs5 import PURE, PA, ZV, LN
from x8_tacs20 import GUARD, AND, OR

# facts every tail entailment may need; G = the current group (the hypothesis w = W - 16 * G of the newest state)
TAILPRE = ('match reverse goal with Hg : ?w = ?W - 16 * ?G |- _ => '
           'assert (Hbw : W - w = 16 * G) by lia; '
           'pose proof (xt_last16_grp1 G W ltac:(lia) ltac:(lia)); '
           'pose proof (Z.mul_nonneg_nonneg G OS ltac:(lia) ltac:(lia)); '
           'assert (HG : 16 * G * OS <= (W - 1) * OS) by (pose proof (xt_mono_mul (16 * G) (W - 1) OS ltac:(lia) ltac:(lia)); lia); '
           'assert (HN : xt_nout 1 W BH OS = (W - 1) * OS + BH) by (unfold xt_nout; lia); '
           'assert (HNI : xt_nin_rows BH IS (xt_last16 1 W) = (BH - 1) * IS + xt_last16 1 W) by (unfold xt_nin_rows; lia) end; '
           'pose proof (Z.mul_nonneg_nonneg (BH - 1) IS ltac:(lia) ltac:(lia)); '
           'pose proof (xt_mono_mul (BH - bh) (BH - 1) IS ltac:(lia) ltac:(lia)); '
           'pose proof (Z.mul_nonneg_nonneg (BH - bh) IS ltac:(lia) ltac:(lia))')


def tp_min(r):
    m = 'xt_min %d (bh - 1)' % r
    return ('pose proof (xt_min_spec %d (bh - 1)); assert (Hmn%d : 0 <= %s ' + AND + ' %s <= bh - 1) by (pose proof (xt_min_spec %d (bh - 1)); lia); '
            'pose proof (xt_mono_mul (BH - bh + %s) (BH - 1) IS ltac:(lia) ltac:(lia)); '
            'pose proof (Z.mul_nonneg_nonneg (BH - bh + %s) IS ltac:(lia) ltac:(lia))') % (r, r, m, m, r, m, m)


WITG = 'match reverse goal with Hg : ?w = ?W - 16 * ?G |- _ => Exists G end'
PURET = '(sbst; vc_mingA; (try (match goal with HBk : ?b <= ?k |- _ => is_var b; assert (b = k) by lia; subst b end)); (try (match goal with HBk : ?b < ?k |- _ => is_var b; assert (b = k - 1) by lia; subst b end)); sbst; vc_ulsub8; vc_ulin8; (try (repeat rewrite <- Z.add_assoc)); vc_ulin8; (try vc_ulg); first [ lia | (f_equal; lia) ])'
CLST = GUARD + '; first [ ' + PURET + ' | lia ]'
FIXV4 = ('match reverse goal with Hg : ?w = ?W - 16 * ?G |- _ => rewrite xt_LD_unfold; assert (Hbw2 : W - w = 16 * G) by lia; rewrite Hbw2; apply derivable1_refl end')

for _r in range(1, 15):
    TACS['e21t_%d' % _r] = ('left; intros; vc_sz; ' + TAILPRE + '; ' + tp_min(_r) + '; ' + WITG + '; entailer_with ltac:(' + CLST + ').\n  ' + FIXV4)

_key_prev = x8_tacs.key_of


def key_of2(short):
    m = re.fullmatch(r'entail_wit_(\d+)_[12]', short)
    if m and 21 <= int(m.group(1)) <= 34:
        return 'e21t_%d' % (int(m.group(1)) - 20)
    return _key_prev(short)


x8_tacs.key_of = key_of2

import x8_tacsU  # noqa: E402,F401
