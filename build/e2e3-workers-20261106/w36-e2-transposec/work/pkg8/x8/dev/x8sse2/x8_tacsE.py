"""stage 2 (tail) tactics of the x8 unit: loads of the tail, key_of for the tail VCs"""
import re
import x8_tacs
from x8_tacs import TACS, AUXCL, PUREL, key_of as _key_of_s1


def ldt_facts(r):
    m = 'xt_min %d (bh - 1)' % r
    ps = ['pose proof (xt_min_spec %d (bh - 1))' % r, 'assert (Hmn : 0 <= %s /\\ %s <= bh - 1) by (pose proof (xt_min_spec %d (bh - 1)); lia)' % (m, m, r)]
    for q in ('0', m):
        ps += ['pose proof (xt_mono_mul (BH - bh + %s) (BH - 1) IS ltac:(lia) ltac:(lia))' % q, 'pose proof (Z.mul_nonneg_nonneg (BH - bh + %s) IS ltac:(lia) ltac:(lia))' % q]
    ps += ['pose proof (Z.mul_nonneg_nonneg (BH - 1) IS ltac:(lia) ltac:(lia))',
           'match reverse goal with Hg : ?w = ?W - 16 * ?G |- _ => pose proof (xt_last16_grp1 G W ltac:(lia) ltac:(lia)) end']
    return '; '.join(ps)


def ldt_pure(r):
    body = 'intros; vc_so; vc_sz; ' + ldt_facts(r) + '; entailer_with ltac:(unfold xt_nin_rows in *; vc_ulin8; vc_ulsm; lia)'
    return 'first [ (left; ' + body + ') | (right; ' + body + ') | (' + body + ') ]'


def ldt_aux(r):
    base = 'intros; vc_so; vc_sz; ' + ldt_facts(r) + '; entailer_with ltac:(' + PUREL + '); ' + AUXCL
    return 'first [ (intros Hp; unfold {NAME}_aux; ' + base + ') | (intros Hp; ' + base + ') ]'


for _r in range(15):
    TACS['ldpt_%d' % _r] = ldt_pure(_r)
    TACS['ldat_%d' % _r] = ldt_aux(_r)


def key_of(short):
    m = re.fullmatch(r'partial_solve_wit_(\d+)_pure', short)
    if m and 100 <= int(m.group(1)) <= 114:
        return 'ldpt_%d' % (int(m.group(1)) - 100)
    m = re.fullmatch(r'partial_solve_wit_(\d+)', short)
    if m and 100 <= int(m.group(1)) <= 114:
        return 'ldat_%d' % (int(m.group(1)) - 100)
    return _key_of_s1(short)


x8_tacs.key_of = key_of

import x8_tacsT  # noqa: E402,F401
