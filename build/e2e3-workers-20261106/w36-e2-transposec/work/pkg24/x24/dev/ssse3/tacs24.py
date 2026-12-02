"""Tactic scripts (strings) for the verification conditions of the x24 SSSE3 unit; key_of maps the name of a VC to a key."""
import re

TACS = {}
G0 = 'first [ timeout 60 vc_false | timeout 100 (intros; entailer_with ltac:(lia); fail) ]'
TACS['g0'] = G0
RET = ('first [ (right; intros; entailer_with ltac:(vc_doz; apply xt_part_final; lia); fail) |  (intros; vc_doz; vc_min; apply xt_part_final; lia) | (intros; vc_doz; vc_min; lia) | '
       '(left; intros; entailer_with ltac:(vc_doz; vc_min; lia); fail) | (right; intros; entailer_with ltac:(vc_doz; vc_min; lia); fail) ]')
TACS['ret'] = RET
RD = ('first [ (right; intros; entailer_with ltac:(rewrite xt_rd_land_4; lia); fail) | (left; intros; entailer_with ltac:(rewrite xt_rd_land_4; lia); fail) '
      '| (intros; subst; rewrite xt_rd_land_4; lia) | (intros; subst; apply xt_rd_land_4) ]')
TACS['rd'] = RD


AUXCL = ('try first [ ' + ' | '.join('solve [ %s ]' % a for a in [
    'match goal with |- xt_strideok_all _ _ _ _ = 1 => apply (proj2 (xt_strideok_all_iff _ _ _ _)); lia end',
    'match goal with |- _ |-- _ => unfold UndefStructPred__m128i; csimpl; apply derivable1_refl end',
    'rewrite ?Z.mul_0_l, ?Z.add_0_r; assumption',
    'match goal with |- _ |-- _ => apply UIntArray.full_to_undef_full end',
    'lia']) + ' ]')
AUX = ('first [ (intros Hp; unfold {NAME}_aux; intros; vc_so; vc_sz; entailer_with ltac:(lia); ' + AUXCL + ') | '
       '(intros Hp; intros; vc_so; vc_sz; entailer_with ltac:(lia); ' + AUXCL + ') ]')
TACS['aux'] = AUX


def key_of(short):
    if re.fullmatch(r'entail_wit_39_[123]', short):
        return tactic_m(short)
    if short == 'entail_wit_40':
        return tactic_outer(short)
    if short == 'return_wit_1':
        return 'first [ (' + RETK + ') | (left; ' + RETK + ') | (right; ' + RETK + ') ]'
    if re.fullmatch(r'entail_wit_(17|18)_[12]|entail_wit_(19|2[0-9]|3[0-8])(_[12])?', short):
        return tactic_tail(short)
    if short == 'entail_wit_1':
        return 'ent1'
    if short == 'entail_wit_2':
        return 'ent2'
    if re.fullmatch(r'entail_wit_[345]_[12]', short):
        return 'enta'
    if short == 'entail_wit_6':
        return 'ent6'
    if short == 'entail_wit_15':
        return tactic_loop_final(short)
    if short == 'entail_wit_16':
        return tactic_back(short)
    if re.fullmatch(r'entail_wit_(7|8|9|10|11|12|13|14)', short):
        return tactic_loop(short)
    m = re.fullmatch(r'partial_solve_wit_(\d+)_pure', short)
    if m:
        k = int(m.group(1))
        if 8 <= k <= 13:
            return 'pureV'
        if 14 <= k <= 17:
            return 'pureL'
        if 57 <= k <= 59:
            return 'pureT'
    m = re.fullmatch(r'partial_solve_wit_(\d+)', short)
    if m:
        k = int(m.group(1))
        if 14 <= k <= 17:
            return 'auxL'
        if 57 <= k <= 59:
            return 'auxT'
        return 'aux'
    if short.startswith('doz_return') or short.startswith('min_return'):
        return 'ret'
    if short.startswith('round_down_po2_return'):
        return 'rd'
    return 'g0'


from tacs24b import install  # noqa: E402
install(TACS)
from tacs24c import install as install_c  # noqa: E402
install_c(TACS)
from tacs24c import tactic_loop, tactic_loop_final, tactic_back, tactic_tail, tactic_m, tactic_outer, RETK  # noqa: E402
