"""Tactic scripts (strings) for the verification conditions of the x64 AVX unit (names of the generated VCs; ported from scratch/xtacs.py)."""

NIN_ = 'xt_nin_rows BH IS (8 * BW)'
NOUT_ = 'xt_nout 8 BW BH OS'
TACS = {}

G0 = 'first [ timeout 60 vc_false | timeout 100 (intros; entailer_with ltac:(lia); fail) ]'
TACS['g0'] = G0

ENT1 = ('left; intros; prop_apply (xt_full_length PI (' + NIN_ + ') IN); Intros; prop_apply (xt_full_bytes PI (' + NIN_ + ') IN); Intros; '
        'prop_apply (xt_full_length PO (' + NOUT_ + ') OLD); Intros; '
        'prop_apply (valid_store_uint64 (&("input_stride")) input_stride_pre); Intros; prop_apply (valid_store_uint64 (&("output_stride")) output_stride_pre); Intros; '
        'subst; unfold Int64.max_unsigned, Int64.modulus, Int64.wordsize, Wordsize_64.wordsize in *; cbn in *; entailer_with ltac:(lia); '
        'try (unfold xt_masktab; apply derivable1_refl)')
TACS['ent1'] = ENT1

RET = ('first [ (right; intros; entailer_with ltac:(vc_doz; apply xt_part_final; lia); fail) |  (intros; vc_doz; vc_min; apply xt_part_final; lia) | (intros; vc_doz; vc_min; lia) | '
       '(left; intros; entailer_with ltac:(vc_doz; vc_min; lia); fail) | (right; intros; entailer_with ltac:(vc_doz; vc_min; lia); fail) ]')
TACS['ret'] = RET
RD = ('first [ (right; intros; entailer_with ltac:(apply xt_rd_land4; lia); fail) | (left; intros; entailer_with ltac:(apply xt_rd_land4; lia); fail) '
      '| (intros; apply xt_rd_land4; lia) ]')
TACS['rd'] = RD
RETK = ('first [ (right; intros; entailer_with ltac:(vc_doz; apply xt_part_final2; lia); fail) | (intros; vc_doz; apply xt_part_final2; lia) '
        '| (left; intros; entailer_with ltac:(vc_doz; apply xt_part_final2; lia); fail) ]')
TACS['retk'] = RETK

AUXCL = ('try first [ (apply (proj2 (xt_strideok_iff _ _ _ _)); lia) | (apply UIntArray.full_to_undef_full) | '
         '(unfold UndefStructPred__m256i, UndefStructPred__m256d, UndefStructPred__m128d; csimpl; apply derivable1_refl) | lia ]')
AUX = ('first [ (intros Hp; unfold {NAME}_aux; intros; vc_so; vc_sz; entailer_with ltac:(lia); ' + AUXCL + ') | '
       '(intros Hp; intros; vc_so; vc_sz; entailer_with ltac:(lia); ' + AUXCL + ') ]')
TACS['aux'] = AUX


# ---- maskload preconditions of the partial_solve aux VCs (loop wits 8-11: rows BH-bh+k; tail wits: rows BH-bh+xt_min r (bh-1)) ----
REMF = ('try (repeat match goal with Hr : ?r = xt_min ?a 3 |- _ => let Hn := fresh "Hn" in pose proof (xt_min_rem r a Hr ltac:(lia)) as Hn; change (r = xt_min a 3) with (xt_tag (r = xt_min a 3)) in Hr end); try (unfold xt_tag in *)')
MLSOLVE = 'unfold xt_nin_rows in *; vc_ulin; vc_ulsm; first [ (apply xt_ok_MK; lia) | lia ]'


def ml_loop_pre(k):
    return '; '.join('pose proof (xt_mono_mul (BH - bh + %d) (BH - 1) IS ltac:(lia) ltac:(lia)); pose proof (Z.mul_nonneg_nonneg (BH - bh + %d) IS ltac:(lia) ltac:(lia))' % (j, j)
                     for j in range(k + 1))


def ml_tail_pre(r):
    ps = ['pose proof (xt_mono_mul (BH - bh) (BH - 1) IS ltac:(lia) ltac:(lia)); pose proof (Z.mul_nonneg_nonneg (BH - bh) IS ltac:(lia) ltac:(lia))']
    for j in range(1, r + 1):
        ps.append('pose proof (xt_min_bounds %d (bh - 1) ltac:(lia) ltac:(lia)); '
                  'pose proof (xt_mono_mul (BH - bh + xt_min %d (bh - 1)) (BH - 1) IS ltac:(lia) ltac:(lia)); '
                  'pose proof (Z.mul_nonneg_nonneg (BH - bh + xt_min %d (bh - 1)) IS ltac:(lia) ltac:(lia))' % (j, j, j))
    return '; '.join(ps)


def ml_tac(pre):
    pure = 'unfold xt_nin_rows in *; vc_ulin; vc_ulsm; first [ (apply xt_ok_MK; lia) | lia ]'
    base = ('intros Hp; {UNF}intros; vc_so; vc_sz; ' + REMF + '; ' + pre + '; entailer_with ltac:(' + pure + '); ' + AUXCL)
    return 'first [ (' + base.replace('{UNF}', 'unfold {NAME}_aux; ') + ') | (' + base.replace('{UNF}', '') + ') ]'



for _k in range(4):
    TACS['mll_%d' % _k] = ml_tac(ml_loop_pre(_k))
for _r in range(3):
    TACS['mlt_%d' % _r] = ml_tac(ml_tail_pre(_r))

TACS['mldbg'] = ml_tac(ml_loop_pre(0)).replace('first [ (apply xt_ok_MK; lia) | lia ]', 'try apply xt_ok_MK')

TACS['mldbg2'] = ml_tac(ml_loop_pre(0)) + '. match goal with |- ?G => idtac "GOAL1:" G; let t := type of G in idtac "TYPE:" t end. Set Printing All. Show 1'

TACS['mldbg3'] = ml_tac(ml_loop_pre(0)) + '. Show Existentials. Unshelve. Show 1'

import avx_tacs_ml
avx_tacs_ml.install(TACS, ml_loop_pre, ml_tail_pre, REMF)

import avx_tacs_ret
avx_tacs_ret.install(TACS)
avx_tacs_ret.install2(TACS)
avx_tacs_ret.install3(TACS)
avx_tacs_ret.install4(TACS)
avx_tacs_ret.install5(TACS)
avx_tacs_ret.install6(TACS)
avx_tacs_ret.install7(TACS)
avx_tacs_ret.install8(TACS)
avx_tacs_ret.install9(TACS)
avx_tacs_ret.install10(TACS)
import avx_tacs_ent
avx_tacs_ent.install(TACS)
