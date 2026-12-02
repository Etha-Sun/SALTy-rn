"""Tactic keys of the VCs of the x8 SSE2 16x16 unit."""
TACS = {}
G0 = 'first [ timeout 60 vc_false | timeout 100 (intros; vc_sz; entailer_with ltac:(lia); fail) ]'
TACS['g0'] = G0


core = ('intros; vc_sz; vc_doz; first [ (exfalso; lia) | (match goal with H3 : ?b < 16 |- _ => '
        'assert (Hb0 : b = 0) by (match goal with H1 : (?B - b) % 16 = 0 |- _ => match goal with H2 : B % 16 = 0 |- _ => apply (xt_mod_zero16 B b); try assumption; lia end end); subst b end; '
        'rewrite Z.sub_0_r; rewrite xt_part_final2 by lia; apply derivable1_refl) ]')
TACS['retk2'] = 'first [ (' + core + ') | (left; ' + core + ') | (right; ' + core + ') ]'
mn = 'intros; rewrite xt_min_id2 by lia; entailer!'
TACS['minr1'] = 'first [ (' + mn + ') | (left; ' + mn + ') | (right; ' + mn + ') ]'
rd2 = 'intros; entailer_with ltac:(apply xt_rd_land16; lia)'
TACS['rdr1'] = 'first [ (left; ' + rd2 + ') | (right; ' + rd2 + ') | (intros; apply xt_rd_land16; lia) ]'
TACS['ret'] = ('first [ (right; intros; entailer_with ltac:(vc_doz; vc_min; lia); fail) | (intros; vc_doz; vc_min; lia) | (left; intros; entailer_with ltac:(vc_doz; vc_min; lia); fail) ]')


AUXCL = ('try first [ (apply (proj2 (xt_strideok_iff _ _ _ _)); lia) | (apply UIntArray.full_to_undef_full) | '
         '(unfold UndefStructPred__m128i; csimpl; apply derivable1_refl) | lia ]')
PUREQ = 'first [ assumption | (apply (proj2 (xt_strideok_iff _ _ _ _)); first [ assumption | (timeout 10 lia) ]) | (timeout 30 lia) ]'
TACS['aux'] = ('first [ (intros Hp; unfold {NAME}_aux; intros; vc_so; vc_sz; entailer_with ltac:(' + PUREQ + '); ' + AUXCL + ') | '
               '(intros Hp; intros; vc_so; vc_sz; entailer_with ltac:(' + PUREQ + '); ' + AUXCL + ') ]')


def ld_facts(r):
    ps = []
    for q in sorted({0, r}):
        ps += ['pose proof (xt_mono_mul (BH - bh + %d) (BH - 1) IS ltac:(lia) ltac:(lia))' % q, 'pose proof (Z.mul_nonneg_nonneg (BH - bh + %d) IS ltac:(lia) ltac:(lia))' % q]
    ps += ['pose proof (Z.mul_nonneg_nonneg (BH - 1) IS ltac:(lia) ltac:(lia))',
           'match reverse goal with Hg : ?w = ?W - 16 * ?G |- _ => pose proof (xt_last16_grp1 G W ltac:(lia) ltac:(lia)) end']
    return '; '.join(ps)


def ld_pure(r):
    body = 'intros; vc_so; vc_sz; ' + ld_facts(r) + '; entailer_with ltac:(unfold xt_nin_rows in *; vc_ulin; vc_ulsm; lia)'
    return 'first [ (left; ' + body + ') | (right; ' + body + ') | (' + body + ') ]'


for _r in range(16):
    TACS['ldp_%d' % _r] = ld_pure(_r)


PUREL = ('first [ assumption | (apply (proj2 (xt_strideok_iff _ _ _ _)); first [ assumption | (timeout 10 lia) ]) | '
         '(unfold xt_nin_rows in *; vc_ulin; vc_ulsm; timeout 60 lia) ]')


def ld_aux(r):
    base = 'intros; vc_so; vc_sz; ' + ld_facts(r) + '; entailer_with ltac:(' + PUREL + '); ' + AUXCL
    return 'first [ (intros Hp; unfold {NAME}_aux; ' + base + ') | (intros Hp; ' + base + ') ]'


for _r in range(16):
    TACS['lda_%d' % _r] = ld_aux(_r)


def key_of(short):
    import re
    m = re.fullmatch(r'partial_solve_wit_(\d+)_pure', short)
    if m and 4 <= int(m.group(1)) <= 19:
        return 'ldp_%d' % (int(m.group(1)) - 4)
    m = re.fullmatch(r'partial_solve_wit_(\d+)', short)
    if m and 4 <= int(m.group(1)) <= 19:
        return 'lda_%d' % (int(m.group(1)) - 4)
    if m:
        return 'aux'
    if short == 'min_return_wit_1':
        return 'minr1'
    if short in ('min_return_wit_2', 'doz_return_wit_1', 'doz_return_wit_2'):
        return 'ret'
    if short == 'round_down_po2_return_wit_1':
        return 'rdr1'
    if short == 'return_wit_1':
        return 'retk2'
    return 'g0'

FPI = ('apply xt8_fp_intro; unfold xt8_fpP, W64; repeat split; try (apply (proj2 (xt_strideok_iff _ _ _ _)); lia); try assumption; try lia')
TACS['ent1'] = ('left; intros; vc_sz; prop_apply (xt_full_length PI (xt_nin_rows BH IS (xt_last16 1 BW)) IN); Intros; prop_apply (xt_full_bytes PI (xt_nin_rows BH IS (xt_last16 1 BW)) IN); Intros; '
                'prop_apply (xt_full_length PO (xt_nout 1 BW BH OS) OLD); Intros; prop_apply (valid_store_uint64 (&("input_stride")) input_stride_pre); Intros; prop_apply (valid_store_uint64 (&("output_stride")) output_stride_pre); Intros; subst; unfold Int64.max_unsigned, Int64.modulus, Int64.wordsize, Wordsize_64.wordsize in *; cbn in *; entailer_with ltac:(first [ (' + FPI + ') | assumption | lia ])')

GEO8 = 'try (pose proof (xt_last16_ge 1 BW ltac:(lia) ltac:(lia))); try (pose proof (Z.mul_nonneg_nonneg (BH - 1) IS ltac:(lia) ltac:(lia))); try (pose proof (Z.mul_nonneg_nonneg (BW - 1) OS ltac:(lia) ltac:(lia)))'
CLXP = 'first [ reflexivity | assumption | (sbst; vc_ulsub8; first [ reflexivity | (f_equal; lia) ]) | (sbst; vc_ulsub8; vc_ulin; f_equal; lia) | lia ]'
FRI = '(apply xt8_fr_intro; unfold xt8_frP; repeat split; (' + CLXP + '))'
PTR = '(sbst; unfold xt_nin_rows in *; vc_ulsub8; vc_ulin; vc_ulsm; first [ reflexivity | (f_equal; lia) | lia ])'
PTR2 = '(vc_ulsub8; f_equal; lia)'
HP0 = '(replace (16 * 0) with 0 by lia; rewrite xt_part_zero by lia; apply derivable1_refl)'
CLX = 'first [ assumption | ' + FRI + ' | ' + PTR2 + ' | ' + PTR + ' | ' + HP0 + ' | lia ]'
TACS['e2'] = 'left; intros; vc_sz; ' + GEO8 + '; Exists 0; entailer_with ltac:(' + CLX + ')'
HP1 = '(replace (BH - block_height) with 0 by lia; apply derivable1_refl)'
CLX3 = 'first [ assumption | ' + FRI + ' | ' + PTR2 + ' | ' + PTR + ' | ' + HP0 + ' | ' + HP1 + ' | (sbst; reflexivity) | (replace (BH - block_height) with 0 by lia; reflexivity) | lia ]'
TACS['e3'] = 'left; intros; vc_sz; ' + GEO8 + '; Exists g; entailer_with ltac:(' + CLX3 + ')'
REM0 = 'try (replace (BH - block_height) with 0 by lia; reflexivity)'
TACS['e3'] = TACS['e3'] + '; ' + REM0

BH0 = 'assert (bh = 0) as -> by (apply (xt_mod_zero16 BH bh); [lia|lia|lia|lia|assumption|assumption])'
RDR = 'match goal with H : ?b % 16 = 0 |- _ => rewrite (xt_rd16_eq b ltac:(lia) H), (xt_rd2_eq b ltac:(lia) H) in * end'
HP2 = '(replace (BH - 0) with BH by lia; rewrite (xt_part_adv 1 16 IN OLD BW BH IS OS (16 * g_3) ltac:(lia) ltac:(lia) ltac:(lia)); replace (16 * g_3 + 16) with (16 * (g_3 + 1)) by lia; apply derivable1_refl)'
CLX21 = 'first [ assumption | ' + FRI + ' | ' + CLXP + ' | ' + HP2 + ' | lia | (vc_doz; lia) ]'
TACS['e21'] = 'left; intros; vc_sz; ' + GEO8 + '; ' + BH0 + '; ' + RDR + '; Exists (g_3 + 1); entailer_with ltac:(' + CLX21 + ')'

import x8_tacs5  # noqa: E402,F401
