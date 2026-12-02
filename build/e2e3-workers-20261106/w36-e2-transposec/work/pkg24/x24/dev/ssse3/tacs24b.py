"""second part of the tactic table of the x24 unit: pure side conditions of the calls and the entailments"""
LIA2 = 'first [ lia | (rewrite ?Z.mul_0_l, ?Z.add_0_r; assumption) ]'


def rfs(ks):
    return '; '.join('try (pose proof (xt_mono_mul (BH - bh + %d) (BH - 1) IS ltac:(lia) ltac:(lia)); pose proof (Z.mul_nonneg_nonneg (BH - bh + %d) IS ltac:(lia) ltac:(lia)))' % (k, k) for k in ks)


def pure_with(facts):
    pre = 'intros; vc_so; vc_sz; gfs; try (pose proof (Z.mul_nonneg_nonneg (BW - 1) OS ltac:(lia) ltac:(lia))); try (pose proof (Z.mul_nonneg_nonneg (BH - 1) IS ltac:(lia) ltac:(lia))); ' + facts + '; unfold xt_nout, xt_nin_rows in *; vc_ulin; vc_ulsm'
    t = 'first [ timeout 60 vc_false | timeout 300 (' + pre + '; entailer_with ltac:(' + LIA2 + '); fail) ]'
    return 'first [ (' + t + ') | (left; ' + t + ') | (right; ' + t + ') ]'


TFACTS = '; '.join('try (pose proof (xt_mono_mul (BH - bh + %d) (BH - 1) IS ltac:(lia) ltac:(lia)); pose proof (Z.mul_nonneg_nonneg (BH - bh + %d) IS ltac:(lia) ltac:(lia)))' % (j, j) for j in range(3))
NONNEG = ('try (pose proof (Z.mul_nonneg_nonneg (BW - 1) OS ltac:(lia) ltac:(lia))); try (pose proof (Z.mul_nonneg_nonneg (BH - 1) IS ltac:(lia) ltac:(lia)))')
# tail: the three values of bh are treated separately (the clamped rows are numerals then)
TPRE = ('intros; vc_so; vc_sz; gfs; ' + NONNEG + '; ' + TFACTS + '; bh3; vc_num; vc_minid; vc_doz; unfold xt_nout, xt_nin_rows in *; vc_ulin; vc_ulsm')


def pure_tail():
    t = 'first [ timeout 60 vc_false | timeout 300 (' + TPRE + '; entailer_with ltac:(' + LIA2 + '); fail) ]'
    return 'first [ (' + t + ') | (left; ' + t + ') | (right; ' + t + ') ]'


AUXCL = ('try first [ ' + ' | '.join('solve [ %s ]' % a for a in [
    'match goal with |- xt_strideok_all _ _ _ _ = 1 => apply (proj2 (xt_strideok_all_iff _ _ _ _)); lia end',
    'match goal with |- _ |-- _ => unfold UndefStructPred__m128i; csimpl; apply derivable1_refl end',
    'rewrite ?Z.mul_0_l, ?Z.add_0_r; assumption',
    'match goal with |- _ |-- _ => apply UIntArray.full_to_undef_full end',
    'lia']) + ' ]')


def aux_with(pre):
    return ('first [ (intros Hp; unfold {NAME}_aux; ' + pre + '; entailer_with ltac:(lia); ' + AUXCL + ') | '
            '(intros Hp; ' + pre + '; entailer_with ltac:(lia); ' + AUXCL + ') ]')


NIN_ = 'xt_nin_rows BH IS (xt_last24 BW)'
NOUT_ = 'xt_nout 3 BW BH OS'
ENT1 = ('left; intros; prop_apply (xt_full_length PI (' + NIN_ + ') IN); Intros; prop_apply (xt_full_bytes PI (' + NIN_ + ') IN); Intros; '
        'prop_apply (xt_full_length PO (' + NOUT_ + ') OLD); Intros; '
        'prop_apply (valid_store_uint64 (&("input_stride")) input_stride_pre); Intros; prop_apply (valid_store_uint64 (&("output_stride")) output_stride_pre); Intros; '
        'unfold Int64.max_unsigned in *; let v := eval vm_compute in Int64.modulus in change Int64.modulus with v in *; subst; entailer_with ltac:(lia).\n  '
        'all: (first [ assumption | (match goal with H : (?a + 0 * ?z) % 16 = 0 |- ?a % 16 = 0 => rewrite Z.mul_0_l, Z.add_0_r in H; exact H end) | (match goal with |- _ |-- _ => unfold xt_pos0, xt_pos1, xt_pos2, xt_pos3, xt_pos4, xt_pos5; entailer!; fail end) | lia ])')


ULEQ = ('first [ reflexivity | (sbst; rewrite ?Z.add_0_r; vc_ulsub; vc_ulinA; vc_ulflat; first [ reflexivity | (f_equal; ring) | (f_equal; lia) | '
        '(try (pose proof (xt_last24_ge BW ltac:(lia))); try (pose proof (Z.mul_nonneg_nonneg (BW - 1) OS ltac:(lia) ltac:(lia))); try (pose proof (Z.mul_nonneg_nonneg (BH - 1) IS ltac:(lia) ltac:(lia))); unfold xt_nout, xt_nin_rows in *; '
        'match goal with |- context [unsigned_last_nbits ?e 64] => rewrite (xt_ul_small e ltac:(split; lia)) end; lia) ]) ]')
ULEQ2 = ULEQ.replace('vc_ulinA; vc_ulflat;', 'vc_ulinA; try (repeat rewrite Z.add_assoc); vc_ulflat; vc_ulB;')
assert ULEQ2 != ULEQ
HEAP0 = '(replace (4 * 0) with 0 by lia; rewrite xt_part_zero by lia; apply derivable1_refl)'
ENT2 = 'left; intros; vc_so; vc_sz; Exists 0; entailer_with ltac:(lia).\n  all: (first [ ' + HEAP0 + ' | (' + ULEQ + ') | lia ])'


EXG = 'match goal with |- context [xt_part _ _ _ _ _ _ _ _ (4 * ?G) _] => Exists G end'
ALX = 'unfold xt_al in *; repeat match goal with | |- context [Z.ltb ?c ?w] => first [ rewrite (proj2 (Z.ltb_lt c w) ltac:(lia)) | rewrite (proj2 (Z.ltb_ge c w) ltac:(lia)) ] | H : context [Z.ltb ?c ?w] |- _ => first [ rewrite (proj2 (Z.ltb_lt c w) ltac:(lia)) in H | rewrite (proj2 (Z.ltb_ge c w) ltac:(lia)) in H ] end; cbv iota'
ENTA = ('left; intros; vc_so; vc_sz; ' + EXG + '; entailer_with ltac:(lia).\n  all: (first [ (match goal with |- _ |-- _ => apply derivable1_refl end) | (' + ALX + '; ' + ULEQ + ') | (' + ULEQ + ') | lia ])')


BHBH = '(replace (BH - BH) with 0 by lia; first [ reflexivity | (match goal with |- _ |-- _ => apply derivable1_refl end) ])'
ENT6 = ('left; intros; vc_so; vc_sz; ' + EXG + '; entailer_with ltac:(lia).\n  all: (first [ ' + BHBH + ' | (match goal with |- _ |-- _ => apply derivable1_refl end) | (' + ALX + '; ' + ULEQ + ') | (' + ULEQ + ') | lia ])')


def install(TACS):
    TACS['ent6'] = ENT6
    TACS['enta'] = ENTA
    TACS['ent2'] = ENT2
    TACS['ent1'] = ENT1
    TACS['pureT'] = pure_tail()
    TACS['auxL'] = aux_with('intros; vc_so; vc_sz; gfs; ' + NONNEG + '; ' + rfs(range(4)) + '; unfold xt_nout, xt_nin_rows in *; vc_ulin; vc_ulsm')
    TACS['auxT'] = aux_with(TPRE)
    TACS['pureL'] = pure_with(rfs(range(4)))
    TACS['pureV'] = pure_with('idtac')
