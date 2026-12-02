"""tactics for the unit with shorthand cuts (xt_nwM / xt_pcM): store-cut steps (e5d), last store (e20d), first cut (e4d)"""
from x8_tacs import TACS, GEO8, FRI
from x8_tacs5 import PURE, PA, ZV, GEO5, EXR8
from x8_tacs20 import GUARD, MOD16, AND, OR

ZSD = '(rewrite Zlength_xt_pcM; first [ assumption | lia ])'
PCS = '(first [ ' + ' | '.join('apply xt_pcM_S%d' % k for k in range(16)) + ' ])'
STEPD = '(eapply xt8_stepS; [ ' + PCS + ' | assumption | assumption | assumption | ' + PA + ' | ' + PA + ' | ' + ZSD + ' | ' + ZV + ' | ' + PURE + ' ])'
CLS5D = 'first [ ' + STEPD + ' | ' + PURE + ' | ' + PA + ' | lia ]'
TACS['e5d'] = 'left; intros; vc_sz; ' + GEO8 + '; ' + GEO5 + '; ' + EXR8 + '; Exists g_2; entailer_with ltac:(' + CLS5D + ')'

# wit 20: the last store; names are used after the entailer in a second sentence
HEAP20D = ('(assert (HR : 0 <= rem ' + AND + ' rem <= 15 ' + AND + ' 16 * g_3 + rem < BW ' + AND + ' (rem = 15 ' + OR + ' 16 * g_3 + rem = BW - 1)) by (vc_min; sbst; lia); '
           'destruct HR as (HR0 & HR1 & HR2 & HR3); '
           'assert (HOS : BW = 1 ' + OR + ' BH <= OS) by (match goal with H : xt_strideok 1 BW BH OS = 1 |- _ => pose proof (proj1 (xt_strideok_iff _ _ _ _) H) as HH; lia end); '
           'eapply derivable1_trans; [ eapply xt8_joinS; [ apply xt_pcM_S15 | assumption | assumption | assumption | ' + ZSD + ' | ' + ZV + ' ] | '
           'rewrite (xt_pcM_16 IN OLD BW BH IS OS g_3 (BH - bh) rem ltac:(lia) ltac:(lia) ltac:(lia) HOS ltac:(lia) ltac:(lia) HR0 HR1 ltac:(lia) HR2 HR3 ltac:(lia) ltac:(lia)); '
           'replace (BH - bh + 16) with (BH - (bh - 16)) by lia; apply derivable1_refl ])')
CLS20D = GUARD + '; first [ ' + FRI + ' | ' + MOD16 + ' | ' + PURE + ' | lia ]'
EX20 = '; '.join(['Exists g_3', 'Exists (xt_min (BW - 16 * g_3 - 1) 15)', 'Exists (unsigned_last_nbits (PO + 16 * g_3 * OS - 16) 64)',
                  'Exists (unsigned_last_nbits (PI + 16 * g_3) 64)', 'Exists (BW - 16 * g_3)', 'Exists g_3', 'Exists PI', 'Exists PO', 'Exists IS', 'Exists OS', 'Exists BH',
                  'Exists 16', 'Exists 16', 'Exists 16', 'Exists 16', 'Exists (unsigned_last_nbits (16 - xt_rd BH 16 * IS) 64)',
                  'Exists (unsigned_last_nbits (16 * OS - xt_rd BH 2 - 16) 64)', 'Exists (unsigned_last_nbits (- OS) 64)', 'Exists (xt_rd BH 2)', 'Exists (xt_rd BH 16)'])
TACS['e20d'] = ('left; intros; vc_sz; ' + GEO8 + '; try (pose proof (Z.mul_nonneg_nonneg g_3 OS ltac:(lia) ltac:(lia))); ' + EX20 + '; entailer_with ltac:(' + CLS20D + ').\n  ' + HEAP20D)

# ---- wit 4: the registers v0_k come out of the unpack network (tree of 16 loads) = xt_nwM, and the first carve of the output window
def _reg_k(k):
    nwk = 'first [ ' + ' | '.join('rewrite xt_nw_%d' % j for j in range(16)) + ' ]'
    return ('(match goal with |- ?L |-- _ => match L with context [UIntArray.full ?p 4 ?T] => constr_eq p (&( &( "v0_%d" ) ->' % k +
            'ₛ "s")); replace T with (xt_nwM IN (16 * g_3) (BH - bh) IS %d) by (rewrite xt_nwM_unfold; ' % k + nwk +
            '; rewrite ?xt_LD_unfold; rewrite Hbw; reflexivity) end end)')


REG16 = '; '.join(_reg_k(k) for k in range(16))
CARVE4 = '(rewrite ?xt_pcM_0; eapply xt8_carve; [ ' + PURE + ' | ' + PA + ' | ' + PA + ' | (rewrite Zlength_xt_part; lia) ])'
CLS4D = GUARD + '; first [ ' + PURE + ' | lia ]'
TACS['e4d'] = ('left; intros; vc_sz; ' + GEO8 + '; try (pose proof (Z.mul_nonneg_nonneg g_3 OS ltac:(lia) ltac:(lia))); try (assert (HR : 0 <= rem) by (vc_min; sbst; lia); pose proof (Z.mul_nonneg_nonneg rem OS HR ltac:(lia))); '
               + 'assert (HM : (16 * g_3 + rem) * OS <= (BW - 1) * OS) by (apply xt_mono_mul; [lia | (vc_min; sbst; lia)]); '
               + 'assert (HN : xt_nout 1 BW BH OS = (BW - 1) * OS + BH) by (unfold xt_nout; lia); '
               + EXR8 + '; Exists g_3; entailer_with ltac:(' + CLS4D + ').\n  assert (Hbw : BW - block_width = 16 * g_3) by lia.\n  ' + REG16 + '.\n  entailer_with ltac:(' + CLS4D + ').\n  ' + CARVE4)

import x8_tacsE  # noqa: E402,F401
