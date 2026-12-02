"""tactics of wit 20 (the last store of the strip, back edge of the row loop); imported by x8_tacs5"""
from x8_tacs import TACS, GEO8, FRI
from x8_tacs5 import PURE, ZS, ZV

AND = '/' + '\\'
OR = '\\' + '/'
HEAP20 = ('(assert (HR : 0 <= rem ' + AND + ' rem <= 15 ' + AND + ' 16 * g_3 + rem < BW ' + AND + ' (rem = 15 ' + OR + ' 16 * g_3 + rem = BW - 1)) by (vc_min; sbst; lia); '
          'destruct HR as (HR0 & HR1 & HR2 & HR3); '
          'assert (HOS : BW = 1 ' + OR + ' BH <= OS) by (match goal with H : xt_strideok 1 BW BH OS = 1 |- _ => pose proof (proj1 (xt_strideok_iff _ _ _ _) H) as HH; lia end); '
          'eapply derivable1_trans; [ eapply xt8_join; [ assumption | assumption | assumption | ' + ZS + ' | ' + ZV + ' ] | '
          'rewrite (xt_chain16u IN OLD BW BH IS OS g_3 (BH - bh) rem ltac:(lia) ltac:(lia) ltac:(lia) HOS ltac:(lia) ltac:(lia) HR0 HR1 ltac:(lia) HR2 HR3 ltac:(lia) ltac:(lia)); '
          'replace (BH - bh + 16) with (BH - (bh - 16)) by lia; apply derivable1_refl ])')
MOD16 = '(match goal with |- Z.rem (?B - (?b - 16)) 16 = 0 => replace (B - (b - 16)) with ((B - b) + 16) by lia; apply xt_rem16_step; [ lia | assumption ] end)'
GUARD = '(match goal with |- ?a |-- ?b => fail 1 | _ => idtac end)'
CLS20 = GUARD + '; first [ ' + FRI + ' | ' + MOD16 + ' | ' + PURE + ' | lia ]'
EX20 = '; '.join(['Exists g_3', 'Exists (xt_min (BW - 16 * g_3 - 1) 15)', 'Exists (unsigned_last_nbits (PO + 16 * g_3 * OS - 16) 64)',
                  'Exists (unsigned_last_nbits (PI + 16 * g_3) 64)', 'Exists (BW - 16 * g_3)', 'Exists g_3', 'Exists PI', 'Exists PO', 'Exists IS', 'Exists OS', 'Exists BH',
                  'Exists 16', 'Exists 16', 'Exists 16', 'Exists 16', 'Exists (unsigned_last_nbits (16 - xt_rd BH 16 * IS) 64)',
                  'Exists (unsigned_last_nbits (16 * OS - xt_rd BH 2 - 16) 64)', 'Exists (unsigned_last_nbits (- OS) 64)', 'Exists (xt_rd BH 2)', 'Exists (xt_rd BH 16)'])
TACS['e20'] = ('left; intros; vc_sz; ' + GEO8 + '; try (pose proof (Z.mul_nonneg_nonneg g_3 OS ltac:(lia) ltac:(lia))); ' + EX20 + '; entailer_with ltac:(' + CLS20 + ').\n  ' + HEAP20)

import x8_tacsD  # noqa: E402,F401
