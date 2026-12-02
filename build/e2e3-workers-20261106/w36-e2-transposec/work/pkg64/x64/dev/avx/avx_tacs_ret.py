"""return-witness tactics; imported at the end of avx_tacs.py"""


def install(TACS):
    core = 'intros; vc_doz; rewrite xt_part_final2 by lia; apply derivable1_refl'
    TACS['retk2'] = 'first [ (' + core + ') | (left; ' + core + ') | (right; ' + core + ') ]'
    mn = 'intros; rewrite xt_min_id2 by lia; entailer!'
    TACS['minr1'] = 'first [ (' + mn + ') | (left; ' + mn + ') | (right; ' + mn + ') ]'
    rd = 'intros; apply xt_rd_land4; lia'
    rd2 = 'intros; entailer_with ltac:(apply xt_rd_land4; lia)'
    TACS['rdr1'] = 'first [ (left; ' + rd2 + ') | (right; ' + rd2 + ') | (' + rd + ') ]'


def install2(TACS):
    facts = ('pose proof (xt_mono_mul (BH - bh) (BH - 1) IS ltac:(lia) ltac:(lia)); pose proof (Z.mul_nonneg_nonneg (BH - bh) IS ltac:(lia) ltac:(lia)); '
             'pose proof (xt_mono_mul (BH - bh + 3) (BH - 1) IS ltac:(lia) ltac:(lia)); pose proof (Z.mul_nonneg_nonneg (BH - bh + 3) IS ltac:(lia) ltac:(lia))')
    TACS['e6a'] = 'left; intros; vc_so; vc_sz; ' + facts + '; exloop; unfold xt_nin_rows in *; vc_ulin; vc_ulsm; entailer_with ltac:(lia)'


def install3(TACS):
    facts = ('pose proof (xt_mono_mul (BH - bh) (BH - 1) IS ltac:(lia) ltac:(lia)); pose proof (Z.mul_nonneg_nonneg (BH - bh) IS ltac:(lia) ltac:(lia)); '
             'pose proof (xt_mono_mul (BH - bh + 3) (BH - 1) IS ltac:(lia) ltac:(lia)); pose proof (Z.mul_nonneg_nonneg (BH - bh + 3) IS ltac:(lia) ltac:(lia))')
    pre = ('left; intros; vc_so; vc_sz; ' + facts + '; exloop; unfold xt_nin_rows in *; vc_ulin; vc_ulsm; avx_loop_offs; rewrite ?xt_net0, ?xt_net1, ?xt_net2, ?xt_net3')
    TACS['e6b'] = pre + '; entailer_with ltac:(lia)'


def install4(TACS):
    facts = ('pose proof (xt_mono_mul (BH - bh) (BH - 1) IS ltac:(lia) ltac:(lia)); pose proof (Z.mul_nonneg_nonneg (BH - bh) IS ltac:(lia) ltac:(lia)); '
             'pose proof (xt_mono_mul (BH - bh + 3) (BH - 1) IS ltac:(lia) ltac:(lia)); pose proof (Z.mul_nonneg_nonneg (BH - bh + 3) IS ltac:(lia) ltac:(lia))')
    pre = ('left; intros; vc_so; vc_sz; ' + facts + '; try (pose proof (Z.mul_nonneg_nonneg (BW - 1) OS ltac:(lia) ltac:(lia))); bdfacts4; exloop; '
           'unfold xt_nin_rows in *; vc_ulin; vc_ulsm; avx_loop_offs; rewrite ?xt_net0, ?xt_net1, ?xt_net2, ?xt_net3; entailer_with ltac:(lia)')
    CL = ('first [ (unfold xt_nout in *; avx_carve) | (apply (proj2 (xt_strideok_iff _ _ _ _)); lia) | '
          '(unfold xt_nout, xt_nin_rows in *; vc_ulin; vc_ulsm; first [ lia | (f_equal; lia) ]) ]')
    TACS['e6c'] = pre + '; ' + CL


def install5(TACS):
    base = TACS['e6c'][:TACS['e6c'].index('; first [ (unfold xt_nout in *; avx_carve)')]
    TACS['e6d1'] = base + '; try (unfold xt_nout in *; avx_carve)'
    TACS['e6d2'] = base + '; try (apply (proj2 (xt_strideok_iff _ _ _ _)); lia)'


def install6(TACS):
    facts = ('pose proof (xt_mono_mul (BH - bh) (BH - 1) IS ltac:(lia) ltac:(lia)); pose proof (Z.mul_nonneg_nonneg (BH - bh) IS ltac:(lia) ltac:(lia)); '
             'pose proof (xt_mono_mul (BH - bh + 3) (BH - 1) IS ltac:(lia) ltac:(lia)); pose proof (Z.mul_nonneg_nonneg (BH - bh + 3) IS ltac:(lia) ltac:(lia))')
    pre = ('left; intros; vc_so; vc_sz; ' + facts + '; try (pose proof (Z.mul_nonneg_nonneg (BW - 1) OS ltac:(lia) ltac:(lia))); '
           'assert (Hxn : xt_nout 8 BW BH OS = (BW - 1) * OS + 8 * BH) by reflexivity; bdfacts4; exloop; '
           'unfold xt_nin_rows in *; vc_ulin; vc_ulsm; avx_loop_offs; rewrite ?xt_net0, ?xt_net1, ?xt_net2, ?xt_net3; entailer_with ltac:(lia)')
    CL = ('first [ avx_carve | (apply (proj2 (xt_strideok_iff _ _ _ _)); lia) | '
          '(unfold xt_nin_rows in *; vc_ulin; vc_ulsm; first [ lia | (f_equal; lia) ]) ]')
    TACS['e6e'] = pre + '; ' + CL
    TACS['ev_pre'] = pre


def install7(TACS):
    pre = TACS['ev_pre']
    CL = ('first [ avx_carve | avx_join | (apply (proj2 (xt_strideok_iff _ _ _ _)); lia) | '
          '(unfold xt_nin_rows in *; vc_ulin; vc_ulsm; first [ lia | (f_equal; lia) ]) ]')
    TACS['e7'] = pre + '; ' + CL


def install8(TACS):
    TACS['ev_pre'] = TACS['ev_pre'].replace('; avx_loop_offs;', '; try avx_loop_offs;').replace('bdfacts4;', 'try bdfacts4;')
    TACS['e7'] = TACS['ev_pre'] + '; ' + ('first [ avx_carve | avx_join | (apply (proj2 (xt_strideok_iff _ _ _ _)); lia) | '
                                          '(unfold xt_nin_rows in *; vc_ulin; vc_ulsm; first [ lia | (f_equal; lia) ]) ]')


def install9(TACS):
    TACS['ev_pre_only'] = TACS['ev_pre']


def install10(TACS):
    CL = ('first [ avx_carve | avx_join2 | (apply (proj2 (xt_strideok_iff _ _ _ _)); lia) | '
          '(unfold xt_nin_rows in *; vc_ulin; vc_ulsm; first [ lia | (f_equal; lia) ]) ]')
    TACS['e7'] = TACS['ev_pre'] + '; ' + CL
