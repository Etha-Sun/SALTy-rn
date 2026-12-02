"""entailment tactics of the AVX unit (part 2; imported at the end of avx_tacs.py)"""

FACTS_L = ('pose proof (xt_mono_mul (BH - bh) (BH - 1) IS ltac:(lia) ltac:(lia)); pose proof (Z.mul_nonneg_nonneg (BH - bh) IS ltac:(lia) ltac:(lia)); '
           'pose proof (xt_mono_mul (BH - bh + 3) (BH - 1) IS ltac:(lia) ltac:(lia)); pose proof (Z.mul_nonneg_nonneg (BH - bh + 3) IS ltac:(lia) ltac:(lia))')
GEO = ('try (pose proof (Z.mul_nonneg_nonneg (BW - 1) OS ltac:(lia) ltac:(lia))); '
       'assert (Hxn : xt_nout 8 BW BH OS = (BW - 1) * OS + 8 * BH) by reflexivity; try bdfacts4')
CLS = '(apply (proj2 (xt_strideok_iff _ _ _ _)); lia)'
PURE = '(unfold xt_nin_rows in *; vc_ulin; vc_ulsm; first [ lia | (f_equal; lia) ])'
MODL = ('(match goal with H : Z.rem (?BH - ?bh) 4 = 0 |- Z.rem (?BH - (?bh - 4)) 4 = 0 => '
        'replace (BH - (bh - 4)) with ((BH - bh) + 4) by lia; apply xt_rem4_step; [ lia | exact H ] end)')


def install(TACS):
    TACS['base0'] = 'left; intros; vc_so; vc_sz'
    TACS['base0w'] = 'left; intros; vc_so; vc_sz. Set Printing Depth 100000. Set Printing Width 220. Show'
    pre = 'left; intros; vc_so; vc_sz; ' + FACTS_L + '; ' + GEO + '; exlb; unfold xt_nin_rows in *; vc_ulin; vc_ulsm; entailer_with ltac:(lia)'
    TACS['e14pre'] = pre
    TACS['e14'] = pre + '; first [ avx_loop_chain | ' + CLS + ' | cl_ptr | ' + MODL + ' | ' + PURE + ' ]'

    TACS['ent1b'] = TACS['ent1'] + '. all: try (simpl store_array_rec; simpl repeat; entailer!)'

    TACS['ent1c'] = TACS['ent1'].replace('left; intros;', 'left; intros; change (cons (-1) (cons (-1) (cons (-1) (cons (-1) (repeat_Z 0 3))))) with xt_masktab;', 1)

    cl2 = ('first [ (replace (4 * 0) with 0 by lia; rewrite xt_part_zero by lia; entailer_with ltac:(lia)) | '
           '(sbst; vc_ulsub; first [ reflexivity | (f_equal; lia) ]) | ' + CLS + ' | lia ]')
    TACS['e2'] = 'left; intros; vc_so; vc_sz; Exists 0; entailer_with ltac:(lia); ' + cl2

    cl2b = ('first [ (replace (4 * 0) with 0 by lia; rewrite xt_part_zero by lia; entailer_with ltac:(lia)) | '
            '(sbst; vc_ulsub; first [ reflexivity | (f_equal; lia) ]) | ' + CLS + ' | (unfold xt_nin_rows in *; vc_ulin; vc_ulsm; lia) | lia ]')
    TACS['e2'] = ('left; intros; vc_so; vc_sz; try (pose proof (Z.mul_nonneg_nonneg (BW - 1) OS ltac:(lia) ltac:(lia))); try (pose proof (Z.mul_nonneg_nonneg (BH - 1) IS ltac:(lia) ltac:(lia))); '
                  'assert (Hxn : xt_nout 8 BW BH OS = (BW - 1) * OS + 8 * BH) by reflexivity; Exists 0; entailer_with ltac:(lia); ' + cl2b)

    TACS['e4'] = ('left; intros; vc_so; vc_sz; ' + GEO + '; exg4; entailer_with ltac:(lia); first [ ' + CLS + ' | ' + PURE + ' ]')
    TACS['e5'] = ('left; intros; vc_so; vc_sz; ' + GEO + '; exg4; entailer_with ltac:(lia); first [ ' + CLS + ' | cl_ptr | (rewrite ?Z.add_0_r in *; cl_ptr) | '
                  '(replace (BH - BH) with 0 by lia; entailer_with ltac:(lia); fail) | (rewrite ?Z.add_0_r in *; rewrite ?xt_al0 in *; replace (BH - BH) with 0 by lia; cl_ptr) | ' + PURE + ' ]')

    body = ('intros; vc_so; vc_sz; ' + GEO + '; exg4; entailer_with ltac:(lia); first [ ' + CLS + ' | cl_ptr | (rewrite ?Z.add_0_r in *; cl_ptr) | ' + PURE + ' ]')
    TACS['e4g'] = 'first [ (left; ' + body + ') | (' + body + ') ]'

    rem2 = ('try (match goal with H : ?r = xt_min ?a 3 |- _ => pose proof (xt_min_rem r a H ltac:(lia)) as Hnr; pose proof (xt_lxor3 r ltac:(lia)) end)')
    body3 = ('intros; vc_so; vc_sz; ' + GEO + '; try (prop_apply (xt_masktab_valid2 (&("mask_table"))); Intros); try (unfold Arch64.addr_max_unsigned in *); ' + rem2 + '; exg4; entailer_with ltac:(lia); first [ ' + CLS + ' | cl_ptr | '
             '(rewrite ?Z.add_0_r in *; cl_ptr) | (sbst; first [ reflexivity | lia ]) | (sbst; alx; vc_ulin; rewrite ?Z.add_0_r in *; first [ (f_equal; lia) | lia ]) | (alx; rewrite ?Z.add_0_r in *; rewrite ?Z.mul_0_l in *; rewrite ?Z.add_0_r in *; cl_ptr) | ' + PURE + ' ]')
    TACS['e3'] = 'first [ (left; ' + body3 + ') | (' + body3 + ') ]'

    def mk(ex):
        b = ('intros; vc_so; vc_sz; ' + GEO + '; try (prop_apply (xt_masktab_valid2 (&("mask_table"))); Intros); ' + rem2 + '; ' + ex + '; entailer_with ltac:(lia); first [ ' + CLS + ' | cl_ptr | '
             '(rewrite ?Z.add_0_r in *; cl_ptr) | (sbst; first [ reflexivity | lia ]) | (sbst; alx; vc_ulin; rewrite ?Z.add_0_r in *; first [ (f_equal; lia) | lia ]) | (alx; rewrite ?Z.add_0_r in *; rewrite ?Z.mul_0_l in *; rewrite ?Z.add_0_r in *; cl_ptr) | (vc_minid; cl_ptr) | (assert (Hb1 : bh = 1) by lia; subst bh; vc_minid; cl_ptr) | (vc_minid; sbst; vc_ulin; first [ (f_equal; lia) | lia ]) | ' + PURE + ' ]')
        return 'first [ (left; ' + b + ') | (' + b + ') ]'
    TACS['e15'] = mk('exw8 "v2_0"; exg4')
    TACS['e16'] = mk('exw8 "v2_1"; exw8 "v2_0"; exg4')

    import avx_tacs as _T

    def mkv(ex, offs, tailr):
        facts = _T.ml_tail_pre(tailr)
        b = ('intros; vc_so; vc_sz; ' + facts + '; ' + GEO + '; try (prop_apply (xt_masktab_valid2 (&("mask_table"))); Intros); ' + rem2 + '; ' + ex + '; ' + offs
             + '; unfold xt_nin_rows in *; vc_ulin; vc_ulsm; entailer_with ltac:(lia); first [ ' + CLS + ' | cl_ptr | '
             '(rewrite ?Z.add_0_r in *; cl_ptr) | (sbst; first [ reflexivity | lia ]) | (sbst; alx; vc_ulin; rewrite ?Z.add_0_r in *; first [ (f_equal; lia) | lia ]) | (vc_minid; cl_ptr) | '
             '(assert (Hb1 : bh = 1) by lia; subst bh; vc_minid; cl_ptr) | (vc_minid; sbst; vc_ulin; first [ (f_equal; lia) | lia ]) | (try (assert (Hb1 : bh = 1) by lia; subst bh); vc_minid; sbst; first [ lia | (vc_ulsm; lia) | (f_equal; lia) ]) | ' + PURE + ' ]')
        return 'first [ (left; ' + b + ') | (' + b + ') ]'
    TACS['e15v'] = mkv('exg4', 'try avx_t0off', 1)
    TACS['e16v'] = mkv('exg4', 'try avx_t0off; try (avx_t1off 1)', 2)

    def mkt(ex, offs, tailr, extra=''):
        facts = _T.ml_tail_pre(tailr)
        b = ('intros; vc_so; vc_sz; ' + facts + '; ' + GEO + '; try (pose proof (xt_bits4 bh ltac:(lia) ltac:(lia))); try (prop_apply (xt_masktab_valid2 (&("mask_table"))); Intros); ' + rem2 + '; ' + ex + '; ' + offs
             + '; unfold xt_nin_rows in *; vc_ulin; vc_ulsm; rewrite ?xt_net0, ?xt_net1, ?xt_net2, ?xt_net3, ?xt_lo0, ?xt_lo1; entailer_with ltac:(lia); ' + extra + 'first [ ' + CLS + ' | cl_ptr | '
             '(rewrite ?Z.add_0_r in *; cl_ptr) | (sbst; first [ reflexivity | lia ]) | (vc_minid; sbst; vc_ulin; first [ (f_equal; lia) | lia ]) | '
             '(try (assert (Hb1 : bh = 1) by lia; subst bh); vc_minid; sbst; first [ lia | (vc_ulsm; lia) | (f_equal; lia) ]) | ' + PURE + ' ]')
        return 'first [ (left; ' + b + ') | (' + b + ') ]'
    TACS['e17'] = mkt('extail2', 'try avx_t0off; try (avx_t1off 1); try (avx_t1off 2)', 2)

    TACS['e18'] = mkt('extail2', 'try avx_t0off; try (avx_t1off 1); try (avx_t1off 2)', 2,
                      extra='first [ avx_carve | avx_join2 | idtac ]; ')

    qpre = ('try (first [ (assert (Hq : Z.quot bh 2 = 1) by lia; rewrite Hq in *) | (assert (Hq0 : Z.quot bh 2 = 0) by lia; rewrite Hq0 in *) ]); ')

    def mkq(ex, offs, tailr, extra=''):
        t = mkt(ex, offs, tailr, extra)
        return t.replace("try (pose proof (xt_bits4 bh ltac:(lia) ltac:(lia))); ", "try (pose proof (xt_bits4 bh ltac:(lia) ltac:(lia))); " + qpre)
    TACS['e26'] = mkq('extail2', 'try avx_t0off; try (avx_t1off 1); try (avx_t1off 2)', 2, extra='first [ avx_carve | avx_join2 | idtac ]; ')

    TACS['e26c'] = mkq('extail2', 'try avx_t0off; try (avx_t1off 1); try (avx_t1off 2)', 2,
                       extra='first [ avx_carve | avx_join2 | (avx_tc 2 0) | (avx_tc 1 0) | (avx_tc 1 1) | idtac ]; ')

    TACS['e26d'] = mkq('extail2', 'try avx_t0off; try (avx_t1off 1); try (avx_t1off 2)', 2,
                       extra='first [ avx_carve | avx_join2 | (avx_tc 2 0) | (avx_tc 1 0) | (avx_tc 1 1) | (match goal with |- UCharArray.full ?p ?n (xt_part ?E ?W ?IN ?OLD ?BW ?BH ?IS ?OS ?J ?a) |-- UCharArray.full ?p ?n (xt_part _ _ _ _ _ _ _ _ _ ?b) => let Hab := fresh "Hab" in assert (Hab : xt_part E W IN OLD BW BH IS OS J a = xt_part E W IN OLD BW BH IS OS J b) by (f_equal; lia); rewrite Hab; apply derivable1_refl end) | idtac ]; ')

    qsplit = ('try (assert (Hq : Z.quot bh 2 = 0 \\/ Z.quot bh 2 = 1) by lia; destruct Hq as [Hq | Hq]; rewrite Hq in *); ')

    def mkq2(ex, offs, tailr, extra=''):
        t = mkt(ex, offs, tailr, extra)
        return t.replace("try (pose proof (xt_bits4 bh ltac:(lia) ltac:(lia))); ", "try (pose proof (xt_bits4 bh ltac:(lia) ltac:(lia))); " + qsplit)
    cl35 = ('first [ avx_carve | avx_join2 | (avx_tc 2 0) | (avx_tc 1 0) | (avx_tc 1 1) | '
            '(match goal with |- UCharArray.full ?p ?n (xt_part ?E ?W ?IN ?OLD ?BW ?BH ?IS ?OS ?J ?a) |-- UCharArray.full ?p ?n (xt_part _ _ _ _ _ _ _ _ _ ?b) => let Hab := fresh "Hab" in assert (Hab : xt_part E W IN OLD BW BH IS OS J a = xt_part E W IN OLD BW BH IS OS J b) by (f_equal; lia); rewrite Hab; apply derivable1_refl end) | idtac ]; ')
    TACS['e35'] = mkq2('exg4', 'try avx_t0off; try (avx_t1off 1); try (avx_t1off 2)', 2, extra=cl35)

    TACS['e35b'] = TACS['e35'].replace("try (pose proof (xt_bits4 bh ltac:(lia) ltac:(lia))); ", "try (assert (Hb0 : bh = 0) by lia; subst bh); try (pose proof (xt_bits4 bh ltac:(lia) ltac:(lia))); ")

    def mkt_try(*a, **k):
        import re
        t = mkt(*a, **k)
        f = _T.ml_tail_pre(a[2])
        ft = '; '.join('try (%s)' % x for x in f.split('; '))
        return t.replace(f, ft)
    qs0 = "try (assert (Hb0 : bh = 0) by lia; subst bh; try (rewrite (Z.quot_0_l 2 ltac:(lia)) in *)); "
    t35c = mkt_try('exg4', 'try avx_t0off; try (avx_t1off 1); try (avx_t1off 2)', 2, extra=cl35)
    t35c = t35c.replace("try (pose proof (xt_bits4 bh ltac:(lia) ltac:(lia))); ", qs0 + "try (pose proof (xt_bits4 bh ltac:(lia) ltac:(lia))); " + qsplit)
    TACS['e35c'] = t35c

    pre36 = ('intros; vc_so; vc_sz; vc_doz; ' + GEO + '; pose proof (xt_rd4_bh BH bh ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)); pose proof (xt_rd2_bh4 BH bh ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)); '
             'pose proof (xt_bits4 bh ltac:(lia) ltac:(lia)); exg4p; Exists (xt_rd BH 2); Exists (xt_rd BH 4); entailer_with ltac:(lia)')
    body36 = pre36 + '; first [ avx_adv | ' + CLS + ' | (sbst; rewrite ?xt_al0 in *; vc_ulsub; vc_ulinA; first [ reflexivity | (f_equal; lia) | lia ]) | (sbst; vc_ulsub; vc_ulinA; first [ reflexivity | (f_equal; lia) | lia ]) | lia | ' + PURE + ' ]'
    TACS['e36'] = 'first [ (left; ' + body36 + ') | (' + body36 + ') ]'
