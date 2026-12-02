"""third part of the tactic table of the x24 unit: the entailments of the 4-row loop"""
from tacs24b import LIA2, ULEQ, ULEQ2, ALX, EXG, NONNEG, rfs


import re
from pathlib import Path
_GOAL = {}


def goal_text(stem='u1'):
    if stem not in _GOAL:
        _GOAL[stem] = (Path(__file__).resolve().parent / ('gen_' + stem) / (stem + '_exp_goal.v')).read_text()
    return _GOAL[stem]


def binders(short, stem='u1'):
    """the existential binders (names) of the right-hand side of an entailment VC, outermost first"""
    g = goal_text(stem)
    pre = 'xnn_x24_transposec_ukernel__4x4_ssse3_'
    i = g.index('Definition ' + pre + short + ' :=')
    j = g.find('Definition', i + 10)
    s = g[i:j]
    k = s.index('|--')
    m = re.match(r'\s*EX ((?:\([\w]+: [^)]*\)\)?\s*)+),', s[k + 3:])
    if not m:
        return []
    return re.findall(r'\((\w+): ', m.group(1))


def reg_of(b):
    if b.startswith('G'):
        return None
    m = re.fullmatch(r'([ABCHRSQDE])(\d+)', b)
    k = int(m.group(2))
    return {'A': 'v%d' % k, 'B': 'v1_%d' % k, 'C': 'v3_%d' % k, 'H': 'qcpv_h%d' % k, 'R': 'v4_%d' % k, 'S': 'v4_%d' % k, 'Q': 'v4_%d' % k,
            'D': 'qcpv_dup%d' % (1 + 3 - k), 'E': 'qcpv_dup%d' % k}[m.group(1)]


def exists_seq(short):
    out = []
    for b in binders(short):
        r = reg_of(b)
        out.append(EXG if r is None else 'exw "%s"' % r)
    return '; '.join(out)


def exw(names):
    return '; '.join('exw "%s"' % n for n in names)


JREGS = ['v0', 'v1', 'v2', 'v3', 'v1_0', 'v1_1', 'v1_2', 'v1_3', 'v3_0', 'v3_1', 'v3_2', 'qcpv_h1', 'qcpv_h2', 'qcpv_h3', 'qcpv_h4']
V4 = ['v4_0', 'v4_1', 'v4_2', 'v4_3']
PREL = ('left; intros; vc_so; vc_sz; gfs; ' + NONNEG + '; ' + rfs(range(4)) + '; try bdfacts24; unfold xt_nout, xt_nin_rows in *; vc_ulin; vc_ulsm')


# rows of the loaded input: L_r = x86_mm_loadu_si128_b IN (i_r - PI), the hypotheses i_r = PI + 12 * G + (BH - bh) * IS + r * IS (unwrapped by vc_ulsm)
ROWS24 = ('intros ?r ?Hr ?k ?Hk; (assert (r = 0 \\/ r = 1 \\/ r = 2 \\/ r = 3) as Hrr by lia; destruct Hrr as [-> | [-> | [-> | ->]]]); '
          'first [ (exfalso; lia) | (cbv [xsel]; cbn [Z.eqb Pos.eqb]; cbv iota; rewrite loadb_xb by assumption; f_equal; try vc_minid; vc_ulin; vc_ulsm; lia) ]')


def cl3_apply(n):
    return ('first [ change (xt_colok3 IN IS (4 * G + C) IR 0 LEN (xn24 L0 L1 L2 L3 C) = 1); '
            'apply (colok3_net IN IS G IR ' + n + ' C L0 L1 L2 L3 ltac:(lia) ltac:(lia)); ' + ROWS24 + ' ]')


def cl3(n):
    pats = [
        'x86_mm_shuffle_epi8 (x86_mm_unpacklo_epi8 (x86_mm_unpacklo_epi8 ?L0 ?L1) (x86_mm_unpacklo_epi8 ?L2 ?L3)) _',
        'x86_mm_or_si128 (x86_mm_shuffle_epi8 (x86_mm_unpacklo_epi8 (x86_mm_unpacklo_epi8 ?L0 ?L1) (x86_mm_unpacklo_epi8 ?L2 ?L3)) _) _',
        'x86_mm_or_si128 (x86_mm_shuffle_epi8 (x86_mm_unpackhi_epi8 (x86_mm_unpacklo_epi8 ?L0 ?L1) (x86_mm_unpacklo_epi8 ?L2 ?L3)) _) _',
        'x86_mm_shuffle_epi8 (x86_mm_unpacklo_epi8 (x86_mm_unpackhi_epi8 ?L0 ?L1) (x86_mm_unpackhi_epi8 ?L2 ?L3)) _']
    alts = ' | '.join('(match goal with |- xt_colok3 ?IN ?IS (4 * ?G + ?C) ?IR 0 ?LEN (%s) = 1 => ' % pt + cl3_apply(n) + ' end)' for pt in pats)
    return 'first [ ' + alts + ' ]'


CARVE24 = ('(match goal with |- UCharArray.full ?p ?n ?S |-- UCharArray.full _ ?a _ ** (UCharArray.undef_full ?o ?m ** _) => '
           'let Ho := fresh "Ho" in assert (Ho : o = p + a) by lia; rewrite Ho; apply (xt_split3r p n S a m ltac:(lia) ltac:(lia) ltac:(lia) ltac:(zl_chain)) end)')


STEP24 = ('(match goal with |- UCharArray.full ?o ?wa ?V ** (UCharArray.undef_full _ _ ** (UCharArray.full ?P ?a (sublist 0 ?a ?S) ** _)) |-- UCharArray.full _ ?b (sublist 0 ?b ?S2) ** (UCharArray.undef_full ?x ?wb ** _) => '
          'eapply (xt24_step wa wb P _ S S2 a b V o x eq_refl); [ lia | lia | lia | lia | lia | lia | lia | zl_chain | (first [ (rewrite Zlength_xt_cols by lia; lia) | (zl_data; lia) ]) | lia ] end)')


CLHI = ('(match goal with |- xt_colok3 ?IN ?IS ?JC ?IR 8 4 (x86_mm_unpackhi_epi64 ?R ?R) = 1 => '
        'apply (colok3_hi IN IS JC IR 0 12 R ltac:(lia) ltac:(assumption)) end)')


CONVST = ('repeat match goal with H : ?x = x86_mm_cvtsi128_si32 _ |- _ => is_var x; subst x | H : ?x = x86_mm_extract_epi16 _ _ |- _ => is_var x; subst x end; '
          'repeat first [ (match goal with |- context [le_bytes_u (unsigned_last_nbits (x86_mm_cvtsi128_si32 ?R) 32) 4] => change (le_bytes_u (unsigned_last_nbits (x86_mm_cvtsi128_si32 R) 32) 4) with (xt_s4 R) end) | '
          '(match goal with |- context [le_bytes_u (unsigned_last_nbits (x86_mm_cvtsi128_si32 ?R) 16) 2] => change (le_bytes_u (unsigned_last_nbits (x86_mm_cvtsi128_si32 R) 16) 2) with (xt_s2 R) end) | '
          '(match goal with |- context [le_bytes_u (unsigned_last_nbits (x86_mm_extract_epi16 ?R ?I) 16) 2] => change (le_bytes_u (unsigned_last_nbits (x86_mm_extract_epi16 R I) 16) 2) with (xt_e2 R I) end) ]')
RWST = (CONVST + '; repeat first [ '
        '(match goal with |- context [x86_store_bytes_u ?R 8] => match goal with H : xt_colok3 ?IN ?IS ?JC ?IR ?OFF ?LEN R = 1 |- _ => rewrite (xt_store_l8 IN IS JC IR OFF LEN R ltac:(lia) H) end end) | '
        '(match goal with |- context [xt_s4 ?R] => match goal with H : xt_colok3 ?IN ?IS ?JC ?IR ?OFF ?LEN R = 1 |- _ => rewrite (xt_store_s4 IN IS JC IR OFF LEN R ltac:(lia) H) end end) | '
        '(match goal with |- context [xt_s2 ?R] => match goal with H : xt_colok3 ?IN ?IS ?JC ?IR ?OFF ?LEN R = 1 |- _ => rewrite (xt_store_s2 IN IS JC IR OFF LEN R ltac:(lia) H) end end) | '
        '(match goal with |- context [xt_e2 ?R 2] => match goal with H : xt_colok3 ?IN ?IS ?JC ?IR ?OFF ?LEN R = 1 |- _ => rewrite (xt_store_e2_4 IN IS JC IR OFF LEN R ltac:(lia) H) end end) | '
        '(match goal with |- context [xt_one (xt_s1 ?R)] => match goal with H : xt_colok3 ?IN ?IS ?JC ?IR ?OFF ?LEN R = 1 |- _ => rewrite (xt_store_s1 IN IS JC IR OFF LEN R ltac:(lia) H) end end) ]; '
        'try rewrite ?Z.add_0_l')


JOIN24 = ('(match goal with |- UCharArray.full ?o ?wa ?V ** (UCharArray.undef_full _ _ ** (UCharArray.full ?P ?a (sublist 0 ?a ?S) ** _)) |-- UCharArray.full _ _ (xt_put _ _ _) => '
          'eapply (xt24_join wa P _ S _ a V o eq_refl); [ lia | lia | lia | lia | zl_chain | (first [ (rewrite Zlength_xt_cols by lia; lia) | (zl_data; lia) ]) ] end)')
CHAIN24 = ('(match goal with |- UCharArray.full ?p ?n (xt_put _ _ _) |-- UCharArray.full ?p ?n (xt_part 3 4 ?IN ?OLD ?BW ?BH ?IS ?OS (4 * ?G) ?IR2) => '
           'match goal with |- context [xt_put _ (_ + xt_al 3 ?w _ + 3 * ?irow) _] => '
           'rewrite (xt_chain24 IN OLD BW BH IS OS G w irow 4 8 ltac:(right; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold xt_nout; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)); '
           'replace (irow + 4) with IR2 by lia; apply derivable1_refl end end)')
MOD4 = ('(match goal with |- Z.rem (?BH - (?bh - 4)) 4 = 0 => replace (BH - (bh - 4)) with ((BH - bh) + 4) by lia; apply xt_rem4_step; [ lia | assumption ] end)')
STRIDE = ('try (pose proof (proj1 (xt_strideok_all_iff 3 BW BH OS) ltac:(assumption))); try (pose proof (proj1 (xt_strideok_all_iff 3 BH BW IS) ltac:(assumption)))')


def install(TACS):
    TACS['loop_pre'] = PREL
    pass


def ul64(x):
    return 'unsigned_last_nbits (%s) 64' % x


def exold_row():
    """witnesses of the stale binders of the row invariant: the facts of the alias cut for the group G itself"""
    ws = ['(' + ul64('PO + 4 * G * OS + xt_al %d (BW - 4 * G) OS' % c) + ' + 0)' for c in (3, 2, 1, 0)]
    ws += ['(' + ul64('PI + 12 * G + %d * IS' % r) + ')' for r in (3, 2, 1, 0)]
    ws += ['(BW - 4 * G)', 'G', '(' + ul64('4 * OS - BH * 3') + ')', '(' + ul64('12 - xt_rd BH 4 * IS') + ')', '(4 * IS)', '12', '4', '4']
    return 'match goal with |- context [xt_part _ _ _ _ _ _ _ _ (4 * ?G) _] => Exists G; ' + '; '.join('Exists ' + w for w in ws) + ' end'


from tacs24b import TFACTS  # noqa: E402
TPRE2 = ('left; intros; vc_so; vc_sz; gfs; ' + NONNEG + '; ' + TFACTS + '; try bdfacts24; ' + STRIDE + '; bh3; vc_num; vc_minid; vc_doz; unfold xt_nout, xt_nin_rows in *; vc_ulin; vc_ulsm')


def tactic_tail(short):
    return (TPRE2 + '; ' + exists_seq(short) + '; entailer_with ltac:(lia).\n  all: (' + alts(['assumption', 'match goal with |- _ |-- _ => apply derivable1_refl end', RWST + '; ' + STEP24, STEP24, RWST + '; ' + JOIN24, CARVE24,
                                                                      RWST + '; ' + STEP1, SUBH + '; ' + CELL1, SUBH + '; ' + JOIN1, chain24(2, 4), chain24(1, 2), HEAPPART, CLBSR, CLSAME, cl3('1'), cl3('2'), cl3('3'), ULEQ, 'lia']) + ')')



def chain24(n, a):
    return ('(match goal with |- UCharArray.full ?p ?n (xt_put _ _ _) |-- UCharArray.full ?p ?n (xt_part 3 4 ?IN ?OLD ?BW ?BH ?IS ?OS (4 * ?G) ?IR2) => '
            'match goal with |- context [xt_put _ (_ + xt_al 3 ?w _ + 3 * ?irow) _] => '
            'rewrite (xt_chain24 IN OLD BW BH IS OS G w irow %d %d ltac:(right; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold xt_nout; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)); '
            'replace (irow + %d) with IR2 by lia; apply derivable1_refl end end)' % (a, n, n) if False else
            '(match goal with |- UCharArray.full ?p ?n (xt_put _ _ _) |-- UCharArray.full ?p ?n (xt_part 3 4 ?IN ?OLD ?BW ?BH ?IS ?OS (4 * ?G) ?IR2) => '
            'match goal with |- context [xt_put _ (_ + xt_al 3 ?w _ + 3 * ?irow) _] => '
            'rewrite (xt_chain24 IN OLD BW BH IS OS G w irow %d %d ltac:(right; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold xt_nout; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)); '
            'replace (irow + %d) with IR2 by lia; apply derivable1_refl end end)' % (n, a, n))


HEAPPART = ('(match goal with |- UCharArray.full ?p ?n (xt_part _ _ _ _ _ _ _ _ _ ?ir) |-- UCharArray.full ?p ?n (xt_part _ _ _ _ _ _ _ _ _ ?ir2) => apply xt24_part_eq; lia end)')
CLSAME = ('(match goal with |- xt_colok3 ?IN ?IS ?JC ?IR ?OFF ?LEN ?R = 1 => match goal with H : xt_colok3 IN IS JC ?IR0 ?OFF0 ?LEN0 R = 1 |- _ => '
          'replace IR with IR0 by lia; replace OFF with OFF0 by lia; replace LEN with LEN0 by lia; exact H end end)')
CLBSR = ('(match goal with |- xt_colok3 ?IN ?IS ?JC ?IR2 0 ?LEN (x86_mm_bsrli_si128 ?R 6) = 1 => match goal with H : xt_colok3 IN IS JC ?IR0 0 ?LEN0 R = 1 |- _ => '
         'apply (colok3_rebase_eq IN IS JC IR0 IR2 2 0 LEN (x86_mm_bsrli_si128 R 6) ltac:(lia) ltac:(lia)); '
         'apply (colok3_bsr IN IS JC IR0 0 LEN0 R 6 ltac:(lia) ltac:(lia) H) end end)')
STEP1 = ('(match goal with |- UCharArray.full ?o ?wa ?V ** (UCharArray.undef_full _ _ ** (UCharArray.full ?P ?a (sublist 0 ?a ?S) ** _)) |-- UCharArray.full _ ?b (sublist 0 ?b ?S2) ** (?x # UChar |->_ ** _) => '
         'eapply (xt24_step_to1 wa P _ S S2 a b V o x eq_refl); [ lia | lia | lia | lia | lia | lia | zl_chain | (first [ (rewrite Zlength_xt_cols by lia; lia) | (zl_data; lia) ]) | lia ] end)')
SUBH = 'repeat match goal with H : ?x = x86_mm_cvtsi128_si32 _ |- _ => is_var x; subst x end'
HS_S1 = ('(match goal with |- xt_put ?S ?a (xt_cols ?IN ?IS ?JC ?IR ?OFF2 1) = xt_put ?S ?a (_ :: nil) => match goal with H : xt_colok3 IN IS JC IR ?OFF ?LEN ?R = 1 |- _ => '
         'rewrite (xt_store_s1e IN IS JC IR OFF OFF2 LEN R ltac:(lia) ltac:(lia) H); reflexivity end end)')
CELL1 = ('(match goal with |- UCharArray.full ?P ?a (sublist 0 ?a ?S) ** (?o # UChar |-> ?v ** _) |-- UCharArray.full _ ?b (sublist 0 ?b ?S2) ** (?x # UChar |->_ ** _) => '
         'eapply (xt1_stepS P _ S S2 a b v o x); [ ' + HS_S1 + ' | lia | lia | lia | lia | lia | zl_chain | lia ] end)')
JOIN1 = ('(match goal with |- UCharArray.full ?P ?a (sublist 0 ?a ?S) ** (?o # UChar |-> ?v ** _) |-- UCharArray.full _ _ (xt_put _ _ _) => '
         'eapply (xt1_joinS P _ S _ a v o); [ ' + HS_S1 + ' | lia | lia | lia | zl_chain ] end)')


def alts(lst):
    return 'first [ ' + ' | '.join('solve [ %s ]' % a for a in lst) + ' ]'


ALIGN = '(match goal with H : (?a + 0 * ?z) % 16 = 0 |- ?a % 16 = 0 => rewrite Z.mul_0_l, Z.add_0_r in H; exact H end)'
TPRE2M = TPRE2.replace('bh3;', '(first [ bh3 | idtac ]);')
HEAPADV = ('(match goal with |- UCharArray.full ?p ?n (xt_part 3 4 ?IN ?OLD ?BW ?BH ?IS ?OS (4 * ?g) _) |-- UCharArray.full ?p ?n (xt_part 3 4 _ _ _ _ _ _ (4 * ?g2) 0) => '
           'rewrite (xt_part_adv 3 4 IN OLD BW BH IS OS (4 * g)) by lia; replace (4 * g + 4) with (4 * g2) by lia; apply derivable1_refl end)')


def tactic_m(short):
    return (TPRE2M + '; ' + exists_seq(short) + '; entailer_with ltac:(lia).\n  all: (' + alts(['assumption', HEAPPART, chain24(1, 2), chain24(2, 4), ULEQ, 'lia']) + ')')


def tactic_outer(short):
    pre = ('left; intros; vc_so; vc_sz; gfs; ' + NONNEG + '; try bdfacts24; ' + STRIDE + '; '
           'pose proof (xt_rd4_bh BH bh ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)) as Hrd; rewrite Hrd in *; vc_doz; unfold xt_nout, xt_nin_rows in *; vc_ulin; vc_ulsm')
    ex = 'match goal with |- context [xt_part _ _ _ _ _ _ _ _ (4 * ?G) _] => Exists (G + 1); Exists (BH - bh) end'
    return (pre + '; ' + ex + '; entailer_with ltac:(lia).\n  all: (' + alts(['assumption', ALIGN, HEAPADV, ALX + '; ' + ULEQ2, ULEQ2, 'lia']) + ')')


RETK = 'intros; vc_sz; vc_doz; rewrite xt_part_final2 by lia; apply derivable1_refl'


def tactic_back(short):
    return (PREL + '; ' + STRIDE + '; ' + exold_row() + '; entailer_with ltac:(lia).\n  all: (' + alts(['assumption', CHAIN24, MOD4, ULEQ, 'lia']) + ')')


def tactic_loop(short):
    return (PREL + '; ' + exists_seq(short) + '; entailer_with ltac:(lia).\n  all: (' + alts(['assumption', RWST + '; ' + STEP24, STEP24, CARVE24, cl3('4'), CLHI, ULEQ, 'lia']) + ')')


def tactic_loop_final(short):
    return (PREL + '; ' + exists_seq(short) + '; entailer_with ltac:(lia).\n  all: (' + alts(['assumption', RWST + '; ' + JOIN24, CLHI, ULEQ, 'lia']) + ')')
