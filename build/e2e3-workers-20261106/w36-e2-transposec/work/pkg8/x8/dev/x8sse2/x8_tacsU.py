"""entail tactics of the tail blocks (bh&8/4/2/1) of the x8 unit, stage 2; imported by x8_tacsT"""
import re
import x8_tacs
from x8_tacs import TACS
from x8_tacs5 import EXR8
from x8_tacs20 import AND, OR
from x8_tacsT import TAILPRE, WITG, PURET, GUARD

# the branch conditions block_width > k (k <= 15) give k <= rem; rem = 15 or the last column (HR3, tagged) is opened only inside this one assertion
# (QCP prints the condition block_width > k as block_width > k or as block_width >= k + 1)
PURET2 = ('((repeat (match goal with H3 : xt8_tag (?r = 15 ' + OR + ' _), Hk : ?bw > ?k |- _ => assert_fails (assert (k <= r) by assumption); assert (k <= r) by (unfold xt8_tag in H3; lia) end)); '
          '(repeat (match goal with H3 : xt8_tag (?r = 15 ' + OR + ' _), Hk : ?bw >= ?k |- _ => assert_fails (assert (k - 1 <= r) by assumption); assert (k - 1 <= r) by (unfold xt8_tag in H3; lia) end)); sbst; minfg; vc_ming; (try (match goal with HRt : xt8_tag (?r = xt_min _ _) |- _ => match goal with HBk : ?k <= r |- _ => assert (r = k) by lia; subst r end end)); sbst; vc_ulsub8; vc_ulin8; (try (repeat rewrite <- Z.add_assoc)); vc_ulin8; (try vc_ulg); first [ lia | (f_equal; lia) ])')
PU = '(first [ assumption | ' + PURET2 + ' | lia ])'
REMF = ('match reverse goal with Hg : ?w = ?W - 16 * ?G |- _ => '
        'destruct (xt_rem_facts W G rem ltac:(lia) ltac:(lia) ltac:(assumption)) as (HR0 & HR1 & HR2 & HR3) end')
BITSF = 'destruct (xt_bits16 bh ltac:(lia) ltac:(lia)) as (Hbs & Hb8 & Hb4 & Hb2 & Hb1)'
HOSF = ('assert (HOS : BW = 1 ' + OR + ' BH <= OS) by (match reverse goal with HS : xt_strideok 1 ?a ?b ?c = 1 |- _ => '
        'pose proof (proj1 (xt_strideok_iff _ _ _ _) HS) as HH; lia end)')
MINF = ('match reverse goal with Hg : ?w = ?W - 16 * ?G |- _ => '
        'pose proof (Z.mul_nonneg_nonneg rem OS HR0 ltac:(lia)); pose proof (Z.mul_nonneg_nonneg (W - 1 - 16 * G - rem) OS ltac:(lia) ltac:(lia)) end')
CLRREM = 'match goal with HRm : ?r = xt_min (_ - 16 * _ - 1) 15 |- _ => let T := type of HRm in change (xt8_tag T) in HRm end'
# the disjunctions (bits of bh, rem = 15 or last column, BW = 1 or BH <= OS) are hidden from lia (a tag), only plain bounds and the sum stay visible:
# every lia call in the VC would otherwise split on all of them (this made the Qed of the merges after blocks 2 and 1 run out of memory)
BITPLAIN = ('assert (Hbd : 0 <= Z.land bh 8 ' + AND + ' 0 <= Z.land bh 4 ' + AND + ' 0 <= Z.land bh 2 ' + AND + ' 0 <= Z.land bh 1) by lia; destruct Hbd as (Hl8 & Hl4 & Hl2 & Hl1); '
            + '; '.join('try (assert (Hn%d : Z.land bh %d = %d) by lia)' % (k, k, k) for k in (8, 4, 2, 1)))
TAGD = '; '.join('let T := type of %s in change (xt8_tag T) in %s' % (h, h) for h in ('Hb8', 'Hb4', 'Hb2', 'Hb1', 'HR3', 'HOS'))
TAILH = '; '.join([TAILPRE, REMF, MINF, CLRREM, BITSF, HOSF, BITPLAIN, TAGD])
PRE = 'left; intros; vc_sz; ' + TAILH + '; ' + EXR8 + '; ' + WITG
# blocks 4 and 2: the cuts with k <= 14 mention J4_15 in the facts about the hoisted cvtsi128 values, so QCP lists that binder last in its group
EXR8Q = '; '.join('exw "v%d_%d"' % (g, r) for g in (1, 2, 3) for r in range(15, -1, -1)) + '; ' + '; '.join('exw "v4_%d"' % r for r in list(range(14, -1, -1)) + [15])
PREQ = 'left; intros; vc_sz; ' + TAILH + '; ' + EXR8Q + '; ' + WITG
ZVS = '(first [ ' + 'rewrite Zlength_x86_store_bytes_u by lia; reflexivity' + ' | ' + 'rewrite Zlength_le_bytes_u by lia; reflexivity' + ' ])'
FIXPART = ('(match goal with |- UCharArray.full _ _ (xt_part _ _ _ _ _ _ _ _ _ ?X) |-- UCharArray.full _ _ (xt_part _ _ _ _ _ _ _ _ _ ?Y) => '
           'assert (EQ : X = Y) by lia; rewrite EQ; apply derivable1_refl end)')
SUFF = {8: 'rg1', 4: 'rg2', 2: 'rg3'}
BIT = {8: 8, 4: 4, 2: 2, 1: 1}


def pcS(s):
    return '(first [ ' + ' | '.join('apply xt_pcT%d_S%d' % (s, k) for k in range(16)) + ' ])'


def zlen(s):
    return '(rewrite Zlength_xt_pcT%d; first [ assumption | lia ])' % s


def ab(x):
    # every side proof is a separate lemma (abstract): the kernel check of one huge proof term with the instantiated evars of eapply runs out of memory
    return '(abstract (' + x + '))'


def step_cls(s):
    if s == 1:
        st = '(sbst; eapply xt1_stepS; [ ' + ' | '.join([pcS(1), PU, PU, PU, PU, PU, zlen(1), PU]) + ' ])'
    else:
        st = '(sbst; eapply xt8_stepSL; [ ' + ' | '.join([pcS(s), PU, PU, PU, PU, PU, PU, zlen(s), ZVS, PU]) + ' ])'
    return 'first [ ' + st + ' | ' + PU + ' ]'


def entry_carve(s):
    if s == 1:
        c = '(rewrite ?xt_pcT1_0; eapply xt1_carve; [ ' + ' | '.join([PU, PU, PU, '(rewrite Zlength_xt_part; lia)']) + ' ])'
    else:
        c = '(rewrite ?xt_pcT%d_0; eapply xt8_carveL; [ ' % s + ' | '.join([PU, PU, PU, PU, '(rewrite Zlength_xt_part; lia)']) + ' ])'
    return c


def join_heap(s):
    # the last store joins the window back into the array; the result is the chain after 16 stores = xt_part
    if s == 1:
        j = '(eapply xt1_joinS; [ ' + ' | '.join(ab(x) for x in [pcS(1), PU, PU, PU, zlen(1)]) + ' ])'
    else:
        j = '(eapply xt8_joinSL; [ ' + ' | '.join(ab(x) for x in [pcS(s), PU, PU, PU, PU, zlen(s), ZVS]) + ' ])'
    return ('(sbst; eapply derivable1_trans; [ ' + j + ' | ' + ab('rewrite xt_pcT%d_16 by (first [ assumption | lia ]); ' % s + FIXPART) + ' ])')


def reg_kt(k):
    nwk = 'first [ ' + ' | '.join('rewrite xt_nw_%d' % j for j in range(16)) + ' ]'
    return ('(match goal with |- ?L |-- ?R => match R with context [xt_rg0 ?IN ?gb ?irow ?IS ?bhh ?U %d] => match L with context [UIntArray.full ?p 4 ?T] => '
            'constr_eq p (&( &( "v0_%d" ) ->' % (k, k) + '\u209b "s")); replace T with (xt_rg0 IN gb irow IS bhh U %d) by (rewrite xt_rg0_unfold, xt_nwT_unfold; ' % k + nwk +
            '; rewrite ?xt_LD_unfold; rewrite Hbw; reflexivity) end end end)')


REG16T = '; '.join(reg_kt(k) for k in range(16))
REGFIX = REG16T

for _s in (8, 4, 2, 1):
    TACS['tstep%d' % _s] = (PREQ if _s in (4, 2) else PRE) + '; entailer_with ltac:(idtac).\n  all: (' + step_cls(_s) + ')'
    TACS['tent%d' % _s] = PRE + '; entailer_with ltac:(idtac).\n  all: (first [ ' + entry_carve(_s) + ' | ' + PU + ' ])'
    # merge, bit set: registers become the shifted ones (taken), then the window is joined back
    if _s != 1:
        TACS['tmt%d' % _s] = (PRE + '; rewrite !xt_%s_nz by assumption; entailer_with ltac:(idtac).\n  all: (first [ ' % SUFF[_s] + join_heap(_s) + ' | ' + PU + ' ])')
    else:
        TACS['tmt1'] = PRE + '; entailer_with ltac:(idtac).\n  all: (first [ ' + join_heap(1) + ' | ' + PU + ' ])'
    # merge, bit clear: registers unchanged
    zr = '' if _s == 1 else '; rewrite !xt_%s_z by reflexivity' % SUFF[_s]
    TACS['tmz%d' % _s] = (PRE + '; match goal with H : Z.land ?bb %d = 0 |- _ => rewrite H in * end; rewrite ?Z.add_0_r' % BIT[_s] + zr
                          + '; entailer_with ltac:(idtac).\n  ' + (REGFIX + '.\n  entailer_with ltac:(idtac).\n  ' if _s == 8 else '') + 'all: (first [ ' + FIXPART + ' | ' + PU + ' ])')

core3 = 'intros; vc_sz; vc_doz; first [ (exfalso; lia) | (rewrite xt_part_final2 by lia; apply derivable1_refl) ]'
TACS['retk3'] = 'first [ (' + core3 + ') | (left; ' + core3 + ') | (right; ' + core3 + ') ]'

RDF = ('destruct (xt_rd_tail BH bh ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)) as (Hrd16 & Hrd2); rewrite Hrd16, Hrd2 in *')
TACS['t103a'] = ('left; intros; vc_sz; ' + BITSF + '; ' + WITG + '; entailer_with ltac:(first [ ' + FIXPART + ' | ' + PU + ' ])')
TACS['t104'] = ('left; intros; vc_sz; vc_doz; ' + RDF + '; Exists (g_2 + 1); Exists (xt_rd BH 2); Exists (xt_rd BH 16); '
                'entailer_with ltac:(first [ (rewrite xt_part_adv by lia; replace (16 * g_2 + 16) with (16 * (g_2 + 1)) by lia; apply derivable1_refl) | ' + PU + ' ])')

TACS['tent8'] = PRE + '; entailer_with ltac:(idtac).\n  ' + REG16T + '.\n  entailer_with ltac:(idtac).\n  all: (first [ ' + entry_carve(8) + ' | ' + PU + ' ])'

from x8_tacs5 import PURE
TACS['t103b'] = ('left; intros; vc_sz; (try subst bh); pose proof (xt_mono_mul (16 * g_3) (BW - 1) OS ltac:(lia) ltac:(lia)); pose proof (Z.mul_nonneg_nonneg g_3 OS ltac:(lia) ltac:(lia)); '
                  'assert (HN : xt_nout 1 BW BH OS = (BW - 1) * OS + BH) by (unfold xt_nout; lia); Exists g_3; entailer_with ltac:(first [ ' + FIXPART + ' | assumption ]).\n  '
                  'all: (sbst; rewrite ?Z.land_0_l in *; rewrite ?Z.sub_0_r in *; rewrite ?xt_ul_add1; match goal with |- unsigned_last_nbits (?a - 16 + 16) 64 = _ => replace (a - 16 + 16) with a by lia end; apply xt_ul_small; lia)')

_prev = x8_tacs.key_of


def key_of3(short):
    if short == 'entail_wit_103_2':
        return 't103b'
    if short == 'entail_wit_35':
        return 'tent8'
    if short == 'entail_wit_104':
        return 't104'
    if short == 'entail_wit_103_1':
        return 't103a'
    if short == 'return_wit_1':
        return 'retk3'
    m = re.fullmatch(r'entail_wit_(\d+)(?:_([12]))?', short)
    if m:
        n = int(m.group(1))
        k = m.group(2)
        for s, base in ((8, 36), (4, 53), (2, 70), (1, 87)):
            if base <= n <= base + 14 and k:
                return 'tstep%d' % s
        for s, e in ((8, 35), (4, 52), (2, 69), (1, 86)):
            if n == e and not k and s != 8:
                return 'tent%d' % s
        for s, e in ((8, 51), (4, 68), (2, 85), (1, 102)):
            if n == e and k:
                return ('tmt%d' if k == '1' else 'tmz%d') % s
    return _prev(short)


x8_tacs.key_of = key_of3

# the stage-1 VCs (entry, store-cut steps, first and last store) were proved with explicit keys; the table freezes them for master.py and gen_proofs_x8.py
import x8_keytab  # noqa: E402

_prev4 = x8_tacs.key_of


def key_of4(short):
    return x8_keytab.KEYTAB.get(short) or _prev4(short)


x8_tacs.key_of = key_of4
