"""Tactic scripts (strings) for the verification conditions of the x24 RVV unit (E = 3, one column per outer pass); written after the x16 scripts
of scratch/tacs.py (same variable naming conventions: the ghost variables g, g_2, G, T, T_2 differ between VCs and are bound by matching)."""
import os
XT_N = int(os.environ.get('XT_N', '32'))
NIN_ = 'xt_nin_rows BH IS (3 * BW)'
NOUT_ = 'xt_nout 3 BW BH OS'

MG = 'match goal with H : ?i0 = unsigned_last_nbits (?pi0 + 3 * ?g) 64 |- _ => '
MG2 = 'match goal with H : ?i0 = ?pi0 + 3 * ?g |- _ => '
BINDG = 'first [ (' + MG + 'idtac end) | (' + MG2 + 'idtac end) ]'

# prefix for the loop-body entailments: bind g from the pointer equation, geometry facts, pointer collapse
PRE3 = ('intros; try (rename retval into vl); vc_soa; vc_sz; ' + MG + 'vc_pf24 BH BW OS IS g bh vl; vc_ulrw24 PI PO OS IS BH g bh end; try vc_ulall')
EXB = 'first [ (match goal with |- context [rv_ustrided_tupleG _ _ _ _ _ _ _ _ ?T] => Exists T g end) | Exists g ] end'
EX_ROW = 'first [ (' + MG + EXB + ') | (' + MG2 + EXB + ') ]'

ULEQ = ('try (subst i0); try (subst output); try (subst input); vc_ulchain2; try (rewrite ?Z.sub_diag, ?Z.mul_0_r, ?Z.mul_0_l, ?Z.add_0_r, ?Z.add_0_l); '
        'first [ reflexivity | (f_equal; ring) | (match goal with |- context [unsigned_last_nbits ?e 64] => rewrite (xt_ul_small e ltac:(split; lia)) end; lia) ]')
SO = '(apply (proj2 (xt_strideok_all_iff _ _ _ _)); lia)'
TAIL = 'first [ assumption | (vc_ulall; lia) | (' + ULEQ + '; fail) | ' + SO + ' | lia ]'

LEN = 'repeat (rewrite Zlength_xt_put || rewrite Zlength_xt_part); lia'
CARVE = ('match goal with |- UCharArray.full ?p ?n ?S |-- UCharArray.full _ ?a _ ** (UCharArray.undef_full ?o ?m ** _) => '
         'let Ho := fresh "Ho" in assert (Ho : o = p + a) by lia; rewrite Ho; '
         'apply (xt_split3r p n S a m ltac:(lia) ltac:(lia) ltac:(lia) ltac:(' + LEN + ')) end')
JOIN = ('match goal with |- UCharArray.full ?o _ ?V ** _ |-- UCharArray.full ?p ?n (xt_put ?S ?a ?V) => '
        'apply (xt_join3b p n S a (3 * vl) V o ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(' + LEN + ') ltac:(unfold rv_vsseg_list; rewrite Zlength_vgen; lia)) end')

ENT1 = ('try left; intros; prop_apply (xt_full_length PI (' + NIN_ + ') IN); Intros; prop_apply (xt_full_bytes PI (' + NIN_ + ') IN); Intros; '
        'prop_apply (xt_full_length PO (' + NOUT_ + ') OLD); Intros; '
        'prop_apply (valid_store_uint64 (&("input_stride")) input_stride_pre); Intros; prop_apply (valid_store_uint64 (&("output_stride")) output_stride_pre); Intros; '
        'subst; unfold Int64.max_unsigned, Int64.modulus, Int64.wordsize, Wordsize_64.wordsize in *; cbn in *; entailer_with ltac:(lia)')
HEAP0 = 'replace (BH - BH) with 0 by lia; rewrite xt_part_zero by lia; entailer_with ltac:(lia)'
ENT2 = ('try left; intros; vc_soa; vc_pf24e BH BW OS IS; Exists 0; entailer_with ltac:(lia); first [ assumption | (' + HEAP0 + '; fail) | (' + ULEQ + '; fail) | ' + SO + ' | lia ]')
ENT_CARVE = ('try left; intros; ' + 'vc_soa; ' + MG + 'idtac end; ' + EX_ROW + '; ' + PRE3 + '; entailer_with ltac:(lia); first [ (' + CARVE + ') | ' + SO + ' | lia ]')
ENT_JOIN = ('try left; intros; ' + EX_ROW + '; ' + PRE3 + '; entailer_with ltac:(lia); first [ (' + JOIN + ') | ' + SO + ' | (vc_ulall; lia) | lia ]')

HIS63 = ('destruct (Z.eq_dec vl 1) as [E | E]; [right; exact E | left; pose proof (xt_mono_mul 1 (BH - 1) IS ltac:(lia) ltac:(lia)); lia]')
PREM = ('ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold xt_nout in *; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) '
        'ltac:(assumption) ltac:(lia) ltac:(' + HIS63 + ') ltac:(lia)')
STRIP = ('match goal with |- context [rv_ustrided_tupleG _ _ _ _ _ _ _ _ ?T] => '
         'match goal with H : ?ii = ?pp + 3 * ?gg |- _ => '
         'rewrite (xt_strip24 %d vl (i0 - PI) IS gg (BH - bh) BW BH OS IN OLD T %s) end end' % (XT_N, PREM))
ENT_PHASE = ('try left; intros; ' + EX_ROW + '; ' + PRE3 + '; entailer_with ltac:(lia); first [ (' + STRIP + '; entailer_with ltac:(lia)) | ' + SO + ' | lia ]')
HEAPEND = 'replace (BH - (bh - vl)) with (BH - bh + vl) by lia; entailer_with ltac:(lia)'
ENT_END = ('try left; intros; ' + EX_ROW + '; ' + PRE3 + '; entailer_with ltac:(lia); first [ assumption | (' + HEAPEND + '; fail) | (' + ULEQ + '; fail) | ' + SO + ' | (vc_ulall; lia) | lia ]')
# outer iteration -> row loop entry: ghost g := G
MGG = 'match goal with H : ?i0 = unsigned_last_nbits (?pi0 + 3 * ?G) 64 |- _ => '
ENT_OUT = ('try left; intros; vc_soa; ' + MGG + 'Exists G; vc_pf24e BH BW OS IS; try (rewrite (xt_ul_small (PI + 3 * G) ltac:(split; lia)) in *); '
           'try (rewrite (xt_ul_small (PO + G * OS) ltac:(split; lia)) in *); entailer_with ltac:(lia); '
           'first [ assumption | (replace (BH - BH) with 0 by lia; entailer_with ltac:(lia); fail) | (' + ULEQ + '; fail) | ' + SO + ' | (vc_ulall; lia) | lia ] end')
# row loop exit -> next outer iteration: G := g + 1
ENT_NEXT = ('try left; intros; vc_soa; ' + MG + 'Exists (g + 1); vc_pf24e BH BW OS IS; subst bh; rewrite ?Z.sub_0_r in *; '
            'rewrite (xt_part_adv 3 1 IN OLD BW BH IS OS g) by lia; entailer_with ltac:(lia); '
            'first [ assumption | (' + ULEQ + '; fail) | ' + SO + ' | (vc_ulall; lia) | lia ] end')
RET = ('first [ (intros; entailer_with ltac:(apply xt_part_final; lia); fail) | (intros; apply xt_part_final; lia) | (right; intros; entailer_with ltac:(apply xt_part_final; lia); fail) | '
       '(left; intros; entailer_with ltac:(apply xt_part_final; lia); fail) ]')
LD = 'try (rewrite xt_rv_stride_last in * by lia); try (rewrite xt_rv_widthE in * by lia); try (rewrite (xt_dec_stride IS BH vl) in * by lia)'
COMBO = ('first [ timeout 60 vc_false24 | timeout 300 (' + PRE3 + '; ' + LD + '; entailer_with ltac:(lia); fail) | '
         'timeout 400 (intros; try (rename retval into vl); vc_soa; ' + LD + '; entailer_with ltac:(lia); fail) ]')
AUXFIN = 'first [ (apply derivable1_refl; fail) | assumption | ' + SO + ' | (csimpl; entailer!; fail) | timeout 30 lia ]'
UNF = 'unfold UndefStructPredvuint8m1_t, UndefStructPredvuint8m1x2_t, UndefStructPredvuint8m1x3_t, UndefStructPredvuint8m1x4_t in *'
AUX = ('first [ timeout 600 (' + PRE3 + '; ' + LD + '; try (' + UNF + '); entailer_with ltac:(lia); ' + AUXFIN + ') | '
       'timeout 600 (intros; try (rename retval into vl); vc_soa; ' + LD + '; try (' + UNF + '); entailer_with ltac:(lia); ' + AUXFIN + ') ]')

ALLENT = ('first [ timeout 200 (' + ENT1 + ') | timeout 200 (' + ENT2 + ') | timeout 300 (' + ENT_CARVE + ') | timeout 300 (' + ENT_JOIN + ') | timeout 300 (' + ENT_PHASE + ') | '
          'timeout 300 (' + ENT_END + ') | timeout 300 (' + ENT_OUT + ') | timeout 300 (' + ENT_NEXT + ') ]')
TACS = {'ent1': ENT1, 'ent2': ENT2, 'carve': ENT_CARVE, 'join': ENT_JOIN, 'phase': ENT_PHASE, 'end': ENT_END, 'out': ENT_OUT, 'next': ENT_NEXT, 'ret': RET,
        'combo': COMBO, 'aux': AUX, 'allent': ALLENT}
