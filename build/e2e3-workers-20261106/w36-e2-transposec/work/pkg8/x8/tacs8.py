"""Tactic scripts (strings) for the verification conditions of the x8 RVV unit (derived from scratch/tacs.py by x8/mk_x8.py); the variable names are those of the generated VCs."""

import os
XT_N = int(os.environ.get('XT_N', '8'))
PF = ("unfold xt_nout, xt_nin_rows in *; "
      "try (pose proof (Z.mul_nonneg_nonneg (BH - 1) IS ltac:(lia) ltac:(lia))); "
      "try (pose proof (Z.mul_nonneg_nonneg (BW - 1) OS ltac:(lia) ltac:(lia))); "
      "try (pose proof (Z.mul_nonneg_nonneg (BH - bh) IS ltac:(lia) ltac:(lia))); "
      "try (pose proof (xt_mono_mul (BH - bh) (BH - 1) IS ltac:(lia) ltac:(lia))); "
      "try (pose proof (Z.mul_nonneg_nonneg (4 * g) OS ltac:(lia) ltac:(lia))); "
      "try (pose proof (xt_mono_mul (4 * g) (BW - 1) OS ltac:(lia) ltac:(lia))); "
      "try (pose proof (xt_mono_mul vl bh IS ltac:(lia) ltac:(lia))); "
      "try (pose proof (Z.mul_nonneg_nonneg (vl - 1) IS ltac:(lia) ltac:(lia)))")

ULRW = ("try (rewrite (xt_ul_small (PI + 4 * g) ltac:(split; lia)) in *); "
        "try (rewrite (xt_ul_small (PO + 4 * g * OS) ltac:(split; lia)) in *); "
        "try (rewrite (xt_ul_small (PI + 4 * g + (BH - bh) * IS) ltac:(split; lia)) in *)")

LD = ("try (rewrite xt_rv_stride_last in * by lia); try (rewrite xt_rv_widthE in * by lia); "
      "try (rewrite (xt_dec_stride IS BH vl) in * by lia)")
PRE = "intros; vc_so; vc_sz; vc_min; vc_doz; " + PF + "; " + ULRW + "; " + LD

COMBO = 'first [ timeout 60 vc_false | timeout 300 (' + PRE + '; entailer_with ltac:(lia); fail) | timeout 400 (intros; entailer_with ltac:(lia); fail) | timeout 300 (' + PRE + '; entailer_with ltac:(nia); fail) ]'
RET = ('first [ (right; intros; entailer_with ltac:(vc_doz; apply xt_part_final; lia); fail) |  (intros; vc_doz; vc_min; apply xt_part_final; lia) | (intros; vc_doz; vc_min; lia) | '
       '(left; intros; entailer_with ltac:(vc_doz; vc_min; lia); fail) | (right; intros; entailer_with ltac:(vc_doz; vc_min; lia); fail) ]')
UNF = 'unfold UndefStructPredvuint8m1_t, UndefStructPredvuint8m1x2_t, UndefStructPredvuint8m1x3_t, UndefStructPredvuint8m1x4_t in *'
AUXFIN = 'first [ (apply derivable1_refl; fail) | assumption | (apply (proj2 (xt_strideok_iff _ _ _ _)); timeout 30 lia) | (csimpl; entailer!; fail) | timeout 30 lia ]'
AUX = ('first [ timeout 600 (' + PRE + '; try (' + UNF + '); entailer_with ltac:(lia); ' + AUXFIN + ') | timeout 600 (intros; try (' + UNF + '); entailer_with ltac:(lia); ' + AUXFIN + ') ]')
ULEQ = ('try (subst i0); try (subst output); try (subst input); try (subst tile_width); try (subst tile_wbytes); vc_ulchain2; try (rewrite ?Z.sub_diag, ?Z.mul_0_r, ?Z.mul_0_l, ?Z.add_0_r, ?Z.add_0_l); '
        'first [ reflexivity | (f_equal; ring) | (match goal with |- context [unsigned_last_nbits ?e 64] => rewrite (xt_ul_small e ltac:(split; lia)) end; lia) ]')
HEAP0 = ('replace (4 * 0) with 0 by lia; replace (BH - BH) with 0 by lia; rewrite xt_part_zero by lia; entailer_with ltac:(lia)')
ENT20 = 'intros; ' + PF + '; vc_alt ltac:(Exists 0; entailer_with ltac:(lia)); first [ (' + HEAP0 + ') | (' + ULEQ + ') ]'
DIS = 'repeat match goal with H : _ \\/ _ |- _ => destruct H end'
ENT20B = 'intros; ' + PF + '; vc_so; ' + DIS + '; first [ (exfalso; lia; fail) | vc_alt ltac:(Exists 0; entailer_with ltac:(lia); first [ (' + HEAP0 + ') | (' + ULEQ + ') ]) ]'
MG = 'match goal with H : ?i0 = unsigned_last_nbits (?pi0 + 4 * ?g) 64 |- _ => '
MG2 = 'match goal with H : ?i0 = ?pi0 + 4 * ?g |- _ => '
EXB = 'first [ (match goal with |- context [rv_ustrided_tupleG _ _ _ _ _ _ _ _ ?T] => Exists T g end) | Exists g ] end'
EX_ROW = 'first [ (' + MG + EXB + ') | (' + MG2 + EXB + ') ]'
PRE3 = ('intros; vc_so; vc_min; vc_sz; ' + MG + 'vc_pf3H BH BW OS IS g bh vl; vc_ulrw3H PI PO OS IS BH g bh end')
LEN = 'repeat (rewrite Zlength_xt_put || rewrite Zlength_xt_part); lia'
CARVE = ('match goal with |- UCharArray.full ?p ?n ?S |-- UCharArray.full _ ?a _ ** (UCharArray.undef_full ?o ?m ** _) => '
         'let Ho := fresh "Ho" in assert (Ho : o = p + a) by lia; rewrite Ho; '
         'apply (xt_split3r p n S a m ltac:(lia) ltac:(lia) ltac:(lia) ltac:(' + LEN + ')) end')
ENT_CARVE = ('left; intros; vc_so; vc_min; ' + EX_ROW + '; ' + PRE3 + '; entailer_with ltac:(lia); first [ (' + CARVE + ') | (apply (proj2 (xt_strideok_iff _ _ _ _)); lia) | (vc_ulall; lia) | lia ]')
ENT_CARVE_T = ENT_CARVE.replace('entailer_with ltac:(lia); first [ (', 'entailer_with ltac:(lia); try first [ (')
NIN_ = 'xt_nin_rows BH IS BW'
NOUT_ = 'xt_nout 1 BW BH OS'
ENT1 = ('left; intros; prop_apply (xt_full_length PI (' + NIN_ + ') IN); Intros; prop_apply (xt_full_bytes PI (' + NIN_ + ') IN); Intros; '
        'prop_apply (xt_full_length PO (' + NOUT_ + ') OLD); Intros; '
        'prop_apply (valid_store_uint64 (&("input_stride")) input_stride_pre); Intros; prop_apply (valid_store_uint64 (&("output_stride")) output_stride_pre); Intros; '
        'subst; unfold Int64.max_unsigned, Int64.modulus, Int64.wordsize, Wordsize_64.wordsize in *; cbn in *; entailer_with ltac:(lia)')
ENT2 = ('left; intros; ' + PF + '; vc_sz; Exists 0; entailer_with ltac:(lia); first [ assumption | (' + HEAP0 + ') | (' + ULEQ + ') | lia ]')
JOIN = ('match goal with |- UCharArray.full ?o _ ?V ** _ |-- UCharArray.full ?p ?n (xt_put ?S ?a ?V) => '
        'apply (xt_join3b p n S a (vl) V o ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(' + LEN + ') ltac:(unfold rv_vse_u8_list; rewrite Zlength_vgen; lia)) end')
ENT_JOIN = ('left; intros; vc_so; vc_min; ' + EX_ROW + '; ' + PRE3 + '; entailer_with ltac:(lia); first [ (' + JOIN + ') | (apply (proj2 (xt_strideok_iff _ _ _ _)); lia) | (vc_ulall; lia) | lia ]')
ENT_JOIN_T = ENT_JOIN.replace('entailer_with ltac:(lia); first [ (', 'entailer_with ltac:(lia); try first [ (')
ALLENT = 'first [ timeout 120 (' + ENT1 + ') | timeout 120 (' + ENT2 + ') | timeout 200 (' + ENT_CARVE + ') | timeout 200 (' + ENT_JOIN + ') ]'
HIS63 = ('destruct (Z.eq_dec vl 1) as [E | E]; [right; exact E | left; pose proof (xt_mono_mul 1 (BH - 1) IS ltac:(lia) ltac:(lia)); lia]')
def _strip(k, last):
    prem = ('ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold xt_nout in *; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) '
            'ltac:(assumption) ltac:(lia) ltac:(' + HIS63 + ') ltac:(lia) ltac:(lia)')
    g = '(match goal with H : ?i0 = ?pi0 + 4 * ?g |- _ => g end)'
    return ('match goal with |- context [rv_ustrided_tupleG _ _ _ _ _ _ _ _ ?T] => '
            'match goal with H : ?ii = ?pp + 4 * ?gg |- _ => '
            'rewrite (xt_strip%dU %d vl (i0 - PI) IS (4 * gg) (BH - bh) BW BH OS IN OLD T %s) end end' % (k, XT_N, prem))
PHASE = 'first [ ' + ' | '.join('(' + ('rewrite xt_vse1U by lia; ' if k == 1 else '') + _strip(k, 0) + ')' for k in (4, 3, 2, 1)) + ' ]'
ENT_PHASE = ('left; intros; vc_so; vc_min; ' + EX_ROW + '; ' + PRE3 + '; entailer_with ltac:(lia); first [ (' + PHASE + '; entailer_with ltac:(lia)) | (apply (proj2 (xt_strideok_iff _ _ _ _)); lia) | (vc_ulall; lia) | lia ]')
ENT_PHASE_T = ENT_PHASE.replace('entailer_with ltac:(lia); first [ (', 'entailer_with ltac:(lia); try first [ (', 1)
HEAPEND = 'replace (BH - (bh - vl)) with (BH - bh + vl) by lia; entailer_with ltac:(lia)'
ULEQ2 = 'subst i0; vc_ulchain2; f_equal; ring'
ENT_END = ('left; intros; vc_so; vc_min; ' + EX_ROW + '; ' + PRE3 + '; entailer_with ltac:(lia); first [ assumption | (' + HEAPEND + '; fail) | (' + ULEQ2 + '; fail) | (' + ULEQ + '; fail) | (apply (proj2 (xt_strideok_iff _ _ _ _)); lia) | (vc_ulall; lia) | lia ]')
HEAP26 = 'replace (BH - BH) with 0 by lia; entailer_with ltac:(lia)'
MG26 = 'match goal with |- context [xt_part _ _ _ _ _ _ _ _ (4 * ?G) 0] => '
ENT_26 = ('left; intros; vc_so; vc_min; vc_doz; vc_sz; ' + MG26 + 'Exists G; vc_pf3H BH BW OS IS G bh vl; vc_ulrw3H PI PO OS IS BH G bh; entailer_with ltac:(lia); first [ assumption | (' + HEAP26 + '; fail) | (' + ULEQ + '; fail) | (apply (proj2 (xt_strideok_iff _ _ _ _)); lia) | (vc_ulall; lia) | lia ] end')
HEAP27 = ('replace (BH - bh) with BH by lia; rewrite (xt_part_adv 1 4 IN OLD BW BH IS OS (4 * g)) by lia; '
          'replace (4 * (g + 1)) with (4 * g + 4) by lia; entailer_with ltac:(lia)')
ENT_27 = ('left; intros; vc_so; vc_min; vc_doz; ' + MG + 'Exists (g + 1); vc_pf3H BH BW OS IS g bh vl; vc_ulrw3H PI PO OS IS BH g bh; '
          'entailer_with ltac:(lia); first [ assumption | (' + HEAP27 + '; fail) | (' + ULEQ + '; fail) | (apply (proj2 (xt_strideok_iff _ _ _ _)); lia) | (vc_doz; lia) | lia ] end')
TACS = {
    'e26': ENT_26,
    'e27': ENT_27,
    'end': ENT_END,
    'phase': ENT_PHASE,
    'allent': ALLENT,
    'join': ENT_JOIN,
    'ent2': ENT2,
    'ent1': ENT1,
    'carve': ENT_CARVE,
    'ent20b': ENT20B,
    'ent20': ENT20,
    'aux': AUX,
    'ret': RET,
    'combo': COMBO,
    'pre_ent': PRE + "; entailer_with ltac:(lia)",
    'pre_ent_nia': PRE + "; entailer!; try nia",
    'false': 'vc_false',
    'pre': PRE,
    'pre_lia': PRE + "; lia",
    'ent': 'intros; entailer!',
    'pre_nia': PRE + "; nia",
}


def resolve(t):
    return TACS[t[1:]] if t.startswith('@') else t
