import xcA_mk
from xcA_proofs import reg, std, BASE
from xcA_proofs2 import EXTRA, SUBS, SHUF
from xcA_proofs3 import SHUF2, SHUF3

def shuf_lemma(name, lst, idx):
    return r'''
Lemma %s : forall p q lo hi c, 0 <= lo < 18446744073709551616 -> 0 <= hi < 18446744073709551616 -> 0 <= c < 256 ->
  (if c >=? 128 then 0 else AvxL.AvxModel.pshufb_tbl lo hi (c mod 16)) =
  (if 128 <=? c then 0 else X86Lib.X86Base.byte (Znth (%s) %s 0) ((c mod 16) mod 4)) mod 256.
Proof.
  intros p q lo hi c Hlo Hhi Hc.
  destruct (c >=? 128) eqn:E1; destruct (128 <=? c) eqn:E2; xbool; try lia; [reflexivity|].
  remember (c mod 16) as r0 eqn:Er. assert (Hr : 0 <= r0 < 16) by (rewrite Er; zlia). clear Er.
  unfold AvxL.AvxModel.pshufb_tbl, AvxL.AvxModel.wb, X86Lib.X86Base.byte, Znth.
  assert (r0 = 0 \/ r0 = 1 \/ r0 = 2 \/ r0 = 3 \/ r0 = 4 \/ r0 = 5 \/ r0 = 6 \/ r0 = 7 \/ r0 = 8 \/ r0 = 9 \/ r0 = 10 \/ r0 = 11 \/ r0 = 12 \/ r0 = 13 \/ r0 = 14 \/ r0 = 15) as HH by lia.
  destruct HH as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]; subst r0; simpl; xpow; zlia.
Qed.
''' % (name, idx, lst)

L8 = '[p mod 4294967296; (p / 4294967296) mod 4294967296; q mod 4294967296; (q / 4294967296) mod 4294967296; lo mod 4294967296; (lo / 4294967296) mod 4294967296; hi mod 4294967296; (hi / 4294967296) mod 4294967296]'
L8lo = '[lo mod 4294967296; (lo / 4294967296) mod 4294967296; hi mod 4294967296; (hi / 4294967296) mod 4294967296; p mod 4294967296; (p / 4294967296) mod 4294967296; q mod 4294967296; (q / 4294967296) mod 4294967296]'
SHUF4 = SHUF + shuf_lemma('shuf_g1', L8, '4 + c mod 16 / 4') + shuf_lemma('shuf_g0', L8lo, 'c mod 16 / 4')
T256 = ('repeat (rewrite byte_hi by lia); repeat (rewrite byte_lo by lia); simpl Z.add.\n'
 'repeat rewrite (shuf_g1 a3 a4 a5 a6) by first [exact (wb_range _ _) | lia].\n'
 'repeat rewrite (shuf_g0 a5 a6 a3 a4) by first [exact (wb_range _ _) | lia].\n'
 'cbv [Znth]; simpl.\n'
 'unfold X86Lib.X86Base.pk4.\nrepeat (rewrite pack_hi by zlia); repeat (rewrite pack_lo by zlia).\nreflexivity.')
reg('xc_W06_mm256_shuffle_epi8')(lambda: std('xc_W06_mm256_shuffle_epi8', ('wb', 'pk4', 'byte', 'pshufb_tbl'), T256, BASE + EXTRA + SHUF4))

STORE_TAC = 'unfold sublist; simpl.\nrepeat (rewrite byte_hi by zlia); repeat (rewrite byte_lo by zlia); simpl Z.add.\nreflexivity.'
def stores(n, extra, tac):
    f, hdr, stmt, proof = xcA_mk.gen(n)
    d = xcA_mk.delta(proof, drop=('wb', 'byte', 'pk4')) + ' ' + extra
    return BASE + EXTRA, ('intros; xdestr; cbv beta delta [%s]; xcomp.\n' % d) + tac
reg('xc_W06_mm_storeu_si16')(lambda: stores('xc_W06_mm_storeu_si16', 'AvxL.AvxLists.av_storel_l AvxL.AvxModel.av_bytes', STORE_TAC))

W12X = r'''
Lemma shr32 : forall a s, 0 <= s -> 0 <= a < 4294967296 -> Z.shiftr a s = if s <? 32 then a / 2 ^ s else 0.
Proof.
  intros a s Hs Ha. rewrite Z.shiftr_div_pow2 by lia. destruct (s <? 32) eqn:E; [reflexivity|].
  apply Z.ltb_ge in E. apply Z.div_small. split; [lia|].
  assert (2 ^ 32 <= 2 ^ s) by (apply Z.pow_le_mono_r; lia). change (2 ^ 32) with 4294967296 in H. lia.
Qed.
Lemma shr64 : forall a b s, 0 <= s -> 0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
  Z.shiftr (a + 4294967296 * b) s = if s <? 64 then (a + 4294967296 * b) / 2 ^ s else 0.
Proof.
  intros a b s Hs Ha Hb. rewrite Z.shiftr_div_pow2 by lia. destruct (s <? 64) eqn:E; [reflexivity|].
  apply Z.ltb_ge in E. apply Z.div_small. split; [lia|].
  assert (2 ^ 64 <= 2 ^ s) by (apply Z.pow_le_mono_r; lia). change (2 ^ 64) with 18446744073709551616 in H. lia.
Qed.
Lemma T_bound : forall a b s, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> 0 <= s ->
  0 <= (if s <? 64 then (a + 4294967296 * b) / 2 ^ s else 0) / 4294967296 < 4294967296.
Proof.
  intros a b s Ha Hb Hs. destruct (s <? 64) eqn:E.
  - assert (H1 : (a + 4294967296 * b) / 2 ^ s <= a + 4294967296 * b) by (apply div_le_self; lia).
    assert (H2 : 0 <= (a + 4294967296 * b) / 2 ^ s) by (apply div_nonneg_pow; lia).
    split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia.
  - rewrite Zdiv_0_l. lia.
Qed.
'''
for sfx in ('s8_h', 'u8_h'):
    reg('xc_W12_mm_cvtsi128_si32_avx_' + sfx)(lambda sfx=sfx: std('xc_W12_mm_cvtsi128_si32_avx_' + sfx, (), 'xnorm. reflexivity.', BASE + EXTRA))
    reg('xc_W12_mm_srli_epi32_avx_' + sfx)(lambda sfx=sfx: std('xc_W12_mm_srli_epi32_avx_' + sfx, (), 'repeat rewrite shr32 by lia. reflexivity.', BASE + EXTRA + W12X))
    reg('xc_W12_mm_srli_epi64_avx_' + sfx)(lambda sfx=sfx: std('xc_W12_mm_srli_epi64_avx_' + sfx, (), 'repeat rewrite shr64 by lia.\nrepeat (rewrite (Z.mod_small ((if _ <? 64 then _ else _) / 4294967296) 4294967296) by (apply T_bound; lia)).\nreflexivity.', BASE + EXTRA + W12X))

GEN = r'''
Lemma div_le_self : forall x s, 0 <= x -> 0 <= s -> x / 2 ^ s <= x.
Proof.
  intros x s Hx Hs. assert (H1 : 1 <= 2 ^ s) by (rewrite <- (Z.pow_0_r 2); apply Z.pow_le_mono_r; lia).
  apply Z.div_le_upper_bound; [lia|]. nia.
Qed.
Lemma div_nonneg_pow : forall x s, 0 <= x -> 0 <= x / 2 ^ s.
Proof. intros x s Hx. destruct (Z.le_gt_cases 0 s) as [Hs|Hs]; [apply Z.div_pos; [assumption|apply Z.pow_pos_nonneg; lia]|rewrite Z.pow_neg_r by lia; rewrite Zdiv_0_r; lia]. Qed.
'''
for sfx in ('s8_h', 'u8_h'):
    reg('xc_W12_mm_cvtsi128_si32_avx_' + sfx)(lambda sfx=sfx: std('xc_W12_mm_cvtsi128_si32_avx_' + sfx, (), 'xnorm. reflexivity.', ''))
    reg('xc_W12_mm_srli_epi32_avx_' + sfx)(lambda sfx=sfx: std('xc_W12_mm_srli_epi32_avx_' + sfx, (), 'repeat rewrite shr32 by lia. reflexivity.', GEN + W12X))
    reg('xc_W12_mm_srli_epi64_avx_' + sfx)(lambda sfx=sfx: std('xc_W12_mm_srli_epi64_avx_' + sfx, (), 'repeat rewrite shr64 by lia.\nrepeat (rewrite (Z.mod_small ((if _ <? 64 then _ else _) / 4294967296) 4294967296) by (apply T_bound; lia)).\nreflexivity.', GEN + W12X))

def cases2(var, n, post):
    disj = ' \\/ '.join('%s = %d' % (var, i) for i in range(n))
    p = 'E'
    for i in range(n - 1):
        p = '[E|' + p + ']'
    return 'assert (%s) as HH by lia.\ndestruct HH as %s; subst %s; %s' % (disj, p, var, post)
reg('xc_W07_mm_extract_epi8')(lambda: std('xc_W07_mm_extract_epi8', (), cases2('a1', 16, 'simpl; repeat rewrite Z.shiftr_div_pow2 by lia; xpow; zlia.'), ''))
for n in ('xc_W07_mm_storeu_si16', 'xc_W07_mm_storeu_si32', 'xc_W07_mm_storeu_si64'):
    reg(n)(lambda n=n: std(n, (), 'repeat rewrite Z.shiftr_div_pow2 by zlia; xpow; xclose.', ''))
for n in ('xc_W07_mm_storeu_si16', 'xc_W07_mm_storeu_si32', 'xc_W07_mm_storeu_si64'):
    reg(n)(lambda n=n: std(n, (), 'repeat rewrite Z.shiftr_div_pow2 by zlia; xpow.\nrepeat (apply cons_eq_intro; [ xnorm; zlia | ]).\nreflexivity.', ''))
def dbg(n, tac):
    f, hdr, stmt, proof = xcA_mk.gen(n)
    return '', ('intros; xdestr; cbv beta delta [%s].\n' % xcA_mk.delta(proof)) + tac
reg('xc_W07_mm_storeu_si32@d1')(lambda: dbg('xc_W07_mm_storeu_si32', 'Show.'))
reg('xc_W07_mm_storeu_si32@d2')(lambda: dbg('xc_W07_mm_storeu_si32', 'simpl. Show.'))
def std2(name, tac, helpers=''):
    f, hdr, stmt, proof = xcA_mk.gen(name)
    d = xcA_mk.delta(proof)
    return helpers, ('intros; xdestr; cbv beta delta [%s].\nrepeat rewrite Z.shiftr_div_pow2 by lia.\nxcomp.\n' % d) + tac
for n in ('xc_W07_mm_storeu_si16', 'xc_W07_mm_storeu_si32', 'xc_W07_mm_storeu_si64'):
    reg(n)(lambda n=n: std2(n, 'repeat (apply cons_eq_intro; [ xnorm; zlia | ]).\nreflexivity.'))
for n in ('xc_W07_mm_packs_epi16', 'xc_W07_mm256_cvtepi8_epi32'):
    reg(n)(lambda n=n: std2(n, 'Show.'))
reg('xc_W07_mm256_cvtepi8_epi32@d1')(lambda: dbg('xc_W07_mm256_cvtepi8_epi32', 'Show.'))
reg('xc_W07_mm_packs_epi16@d1')(lambda: dbg('xc_W07_mm_packs_epi16', 'Show.'))

ALLC = 'all: first [ contradiction | (subst; %s) ].'
def std3(name, post, helpers=''):
    f, hdr, stmt, proof = xcA_mk.gen(name)
    d = xcA_mk.delta(proof)
    return helpers, ('intros; xdestr; cbv beta delta [%s].\napply map_ext_in; intros j Hj.\nsimpl in Hj.\nrepeat match goal with H : _ \\/ _ |- _ => destruct H end.\n' % d) + ALLC % post
reg('xc_W07_mm256_cvtepi8_epi32')(lambda: std3('xc_W07_mm256_cvtepi8_epi32', 'repeat rewrite Z.shiftr_div_pow2 by zlia; xcomp; xnorm; zlia'))
reg('xc_W07_mm_packs_epi16')(lambda: std3('xc_W07_mm_packs_epi16', 'repeat rewrite Z.shiftr_div_pow2 by zlia; xcomp; xnorm; Show'))
reg('xc_W07_mm256_cvtepi8_epi32@d3')(lambda: std3('xc_W07_mm256_cvtepi8_epi32', 'repeat rewrite Z.shiftr_div_pow2 by zlia; xcomp'))
reg('xc_W07_mm_packs_epi16')(lambda: std3('xc_W07_mm_packs_epi16', 'repeat rewrite Z.shiftr_div_pow2 by zlia; xcomp; xnorm; idtac'))

PK16 = r'''
Lemma wrap_sum : forall b0 b1 b2 b3, 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  ((b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 + 2147483648) mod 4294967296 - 2147483648) mod 4294967296 = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3.
Proof. intros. zlia. Qed.
Lemma half_lo : forall a, ((a + 2147483648) mod 4294967296 - 2147483648 + 32768) mod 65536 - 32768 = (a mod 65536 + 32768) mod 65536 - 32768.
Proof. intros. zlia. Qed.
Lemma half_hi : forall a, 0 <= a < 4294967296 ->
  ((((a + 2147483648) mod 4294967296 - 2147483648) / 65536 + 32768) mod 65536 - 32768) = (((a / 65536) mod 65536 + 32768) mod 65536 - 32768).
Proof. intros. zlia. Qed.
'''
reg('xc_W07_mm_packs_epi16')(lambda: (lambda r: (r[0], r[1].replace('Z.shiftr_div_pow2 by zlia; xcomp; xnorm; idtac', 'Z.shiftr_div_pow2 by zlia; xcomp; xnorm; idtac')))(std3('xc_W07_mm_packs_epi16', 'repeat rewrite Z.shiftr_div_pow2 by zlia; xcomp; xnorm; repeat rewrite half_lo; repeat (rewrite half_hi by lia); rewrite wrap_sum by (repeat split; apply Z.mod_pos_bound; lia); reflexivity', PK16)))

L4 = '[lo mod 4294967296; (lo / 4294967296) mod 4294967296; hi mod 4294967296; (hi / 4294967296) mod 4294967296]'
SHUF5 = SHUF4 + shuf_lemma('shuf_g0_4', L4, 'c mod 16 / 4')
T128 = ('repeat (rewrite byte_hi by lia); repeat (rewrite byte_lo by lia); simpl Z.add.\n'
 'repeat rewrite (shuf_g0_4 0 0) by first [exact (wb_range _ _) | lia].\n'
 'cbv [Znth]; simpl.\n'
 'unfold X86Lib.X86Base.pk4.\nrepeat (rewrite pack_hi by zlia); repeat (rewrite pack_lo by zlia).\nreflexivity.')
reg('xc_W06_mm_shuffle_epi8')(lambda: std('xc_W06_mm_shuffle_epi8', ('wb', 'pk4', 'byte', 'pshufb_tbl'), T128, BASE + EXTRA + SHUF5))
SHUF5 = SHUF4 + shuf_lemma('shuf_g0_4', L4, 'c mod 16 / 4').replace('forall p q lo hi c', 'forall lo hi c').replace('intros p q lo hi c', 'intros lo hi c')
T128 = T128.replace('(shuf_g0_4 0 0)', 'shuf_g0_4')
reg('xc_W06_mm_shuffle_epi8')(lambda: std('xc_W06_mm_shuffle_epi8', ('wb', 'pk4', 'byte', 'pshufb_tbl'), T128, BASE + EXTRA + SHUF5))
