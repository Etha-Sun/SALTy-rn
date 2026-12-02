import xcA_mk
from xcA_proofs import reg, std, BASE
from xcA_proofs2 import EXTRA, SUBS, SHUF

SHUF_TAC = 'repeat (rewrite byte_hi by lia); repeat (rewrite byte_lo by lia); simpl Z.add.\nrepeat rewrite shuf_byte by first [exact (wb_range _ _) | lia].\nunfold X86Lib.X86Base.pk4.\nrepeat (rewrite pack_hi by zlia); repeat (rewrite pack_lo by zlia).\n'
reg('xc_W06_mm256_shuffle_epi8')(lambda: std('xc_W06_mm256_shuffle_epi8', ('wb', 'pk4', 'byte', 'pshufb_tbl'), SHUF_TAC + 'reflexivity.', BASE + EXTRA + SHUF))

CASES16 = 'assert (%s) as HH by lia.\ndestruct HH as [%s]; subst a1; simpl; xpow; zlia.' % (
    ' \\/ '.join('a1 = %d' % i for i in range(16)), '|'.join(['E'] * 15 + ['E']).replace('E|', 'E|[', 0))
def cases(var, n):
    disj = ' \\/ '.join('%s = %d' % (var, i) for i in range(n))
    pat = 'E'
    for i in range(n - 1):
        pat = '[E|' + pat + ']' if False else pat
    # right-nested pattern [E|[E|[E|E]]]
    p = 'E'
    for i in range(n - 1):
        p = '[E|' + p + ']'
    return 'assert (%s) as HH by lia.\ndestruct HH as %s; subst %s; simpl; xpow; zlia.' % (disj, p, var)

reg('xc_W06_mm_extract_epi8')(lambda: std('xc_W06_mm_extract_epi8', (), cases('a1', 16), BASE + EXTRA))

def stores(n, extra, tac):
    f, hdr, stmt, proof = xcA_mk.gen(n)
    d = xcA_mk.delta(proof, drop=('wb', 'byte', 'pk4')) + ' ' + extra
    return BASE + EXTRA, ('intros; xdestr; cbv beta delta [%s]; xcomp.\n' % d) + tac
for n in ('xc_W06_mm_storel_epi64', 'xc_W06_mm_storeu_si32'):
    reg(n)(lambda n=n: stores(n, 'AvxL.AvxLists.av_storel_l AvxL.AvxModel.av_bytes', 'Show.'))
STORE_TAC = 'unfold sublist; simpl.\nrepeat (rewrite byte_hi by zlia); repeat (rewrite byte_lo by zlia); simpl Z.add.\nreflexivity.'
for n in ('xc_W06_mm_storel_epi64', 'xc_W06_mm_storeu_si32'):
    reg(n)(lambda n=n: stores(n, 'AvxL.AvxLists.av_storel_l AvxL.AvxModel.av_bytes', STORE_TAC))

SHUF2 = SHUF + r'''
Lemma shuf_byte_hi : forall p q lo hi c, 0 <= lo < 18446744073709551616 -> 0 <= hi < 18446744073709551616 -> 0 <= c < 256 ->
  (if c >=? 128 then 0 else AvxL.AvxModel.pshufb_tbl lo hi (c mod 16)) =
  (if 128 <=? c then 0 else X86Lib.X86Base.byte (match Z.to_nat (4 + c mod 16 / 4) with
     | 0%nat => p mod 4294967296 | 1%nat => (p / 4294967296) mod 4294967296
     | 2%nat => q mod 4294967296 | 3%nat => (q / 4294967296) mod 4294967296
     | 4%nat => lo mod 4294967296 | 5%nat => (lo / 4294967296) mod 4294967296
     | 6%nat => hi mod 4294967296 | 7%nat => (hi / 4294967296) mod 4294967296 | _ => 0 end) ((c mod 16) mod 4)) mod 256.
Proof.
  intros p q lo hi c Hlo Hhi Hc.
  destruct (c >=? 128) eqn:E1; destruct (128 <=? c) eqn:E2; xbool; try lia; [reflexivity|].
  remember (c mod 16) as r eqn:Er. assert (Hr : 0 <= r < 16) by (rewrite Er; zlia). clear Er.
  unfold AvxL.AvxModel.pshufb_tbl, AvxL.AvxModel.wb, X86Lib.X86Base.byte.
  assert (r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/ r = 7 \/ r = 8 \/ r = 9 \/ r = 10 \/ r = 11 \/ r = 12 \/ r = 13 \/ r = 14 \/ r = 15) as HH by lia.
  destruct HH as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]; subst r; simpl; xpow; zlia.
Qed.
'''
SHUF256_TAC = ('repeat (rewrite byte_hi by lia); repeat (rewrite byte_lo by lia); simpl Z.add.\n'
 'repeat rewrite (shuf_byte_hi a3 a4 a5 a6) by first [exact (wb_range _ _) | lia].\n'
 'repeat rewrite (shuf_byte a3 a4) by first [exact (wb_range _ _) | lia].\n'
 'unfold X86Lib.X86Base.pk4.\nrepeat (rewrite pack_hi by zlia); repeat (rewrite pack_lo by zlia).\nreflexivity.')
reg('xc_W06_mm256_shuffle_epi8')(lambda: std('xc_W06_mm256_shuffle_epi8', ('wb', 'pk4', 'byte', 'pshufb_tbl'), SHUF256_TAC, BASE + EXTRA + SHUF2))
reg('xc_W06_mm256_shuffle_epi8')(lambda: std('xc_W06_mm256_shuffle_epi8', ('wb', 'pk4', 'byte', 'pshufb_tbl'), SHUF256_TAC.replace('reflexivity.', 'repeat (apply cons_eq_intro; [ first [reflexivity | idtac] | ]).\nShow.'), BASE + EXTRA + SHUF2))

SHUF3 = SHUF2 + r'''
Lemma shuf_byte_lo8 : forall lo hi r s c, 0 <= lo < 18446744073709551616 -> 0 <= hi < 18446744073709551616 -> 0 <= c < 256 ->
  (if c >=? 128 then 0 else AvxL.AvxModel.pshufb_tbl lo hi (c mod 16)) =
  (if 128 <=? c then 0 else X86Lib.X86Base.byte (match Z.to_nat (c mod 16 / 4) with
     | 0%nat => lo mod 4294967296 | 1%nat => (lo / 4294967296) mod 4294967296
     | 2%nat => hi mod 4294967296 | 3%nat => (hi / 4294967296) mod 4294967296
     | 4%nat => r mod 4294967296 | 5%nat => (r / 4294967296) mod 4294967296
     | 6%nat => s mod 4294967296 | 7%nat => (s / 4294967296) mod 4294967296 | _ => 0 end) ((c mod 16) mod 4)) mod 256.
Proof.
  intros lo hi r s c Hlo Hhi Hc.
  destruct (c >=? 128) eqn:E1; destruct (128 <=? c) eqn:E2; xbool; try lia; [reflexivity|].
  remember (c mod 16) as r0 eqn:Er. assert (Hr : 0 <= r0 < 16) by (rewrite Er; zlia). clear Er.
  unfold AvxL.AvxModel.pshufb_tbl, AvxL.AvxModel.wb, X86Lib.X86Base.byte.
  assert (r0 = 0 \/ r0 = 1 \/ r0 = 2 \/ r0 = 3 \/ r0 = 4 \/ r0 = 5 \/ r0 = 6 \/ r0 = 7 \/ r0 = 8 \/ r0 = 9 \/ r0 = 10 \/ r0 = 11 \/ r0 = 12 \/ r0 = 13 \/ r0 = 14 \/ r0 = 15) as HH by lia.
  destruct HH as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]; subst r0; simpl; xpow; zlia.
Qed.
'''
SHUF256_TAC2 = SHUF256_TAC.replace('repeat rewrite (shuf_byte a3 a4)', 'repeat rewrite (shuf_byte_lo8 a3 a4 a5 a6)')
reg('xc_W06_mm256_shuffle_epi8')(lambda: std('xc_W06_mm256_shuffle_epi8', ('wb', 'pk4', 'byte', 'pshufb_tbl'), SHUF256_TAC2, BASE + EXTRA + SHUF3))
reg('xc_W06_mm256_shuffle_epi8@dbg')(lambda: std('xc_W06_mm256_shuffle_epi8', ('wb', 'pk4', 'byte', 'pshufb_tbl'), SHUF256_TAC2.replace('reflexivity.', 'repeat (apply cons_eq_intro; [ first [reflexivity | idtac] | ]).\nShow.'), BASE + EXTRA + SHUF3))
reg('xc_W06_mm256_shuffle_epi8@dbg2')(lambda: std('xc_W06_mm256_shuffle_epi8', ('wb', 'pk4', 'byte', 'pshufb_tbl'), SHUF256_TAC2.replace('reflexivity.', 'apply cons_eq_intro; [ | admit ].\nSet Printing All.\nShow.'), BASE + EXTRA + SHUF3))
reg('xc_W06_mm256_shuffle_epi8@dbg2')(lambda: std('xc_W06_mm256_shuffle_epi8', ('wb', 'pk4', 'byte', 'pshufb_tbl'), SHUF256_TAC2.replace('reflexivity.', 'apply cons_eq_intro; [ | admit ].\nrepeat f_equal.\nShow.'), BASE + EXTRA + SHUF3))
