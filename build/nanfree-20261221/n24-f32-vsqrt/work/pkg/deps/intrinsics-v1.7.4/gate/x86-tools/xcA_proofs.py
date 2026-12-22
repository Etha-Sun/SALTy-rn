import xcA_mk
PROOFS = {}
def get(n):
    return PROOFS[n]()
def reg(n):
    def deco(f):
        PROOFS[n] = f
        return f
    return deco

BASE = r'''
Arguments AvxL.AvxModel.wb : simpl never.
Arguments X86Lib.X86Base.pk4 : simpl never.
Arguments X86Lib.X86Base.byte : simpl never.

Lemma byte_lo : forall w k, 0 <= w < 18446744073709551616 -> 0 <= k < 4 ->
  X86Lib.X86Base.byte (w mod 4294967296) k = AvxL.AvxModel.wb w k.
Proof.
  intros w k Hw Hk. unfold X86Lib.X86Base.byte, AvxL.AvxModel.wb.
  assert (k = 0 \/ k = 1 \/ k = 2 \/ k = 3) as [E|[E|[E|E]]] by lia; subst k; xpow; zlia.
Qed.
Lemma byte_hi : forall w k, 0 <= w < 18446744073709551616 -> 0 <= k < 4 ->
  X86Lib.X86Base.byte ((w / 4294967296) mod 4294967296) k = AvxL.AvxModel.wb w (4 + k).
Proof.
  intros w k Hw Hk. unfold X86Lib.X86Base.byte, AvxL.AvxModel.wb.
  assert (k = 0 \/ k = 1 \/ k = 2 \/ k = 3) as [E|[E|[E|E]]] by lia; subst k; xpow; zlia.
Qed.
Lemma pack_lo : forall f0 f1 f2 f3 f4 f5 f6 f7, 0 <= f0 < 256 -> 0 <= f1 < 256 -> 0 <= f2 < 256 -> 0 <= f3 < 256 ->
  0 <= f4 < 256 -> 0 <= f5 < 256 -> 0 <= f6 < 256 -> 0 <= f7 < 256 ->
  (f0 + 256 * f1 + 65536 * f2 + 16777216 * f3 + 4294967296 * f4 + 1099511627776 * f5 + 281474976710656 * f6 + 72057594037927936 * f7) mod 4294967296
  = f0 + 256 * f1 + 65536 * f2 + 16777216 * f3.
Proof. intros. zlia. Qed.
Lemma pack_hi : forall f0 f1 f2 f3 f4 f5 f6 f7, 0 <= f0 < 256 -> 0 <= f1 < 256 -> 0 <= f2 < 256 -> 0 <= f3 < 256 ->
  0 <= f4 < 256 -> 0 <= f5 < 256 -> 0 <= f6 < 256 -> 0 <= f7 < 256 ->
  ((f0 + 256 * f1 + 65536 * f2 + 16777216 * f3 + 4294967296 * f4 + 1099511627776 * f5 + 281474976710656 * f6 + 72057594037927936 * f7) / 4294967296) mod 4294967296
  = f4 + 256 * f5 + 65536 * f6 + 16777216 * f7.
Proof. intros. zlia. Qed.
Ltac xbytes := repeat (rewrite byte_hi by lia); repeat (rewrite byte_lo by lia); simpl Z.add; unfold X86Lib.X86Base.pk4;
  repeat (rewrite pack_hi by zlia); repeat (rewrite pack_lo by zlia).
Ltac xlanes := repeat (apply cons_eq_intro; [ rewrite ?Z.mod_mod by lia; reflexivity | ]); reflexivity.
'''

@reg('xc_W06_mm_sub_epi8')
def _():
    f, hdr, stmt, proof = xcA_mk.gen('xc_W06_mm_sub_epi8')
    d = xcA_mk.delta(proof, drop=('wb', 'pk4', 'byte'))
    return BASE, 'intros; xdestr; cbv beta delta [%s]; xcomp.\nxbytes.\nShow.' % d

def std(name, drop, tac, helpers=None):
    f, hdr, stmt, proof = xcA_mk.gen(name)
    d = xcA_mk.delta(proof, drop=drop)
    return (BASE if helpers is None else helpers), ('intros; xdestr; cbv beta delta [%s]; xcomp.\n' % d) + tac

@reg('xc_W06_mm_shuffle_epi8')
def _():
    return std('xc_W06_mm_shuffle_epi8', ('wb', 'pk4', 'byte', 'pshufb_tbl'), 'xbytes.\nShow.')

