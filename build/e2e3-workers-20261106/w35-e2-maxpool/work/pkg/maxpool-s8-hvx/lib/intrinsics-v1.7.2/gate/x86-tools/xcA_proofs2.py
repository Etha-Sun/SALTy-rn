# second part: helper lemmas (EXTRA) and tactic scripts for the shift / xor / extract / store lemmas
import xcA_mk
from xcA_proofs import reg, std, BASE

EXTRA = r'''
Lemma wb_range : forall w i, 0 <= AvxL.AvxModel.wb w i < 256.
Proof. intros. unfold AvxL.AvxModel.wb. apply Z.mod_pos_bound. lia. Qed.

Lemma lxor_lo : forall a b, Z.lxor (a mod 4294967296) (b mod 4294967296) = (Z.lxor a b) mod 4294967296.
Proof.
  intros a b. change 4294967296 with (2 ^ 32). apply Z.bits_inj'. intros n Hn.
  rewrite Z.lxor_spec. rewrite !Z.testbit_mod_pow2 by lia. rewrite Z.lxor_spec. destruct (n <? 32); reflexivity.
Qed.
Lemma lxor_hi : forall a b, Z.lxor ((a / 4294967296) mod 4294967296) ((b / 4294967296) mod 4294967296) = ((Z.lxor a b) / 4294967296) mod 4294967296.
Proof.
  intros a b. change 4294967296 with (2 ^ 32). apply Z.bits_inj'. intros n Hn.
  rewrite Z.lxor_spec. rewrite !Z.testbit_mod_pow2 by lia. rewrite <- !Z.shiftr_div_pow2 by lia.
  rewrite !Z.shiftr_spec by lia. rewrite Z.lxor_spec. destruct (n <? 32); reflexivity.
Qed.

Lemma div_le_self : forall x s, 0 <= x -> 0 <= s -> x / 2 ^ s <= x.
Proof.
  intros x s Hx Hs. assert (H1 : 1 <= 2 ^ s) by (rewrite <- (Z.pow_0_r 2); apply Z.pow_le_mono_r; lia).
  apply Z.div_le_upper_bound; [lia|]. nia.
Qed.
Lemma div_nonneg_pow : forall x s, 0 <= x -> 0 <= x / 2 ^ s.
Proof. intros x s Hx. destruct (Z.le_gt_cases 0 s) as [Hs|Hs]; [apply Z.div_pos; [assumption|apply Z.pow_pos_nonneg; lia]|rewrite Z.pow_neg_r by lia; rewrite Zdiv_0_r; lia]. Qed.

Lemma srl32_a : forall a s, 0 <= a < 18446744073709551616 -> 0 <= s -> s < 32 ->
  (a mod 4294967296 / 2 ^ s + 4294967296 * (a / 4294967296 / 2 ^ s)) mod 4294967296 = a mod 4294967296 / 2 ^ s.
Proof.
  intros a s Ha Hs0 Hs1.
  assert (H0 : a mod 4294967296 / 2 ^ s <= a mod 4294967296) by (apply div_le_self; [apply Z.mod_pos_bound; lia | lia]).
  assert (H1 : 0 <= a mod 4294967296 / 2 ^ s) by (apply div_nonneg_pow; apply Z.mod_pos_bound; lia).
  assert (H2 : a mod 4294967296 < 4294967296) by (apply Z.mod_pos_bound; lia).
  set (u := a mod 4294967296 / 2 ^ s) in *. set (v := a / 4294967296 / 2 ^ s) in *. zlia.
Qed.
Lemma srl32_b : forall a s, 0 <= a < 18446744073709551616 -> 0 <= s -> s < 32 ->
  ((a mod 4294967296 / 2 ^ s + 4294967296 * (a / 4294967296 / 2 ^ s)) / 4294967296) mod 4294967296 = (a / 4294967296) mod 4294967296 / 2 ^ s.
Proof.
  intros a s Ha Hs0 Hs1.
  assert (H0 : a mod 4294967296 / 2 ^ s <= a mod 4294967296) by (apply div_le_self; [apply Z.mod_pos_bound; lia | lia]).
  assert (H1 : 0 <= a mod 4294967296 / 2 ^ s) by (apply div_nonneg_pow; apply Z.mod_pos_bound; lia).
  assert (H2 : a mod 4294967296 < 4294967296) by (apply Z.mod_pos_bound; lia).
  assert (H3 : a / 4294967296 / 2 ^ s <= a / 4294967296) by (apply div_le_self; [apply Z.div_pos; lia | lia]).
  assert (H4 : a / 4294967296 < 4294967296) by (apply Z.div_lt_upper_bound; lia).
  assert (H5 : 0 <= a / 4294967296 / 2 ^ s) by (apply div_nonneg_pow; apply Z.div_pos; lia).
  rewrite (Z.mod_small (a / 4294967296) 4294967296) by (split; [apply Z.div_pos; lia | lia]).
  set (u := a mod 4294967296 / 2 ^ s) in *. set (v := a / 4294967296 / 2 ^ s) in *.
  assert (E : (u + 4294967296 * v) / 4294967296 = v) by zlia. rewrite E. apply Z.mod_small. lia.
Qed.
Lemma word_split : forall a, 0 <= a < 18446744073709551616 -> a mod 4294967296 + 4294967296 * ((a / 4294967296) mod 4294967296) = a.
Proof. intros a Ha. zlia. Qed.
Lemma srl64_b : forall a s, 0 <= a < 18446744073709551616 -> 0 <= s ->
  (a / 2 ^ s / 4294967296) mod 4294967296 = a / 2 ^ s / 4294967296.
Proof.
  intros a s Ha Hs.
  assert (H0 : a / 2 ^ s <= a) by (apply div_le_self; lia).
  assert (H1 : 0 <= a / 2 ^ s) by (apply div_nonneg_pow; lia).
  apply Z.mod_small. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia.
Qed.
Lemma srl64_b' : forall a s, 0 <= a < 18446744073709551616 -> 0 <= s ->
  a / 2 ^ s / 4294967296 < 4294967296.
Proof.
  intros a s Ha Hs.
  assert (H0 : a / 2 ^ s <= a) by (apply div_le_self; lia).
  apply Z.div_lt_upper_bound; lia.
Qed.
'''

@reg('xc_W06_mm_xor_si128')
def _():
    return std('xc_W06_mm_xor_si128', (), 'repeat rewrite lxor_hi; repeat rewrite lxor_lo; reflexivity.', BASE + EXTRA)

@reg('xc_W06_mm256_xor_si256')
def _():
    return std('xc_W06_mm256_xor_si256', (), 'repeat rewrite lxor_hi; repeat rewrite lxor_lo; reflexivity.', BASE + EXTRA)

@reg('xc_W06_mm_srli_epi32')
def _():
    return std('xc_W06_mm_srli_epi32', (), '''assert (E : a1 <? 32 = true) by (apply Z.ltb_lt; lia). rewrite E. cbv iota.
repeat rewrite srl32_b by lia. repeat rewrite srl32_a by lia. reflexivity.''', BASE + EXTRA)

@reg('xc_W06_mm_srli_epi64')
def _():
    return std('xc_W06_mm_srli_epi64', (), '''assert (E : a1 <? 64 = true) by (apply Z.ltb_lt; lia). rewrite E. cbv iota.
repeat rewrite word_split by lia. repeat rewrite srl64_b by lia.
repeat (rewrite (Z.mod_small (_ / 2 ^ a1) 4294967296) by (split; [apply div_nonneg_pow; lia | assert (_ <= a) by (apply div_le_self; lia); lia])).
reflexivity.''', BASE + EXTRA)

SUBS = r'''
Lemma subs8_range : forall x y, 0 <= AvxL.AvxModel.subs8 x y < 256.
Proof. intros. unfold AvxL.AvxModel.subs8. apply Z.mod_pos_bound. lia. Qed.
Lemma subs_byte : forall x y, 0 <= x < 256 -> 0 <= y < 256 ->
  AvxL.AvxModel.subs8 x y = (X86Lib.X86Base.sat8 (X86Lib.X86Base.s8 x - X86Lib.X86Base.s8 y)) mod 256.
Proof.
  intros x y Hx Hy. unfold AvxL.AvxModel.subs8, AvxL.AvxModel.s8, X86Lib.X86Base.sat8, X86Lib.X86Base.s8.
  destruct (x >=? 128) eqn:E1; destruct (x <? 128) eqn:E2; destruct (y >=? 128) eqn:E3; destruct (y <? 128) eqn:E4; xbool; try lia; reflexivity.
Qed.
Ltac xbytesS := repeat (rewrite byte_hi by lia); repeat (rewrite byte_lo by lia); simpl Z.add; unfold X86Lib.X86Base.pk4;
  repeat (rewrite pack_hi by first [exact (subs8_range _ _) | zlia]); repeat (rewrite pack_lo by first [exact (subs8_range _ _) | zlia]);
  repeat (rewrite subs_byte by exact (wb_range _ _)).
'''

D3 = ('wb', 'pk4', 'byte')
for n in ('xc_W06_mm_sub_epi8', 'xc_W06_mm256_sub_epi8'):
    reg(n)(lambda n=n: std(n, D3, 'xbytes.\nreflexivity.'))
for n in ('xc_W06_mm_subs_epi8', 'xc_W06_mm256_subs_epi8'):
    reg(n)(lambda n=n: std(n, D3 + ('subs8',), 'xbytesS.\nreflexivity.', BASE + EXTRA + SUBS))

SHUF = r'''
Lemma shuf_byte : forall lo hi c, 0 <= lo < 18446744073709551616 -> 0 <= hi < 18446744073709551616 -> 0 <= c < 256 ->
  (if c >=? 128 then 0 else AvxL.AvxModel.pshufb_tbl lo hi (c mod 16)) =
  (if 128 <=? c then 0 else X86Lib.X86Base.byte (match Z.to_nat (c mod 16 / 4) with
     | 0%nat => lo mod 4294967296 | 1%nat => (lo / 4294967296) mod 4294967296
     | 2%nat => hi mod 4294967296 | 3%nat => (hi / 4294967296) mod 4294967296 | _ => 0 end) ((c mod 16) mod 4)) mod 256.
Proof.
  intros lo hi c Hlo Hhi Hc.
  destruct (c >=? 128) eqn:E1; destruct (128 <=? c) eqn:E2; xbool; try lia; [reflexivity|].
  remember (c mod 16) as r eqn:Er. assert (Hr : 0 <= r < 16) by (rewrite Er; zlia). clear Er.
  unfold AvxL.AvxModel.pshufb_tbl, AvxL.AvxModel.wb, X86Lib.X86Base.byte.
  assert (r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/ r = 7 \/ r = 8 \/ r = 9 \/ r = 10 \/ r = 11 \/ r = 12 \/ r = 13 \/ r = 14 \/ r = 15) as HH by lia.
  destruct HH as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]; subst r; simpl; xpow; zlia.
Qed.
'''
reg('xc_W06_mm_shuffle_epi8')(lambda: std('xc_W06_mm_shuffle_epi8', ('wb', 'pk4', 'byte', 'pshufb_tbl'),
  'repeat (rewrite byte_hi by lia); repeat (rewrite byte_lo by lia); simpl Z.add.\nrepeat rewrite shuf_byte by first [exact (wb_range _ _) | lia].\nunfold X86Lib.X86Base.pk4.\nrepeat (rewrite pack_hi by zlia); repeat (rewrite pack_lo by zlia).\nreflexivity.', BASE + EXTRA + SHUF))
