
Lemma div_le_self : forall x s, 0 <= x -> 0 <= s -> x / 2 ^ s <= x.
Proof.
  intros x s Hx Hs. assert (H1 : 1 <= 2 ^ s) by (rewrite <- (Z.pow_0_r 2); apply Z.pow_le_mono_r; lia).
  apply Z.div_le_upper_bound; [lia|]. nia.
Qed.
Lemma div_nonneg_pow : forall x s, 0 <= x -> 0 <= x / 2 ^ s.
Proof. intros x s Hx. destruct (Z.le_gt_cases 0 s) as [Hs|Hs]; [apply Z.div_pos; [assumption|apply Z.pow_pos_nonneg; lia]|rewrite Z.pow_neg_r by lia; rewrite Zdiv_0_r; lia]. Qed.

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

Lemma xc_W12_mm_srli_epi64_avx_u8_h : forall (X : list Z) (a1 : Z), Zlength X = 4 -> X86Lib.Xtac.lanes_ok X -> 0 <= a1 -> AvxM.AvxModel.avx_srli_epi64 X a1 = X86Lib.X86Lib.x86_mm_srli_epi64 X a1.
Proof.
intros; xdestr; cbv beta delta [AvxM.AvxModel.avx_srli_epi64 VclampSpec.VclampSpec.vgen X86Lib.X86Lib.x86_mm_srli_epi64 X86Lib.X86Base.agen X86Lib.X86Base.M32]; xcomp.
repeat rewrite shr64 by lia.
repeat (rewrite (Z.mod_small ((if _ <? 64 then _ else _) / 4294967296) 4294967296) by (apply T_bound; lia)).
reflexivity.
Qed.
