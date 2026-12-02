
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

Lemma shuf_g1 : forall p q lo hi c, 0 <= lo < 18446744073709551616 -> 0 <= hi < 18446744073709551616 -> 0 <= c < 256 ->
  (if c >=? 128 then 0 else AvxL.AvxModel.pshufb_tbl lo hi (c mod 16)) =
  (if 128 <=? c then 0 else X86Lib.X86Base.byte (Znth (4 + c mod 16 / 4) [p mod 4294967296; (p / 4294967296) mod 4294967296; q mod 4294967296; (q / 4294967296) mod 4294967296; lo mod 4294967296; (lo / 4294967296) mod 4294967296; hi mod 4294967296; (hi / 4294967296) mod 4294967296] 0) ((c mod 16) mod 4)) mod 256.
Proof.
  intros p q lo hi c Hlo Hhi Hc.
  destruct (c >=? 128) eqn:E1; destruct (128 <=? c) eqn:E2; xbool; try lia; [reflexivity|].
  remember (c mod 16) as r0 eqn:Er. assert (Hr : 0 <= r0 < 16) by (rewrite Er; zlia). clear Er.
  unfold AvxL.AvxModel.pshufb_tbl, AvxL.AvxModel.wb, X86Lib.X86Base.byte, Znth.
  assert (r0 = 0 \/ r0 = 1 \/ r0 = 2 \/ r0 = 3 \/ r0 = 4 \/ r0 = 5 \/ r0 = 6 \/ r0 = 7 \/ r0 = 8 \/ r0 = 9 \/ r0 = 10 \/ r0 = 11 \/ r0 = 12 \/ r0 = 13 \/ r0 = 14 \/ r0 = 15) as HH by lia.
  destruct HH as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]; subst r0; simpl; xpow; zlia.
Qed.

Lemma shuf_g0 : forall p q lo hi c, 0 <= lo < 18446744073709551616 -> 0 <= hi < 18446744073709551616 -> 0 <= c < 256 ->
  (if c >=? 128 then 0 else AvxL.AvxModel.pshufb_tbl lo hi (c mod 16)) =
  (if 128 <=? c then 0 else X86Lib.X86Base.byte (Znth (c mod 16 / 4) [lo mod 4294967296; (lo / 4294967296) mod 4294967296; hi mod 4294967296; (hi / 4294967296) mod 4294967296; p mod 4294967296; (p / 4294967296) mod 4294967296; q mod 4294967296; (q / 4294967296) mod 4294967296] 0) ((c mod 16) mod 4)) mod 256.
Proof.
  intros p q lo hi c Hlo Hhi Hc.
  destruct (c >=? 128) eqn:E1; destruct (128 <=? c) eqn:E2; xbool; try lia; [reflexivity|].
  remember (c mod 16) as r0 eqn:Er. assert (Hr : 0 <= r0 < 16) by (rewrite Er; zlia). clear Er.
  unfold AvxL.AvxModel.pshufb_tbl, AvxL.AvxModel.wb, X86Lib.X86Base.byte, Znth.
  assert (r0 = 0 \/ r0 = 1 \/ r0 = 2 \/ r0 = 3 \/ r0 = 4 \/ r0 = 5 \/ r0 = 6 \/ r0 = 7 \/ r0 = 8 \/ r0 = 9 \/ r0 = 10 \/ r0 = 11 \/ r0 = 12 \/ r0 = 13 \/ r0 = 14 \/ r0 = 15) as HH by lia.
  destruct HH as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]; subst r0; simpl; xpow; zlia.
Qed.

Lemma shuf_g0_4 : forall lo hi c, 0 <= lo < 18446744073709551616 -> 0 <= hi < 18446744073709551616 -> 0 <= c < 256 ->
  (if c >=? 128 then 0 else AvxL.AvxModel.pshufb_tbl lo hi (c mod 16)) =
  (if 128 <=? c then 0 else X86Lib.X86Base.byte (Znth (c mod 16 / 4) [lo mod 4294967296; (lo / 4294967296) mod 4294967296; hi mod 4294967296; (hi / 4294967296) mod 4294967296] 0) ((c mod 16) mod 4)) mod 256.
Proof.
  intros lo hi c Hlo Hhi Hc.
  destruct (c >=? 128) eqn:E1; destruct (128 <=? c) eqn:E2; xbool; try lia; [reflexivity|].
  remember (c mod 16) as r0 eqn:Er. assert (Hr : 0 <= r0 < 16) by (rewrite Er; zlia). clear Er.
  unfold AvxL.AvxModel.pshufb_tbl, AvxL.AvxModel.wb, X86Lib.X86Base.byte, Znth.
  assert (r0 = 0 \/ r0 = 1 \/ r0 = 2 \/ r0 = 3 \/ r0 = 4 \/ r0 = 5 \/ r0 = 6 \/ r0 = 7 \/ r0 = 8 \/ r0 = 9 \/ r0 = 10 \/ r0 = 11 \/ r0 = 12 \/ r0 = 13 \/ r0 = 14 \/ r0 = 15) as HH by lia.
  destruct HH as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]; subst r0; simpl; xpow; zlia.
Qed.

Lemma xc_W06_mm_shuffle_epi8 : forall (X : list Z) (Y : list Z), Zlength X = 2 -> X86Lib.Xtac.lanes64_ok X -> Zlength Y = 2 -> X86Lib.Xtac.lanes64_ok Y -> X86Lib.X86Lib.split64 (AvxL.AvxLists.av_shuf128_l X Y) = X86Lib.X86Lib.x86_mm_shuffle_epi8 (X86Lib.X86Lib.split64 X) (X86Lib.X86Lib.split64 Y).
Proof.
intros; xdestr; cbv beta delta [AvxL.AvxLists.av_shuf128_l AvxL.AvxModel.av_pshufb AvxL.AvxModel.pack8 X86Lib.X86Lib.x86_mm_shuffle_epi8 X86Lib.X86Lib.split64 X86Lib.X86Base.agen X86Lib.X86Base.M32]; xcomp.
repeat (rewrite byte_hi by lia); repeat (rewrite byte_lo by lia); simpl Z.add.
repeat rewrite shuf_g0_4 by first [exact (wb_range _ _) | lia].
cbv [Znth]; simpl.
unfold X86Lib.X86Base.pk4.
repeat (rewrite pack_hi by zlia); repeat (rewrite pack_lo by zlia).
reflexivity.
Qed.
