(* ---- bit-level lemmas ---- *)
Lemma xcB_tb8 : forall x y n, 0 <= x < 256 -> 0 <= n ->
  Z.testbit (x + 256 * y) n = if n <? 8 then Z.testbit x n else Z.testbit y (n - 8).
Proof.
  intros x y n Hx Hn. destruct (n <? 8) eqn:E.
  - apply Z.ltb_lt in E.
    change 256 with (2 ^ 8).
    rewrite <- (Z.mod_pow2_bits_low (x + 2 ^ 8 * y) 8 n E).
    f_equal. rewrite (Z.mul_comm (2 ^ 8) y), Z.mod_add by (vm_compute; discriminate).
    apply Z.mod_small. lia.
  - apply Z.ltb_ge in E.
    assert (H1 : Z.testbit (x + 256 * y) n = Z.testbit (Z.shiftr (x + 256 * y) 8) (n - 8)).
    { rewrite Z.shiftr_spec by lia. f_equal. lia. }
    rewrite H1. rewrite Z.shiftr_div_pow2 by lia.
    change (2 ^ 8) with 256.
    f_equal. rewrite (Z.mul_comm 256 y), Z.div_add by (vm_compute; discriminate).
    rewrite Z.div_small by lia. lia.
Qed.

Lemma xcB_mod256_bit : forall x n, 0 <= n -> Z.testbit (x mod 256) n = if n <? 8 then Z.testbit x n else false.
Proof.
  intros x n Hn. change 256 with (2 ^ 8). destruct (n <? 8) eqn:E.
  - apply Z.ltb_lt in E. apply Z.mod_pow2_bits_low. lia.
  - apply Z.ltb_ge in E. apply Z.mod_pow2_bits_high. lia.
Qed.

Lemma xcB_pk4_bit : forall b0 b1 b2 b3 n, 0 <= n < 32 ->
  Z.testbit (X86Lib.X86Base.pk4 b0 b1 b2 b3) n =
  if n <? 8 then Z.testbit b0 n else if n <? 16 then Z.testbit b1 (n - 8) else if n <? 24 then Z.testbit b2 (n - 16) else Z.testbit b3 (n - 24).
Proof.
  intros b0 b1 b2 b3 n Hn. unfold X86Lib.X86Base.pk4.
  assert (E : b0 mod 256 + 256 * (b1 mod 256) + 65536 * (b2 mod 256) + 16777216 * (b3 mod 256)
            = b0 mod 256 + 256 * ((b1 mod 256) + 256 * ((b2 mod 256) + 256 * (b3 mod 256)))) by lia.
  rewrite E.
  assert (B0 := Z.mod_pos_bound b0 256 ltac:(lia)).
  assert (B1 := Z.mod_pos_bound b1 256 ltac:(lia)).
  assert (B2 := Z.mod_pos_bound b2 256 ltac:(lia)).
  assert (B3 := Z.mod_pos_bound b3 256 ltac:(lia)).
  rewrite xcB_tb8 by lia.
  destruct (n <? 8) eqn:E1.
  - rewrite xcB_mod256_bit by lia. rewrite E1. reflexivity.
  - apply Z.ltb_ge in E1.
    rewrite xcB_tb8 by lia.
    destruct (n - 8 <? 8) eqn:E2.
    + rewrite xcB_mod256_bit by lia. rewrite E2.
      destruct (n <? 16) eqn:E3; [reflexivity | apply Z.ltb_ge in E3; apply Z.ltb_lt in E2; lia].
    + apply Z.ltb_ge in E2. rewrite xcB_tb8 by lia.
      destruct (n - 8 - 8 <? 8) eqn:E4.
      * rewrite xcB_mod256_bit by lia. rewrite E4.
        apply Z.ltb_lt in E4.
        assert (E5 : (n <? 8) = false) by (apply Z.ltb_ge; lia).
        assert (E6 : (n <? 16) = false) by (apply Z.ltb_ge; lia).
        assert (E7 : (n <? 24) = true) by (apply Z.ltb_lt; lia).
        try rewrite E5; rewrite E6, E7; cbv iota. f_equal. lia.
      * apply Z.ltb_ge in E4. rewrite xcB_mod256_bit by lia.
        assert (E5 : (n <? 8) = false) by (apply Z.ltb_ge; lia).
        assert (E6 : (n <? 16) = false) by (apply Z.ltb_ge; lia).
        assert (E7 : (n <? 24) = false) by (apply Z.ltb_ge; lia).
        try rewrite E5; rewrite E6, E7; cbv iota.
        assert (E8 : (n - 8 - 8 - 8 <? 8) = true) by (apply Z.ltb_lt; lia).
        rewrite E8. f_equal. lia.
Qed.

Lemma xcB_pk4_high : forall b0 b1 b2 b3 n, 32 <= n -> Z.testbit (X86Lib.X86Base.pk4 b0 b1 b2 b3) n = false.
Proof.
  intros b0 b1 b2 b3 n Hn.
  assert (Hr : 0 <= X86Lib.X86Base.pk4 b0 b1 b2 b3 < 4294967296).
  { unfold X86Lib.X86Base.pk4.
    assert (B0 := Z.mod_pos_bound b0 256 ltac:(lia)). assert (B1 := Z.mod_pos_bound b1 256 ltac:(lia)).
    assert (B2 := Z.mod_pos_bound b2 256 ltac:(lia)). assert (B3 := Z.mod_pos_bound b3 256 ltac:(lia)). lia. }
  rewrite <- (Z.mod_small (X86Lib.X86Base.pk4 b0 b1 b2 b3) 4294967296) by lia.
  change 4294967296 with (2 ^ 32). apply Z.mod_pow2_bits_high. lia.
Qed.

Lemma xcB_byte_bit : forall w k j, 0 <= k -> 0 <= j < 8 ->
  Z.testbit (X86Lib.X86Base.byte w k) j = Z.testbit w (8 * k + j).
Proof.
  intros w k j Hk Hj. unfold X86Lib.X86Base.byte.
  change 256 with (2 ^ 8).
  rewrite Z.mod_pow2_bits_low by lia.
  rewrite <- Z.pow_mul_r by lia.
  rewrite <- Z.shiftr_div_pow2 by lia.
  rewrite Z.shiftr_spec by lia. f_equal. lia.
Qed.

Lemma xcB_wrap_bit : forall x n, 0 <= x < 4294967296 -> 0 <= n < 32 ->
  Z.testbit (PreluSpec.PreluCore.wrap32 x) n = Z.testbit x n.
Proof.
  intros x n Hx Hn.
  assert (E : (PreluSpec.PreluCore.wrap32 x) mod 4294967296 = x).
  { unfold PreluSpec.PreluCore.wrap32. change (2 ^ 31) with 2147483648. change (2 ^ 32) with 4294967296. zlia. }
  rewrite <- E at 2. change 4294967296 with (2 ^ 32). rewrite Z.mod_pow2_bits_low by lia. reflexivity.
Qed.

Lemma xcB_mask_bit : forall (c0 c1 c2 c3 : bool) n, 0 <= n < 32 ->
  Z.testbit ((if c0 then 255 else 0) + (if c1 then 65280 else 0) + (if c2 then 16711680 else 0) + (if c3 then 4278190080 else 0)) n
  = if n <? 8 then c0 else if n <? 16 then c1 else if n <? 24 then c2 else c3.
Proof.
  intros c0 c1 c2 c3 n Hn.
  assert (E : (if c0 then 255 else 0) + (if c1 then 65280 else 0) + (if c2 then 16711680 else 0) + (if c3 then 4278190080 else 0)
            = (if c0 then 255 else 0) + 256 * ((if c1 then 255 else 0) + 256 * ((if c2 then 255 else 0) + 256 * (if c3 then 255 else 0))))
    by (destruct c0, c1, c2, c3; reflexivity).
  rewrite E.
  assert (Hb : forall c : bool, 0 <= (if c then 255 else 0) < 256) by (intros []; lia).
  assert (Hj : forall (c : bool) j, 0 <= j < 8 -> Z.testbit (if c then 255 else 0) j = c).
  { intros c j Hj. destruct c.
    - change 255 with (Z.ones 8). rewrite Z.testbit_ones by lia. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
    - apply Z.testbit_0_l. }
  rewrite xcB_tb8 by (try apply Hb; lia).
  destruct (n <? 8) eqn:E1.
  - apply Z.ltb_lt in E1. apply Hj. lia.
  - apply Z.ltb_ge in E1. rewrite xcB_tb8 by (try apply Hb; lia).
    destruct (n - 8 <? 8) eqn:E2.
    + apply Z.ltb_lt in E2. rewrite Hj by lia.
      assert (E3 : (n <? 16) = true) by (apply Z.ltb_lt; lia). rewrite E3. reflexivity.
    + apply Z.ltb_ge in E2. rewrite xcB_tb8 by (try apply Hb; lia).
      assert (E3 : (n <? 16) = false) by (apply Z.ltb_ge; lia). rewrite E3.
      destruct (n - 8 - 8 <? 8) eqn:E4.
      * apply Z.ltb_lt in E4. rewrite Hj by lia.
        assert (E5 : (n <? 24) = true) by (apply Z.ltb_lt; lia). rewrite E5. reflexivity.
      * apply Z.ltb_ge in E4. rewrite Hj by lia.
        assert (E5 : (n <? 24) = false) by (apply Z.ltb_ge; lia). rewrite E5. reflexivity.
Qed.

Lemma xcB_mask_range : forall (c0 c1 c2 c3 : bool),
  0 <= (if c0 then 255 else 0) + (if c1 then 65280 else 0) + (if c2 then 16711680 else 0) + (if c3 then 4278190080 else 0) < 4294967296.
Proof. intros [] [] [] []; lia. Qed.

Lemma xcB_blend_lane : forall a b m, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> 0 <= m < 4294967296 ->
  X86Contracts.X86Lists.xu (X86Contracts.X86Lanes.x86_blendv_epi8 (X86Contracts.X86Lists.xs a) (X86Contracts.X86Lists.xs b) (X86Contracts.X86Lists.xs m))
  = X86Lib.X86Base.l_blendv_epi8 a b m.
Proof.
  intros a b m Ha Hb Hm.
  unfold X86Contracts.X86Lanes.x86_blendv_epi8, X86Contracts.X86Lists.xu, X86Contracts.X86Lists.xs, X86Lib.X86Base.l_blendv_epi8.
  rewrite (xcB_wrap_bit m 7), (xcB_wrap_bit m 15), (xcB_wrap_bit m 23), (xcB_wrap_bit m 31) by lia.
  set (c0 := Z.testbit m 7). set (c1 := Z.testbit m 15). set (c2 := Z.testbit m 23). set (c3 := Z.testbit m 31).
  set (S := (if c0 then 255 else 0) + (if c1 then 65280 else 0) + (if c2 then 16711680 else 0) + (if c3 then 4278190080 else 0)).
  assert (HS := xcB_mask_range c0 c1 c2 c3). fold S in HS.
  apply Z.bits_inj'. intros n Hn.
  destruct (n <? 32) eqn:E32.
  - apply Z.ltb_lt in E32.
    unfold X86Contracts.X86Lists.xu. change 4294967296 with (2 ^ 32). rewrite Z.mod_pow2_bits_low by lia.
    rewrite Z.lor_spec, !Z.land_spec, Z.lnot_spec by lia.
    rewrite !xcB_wrap_bit by lia.
    assert (Hsel : Z.testbit S n = if n <? 8 then c0 else if n <? 16 then c1 else if n <? 24 then c2 else c3)
      by (apply xcB_mask_bit; lia).
    rewrite Hsel. clear Hsel. clearbody S c0 c1 c2 c3.
    rewrite xcB_pk4_bit by lia.
    destruct (n <? 8) eqn:E1.
    + apply Z.ltb_lt in E1. destruct c0; cbv iota; rewrite ?xcB_byte_bit by lia; replace (8 * 0 + n) with n by lia;
      destruct (Z.testbit a n), (Z.testbit b n); reflexivity.
    + apply Z.ltb_ge in E1. destruct (n <? 16) eqn:E2.
      * apply Z.ltb_lt in E2. destruct c1; cbv iota; rewrite ?xcB_byte_bit by lia; replace (8 * 1 + (n - 8)) with n by lia;
        destruct (Z.testbit a n), (Z.testbit b n); reflexivity.
      * apply Z.ltb_ge in E2. destruct (n <? 24) eqn:E3.
        -- apply Z.ltb_lt in E3. destruct c2; cbv iota; rewrite ?xcB_byte_bit by lia; replace (8 * 2 + (n - 16)) with n by lia;
           destruct (Z.testbit a n), (Z.testbit b n); reflexivity.
        -- apply Z.ltb_ge in E3. destruct c3; cbv iota; rewrite ?xcB_byte_bit by lia; replace (8 * 3 + (n - 24)) with n by lia;
           destruct (Z.testbit a n), (Z.testbit b n); reflexivity.
  - apply Z.ltb_ge in E32.
    unfold X86Contracts.X86Lists.xu. change 4294967296 with (2 ^ 32). rewrite Z.mod_pow2_bits_high by lia.
    symmetry. apply xcB_pk4_high. lia.
Qed.
Lemma xc_W07_mm256_blendv_epi8 : forall (X0 : list Z) (X1 : list Z) (X2 : list Z), Zlength X0 = 8 -> X86Lib.Xtac.lanes_ok X0 -> Zlength X1 = 8 -> X86Lib.Xtac.lanes_ok X1 -> Zlength X2 = 8 -> X86Lib.Xtac.lanes_ok X2 -> X86Contracts.X86Lists.x86_blendv_epi8_list X0 X1 X2 = X86Lib.X86Lib.x86_mm256_blendv_epi8 X0 X1 X2.
Proof.
  intros; xdestr; cbv beta delta [X86Contracts.X86Lists.x86_blendv_epi8_list X86Contracts.X86Lists.amap3 X86Contracts.X86Lists.agen
    X86Lib.X86Lib.x86_mm256_blendv_epi8 X86Lib.X86Base.lw3 X86Lib.X86Base.agen]; xcomp.
  repeat (apply cons_eq_intro; [ apply xcB_blend_lane; assumption | ]); reflexivity.
Qed.
