(* Generic and tail-path algebra of the AVX2 vclamp proofs (signed): array ranges, index shifts, output merges,
   bit patterns of the tail length, word-register shifts, b8s_out extensions. *)
From Coq Require Import ZArith List Lia Bool String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic IntLib.
Import Snaive_C_Rules64.
Require Import VclampSpec.VclampSpec.
Require Import VclampAvx.AvxModel.
Require Import VclampAvx.AvxLemmas.
Local Open Scope string_scope.
Local Open Scope sac.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Import ListNotations.

(* ---- element ranges of a char array ---- *)
Lemma CharArray_seg_range_pure : forall (l : list Z) x lo hi,
  CharArray.seg x lo hi l |-- “ Forall (fun v => -128 <= v <= 127) l ”.
Proof.
  induction l; intros; unfold CharArray.seg; simpl.
  - entailer!.
  - unfold StoreCharAsElement.storeA.
    prop_apply (store_char_range (x + lo * 1) a). Intros.
    pose proof (IHl x (lo + 1) hi) as IH. unfold CharArray.seg in IH.
    prop_apply IH. Intros.
    entailer!.
Qed.

Lemma CharArray_full_range_pure : forall (l : list Z) x n,
  CharArray.full x n l |-- “ Forall (fun v => -128 <= v <= 127) l ”.
Proof.
  intros. sep_apply (CharArray.full_to_seg x n l). apply CharArray_seg_range_pure.
Qed.

Lemma Znth_char_range : forall (l : list Z) i, Forall (fun v => -128 <= v <= 127) l -> -128 <= Znth i l 0 <= 127.
Proof.
  intros. unfold Znth.
  destruct (Nat.lt_ge_cases (Z.to_nat i) (List.length l)) as [Hl|Hl].
  - rewrite Forall_forall in H. apply H. apply nth_In. exact Hl.
  - rewrite nth_overflow by exact Hl. lia.
Qed.

(* ---- index normalisation ---- *)
Lemma idxE : forall (L : list Z) input input_pre n j,
  Znth (Z.quot (input + n * sizeof(CHAR) - input_pre) sizeof(CHAR) + j) L 0
  = Znth (Z.quot (input - input_pre) sizeof(CHAR) + (n + j)) L 0.
Proof.
  intros. rewrite sizeof_char. rewrite !Z.quot_1_r. f_equal. lia.
Qed.

Lemma idxS : forall x y, Z.quot (x - y) sizeof(CHAR) = x - y.
Proof. intros. rewrite sizeof_char. apply Z.quot_1_r. Qed.

Lemma idxQ : forall x y q, x = y + q * sizeof(CHAR) -> Z.quot (x - y) sizeof(CHAR) = q.
Proof. intros. rewrite sizeof_char in *. rewrite Z.quot_1_r. lia. Qed.

(* ---- output merges ---- *)
Lemma merge2 : forall output_pre output K b (l1 l2 : list Z), 0 <= K -> 0 <= b ->
  output = output_pre + K * sizeof(CHAR) ->
  CharArray.full output b l2 ** CharArray.full output_pre K l1
  |-- CharArray.full output_pre (K + b) (l1 ++ l2).
Proof.
  intros output_pre output K b l1 l2 HK Hb Ho.
  pose proof (CharArray.full_merge_to_full output_pre K (K + b) l1 l2) as H1.
  replace (K + b - K) with b in H1 by lia.
  replace output with (output_pre + K * sizeof(CHAR)) by lia.
  rewrite (logic_equiv_sepcon_comm (CharArray.full (output_pre + K * sizeof(CHAR)) b l2) (CharArray.full output_pre K l1)).
  apply H1. lia.
Qed.

Lemma merge_out : forall output_pre output K a b (l1 l2 : list Z), 0 <= K -> 0 <= a -> 0 <= b ->
  output = output_pre + K * sizeof(CHAR) ->
  CharArray.full output_pre (K + a) l1 ** CharArray.full (output + a * sizeof(CHAR)) b l2
  |-- CharArray.full output_pre (K + a + b) (l1 ++ l2).
Proof.
  intros output_pre output K a b l1 l2 HK Ha Hb Ho.
  pose proof (CharArray.full_merge_to_full output_pre (K + a) (K + a + b) l1 l2) as H1.
  replace (K + a + b - (K + a)) with b in H1 by lia.
  replace (output + a * sizeof(CHAR)) with (output_pre + (K + a) * sizeof(CHAR)) by (rewrite Ho, sizeof_char; lia).
  apply H1. lia.
Qed.

(* ---- bit patterns of the tail length 0 <= b < 16 ---- *)
Lemma land_bits16 : forall b, 0 <= b < 16 ->
  (Z.land b 8 = 0 \/ Z.land b 8 = 8) /\ (Z.land b 4 = 0 \/ Z.land b 4 = 4) /\
  (Z.land b 2 = 0 \/ Z.land b 2 = 2) /\ (Z.land b 1 = 0 \/ Z.land b 1 = 1) /\
  b = Z.land b 8 + Z.land b 4 + Z.land b 2 + Z.land b 1.
Proof.
  intros b Hb.
  assert (E : b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7 \/ b = 8 \/ b = 9 \/ b = 10 \/ b = 11 \/ b = 12 \/ b = 13 \/ b = 14 \/ b = 15) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]; subst b; vm_compute; repeat split; auto.
Qed.

Lemma land_nz : forall b k, 0 <= b -> 0 < k -> Z.land b k <> 0 -> Z.land b k > 0.
Proof.
  intros b k Hb Hk H. pose proof (Z.land_nonneg b k) as H1. lia.
Qed.

(* ---- b8s_out extensions ---- *)
Lemma quot128_unique : forall b q, 0 <= b -> 128 * q <= b -> b < 128 * q + 128 -> Z.quot b 128 = q.
Proof.
  intros. pose proof (quot128_bounds b H). nia.
Qed.

Lemma b8s_out_step_MM : forall lo hi b L K n, 0 <= K -> 0 <= n -> K + n <= 128 * Z.quot b 128 ->
  b8s_out lo hi b L (K + n) = b8s_out lo hi b L K ++ vgen (fun i => clampMM (Znth (K + i) L 0) lo hi) n.
Proof.
  intros. unfold b8s_out. rewrite vgen_app by lia. f_equal. apply vgen_ext. intros i Hi.
  unfold b8s_el. replace (K + i <? 128 * Z.quot b 128) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

Lemma b8s_out_step_mM : forall lo hi b L K n, 0 <= K -> 0 <= n -> 128 * Z.quot b 128 <= K ->
  b8s_out lo hi b L (K + n) = b8s_out lo hi b L K ++ vgen (fun i => clampmM (Znth (K + i) L 0) lo hi) n.
Proof.
  intros. unfold b8s_out. rewrite vgen_app by lia. f_equal. apply vgen_ext. intros i Hi.
  unfold b8s_el. replace (K + i <? 128 * Z.quot b 128) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma b8s_el_mM : forall lo hi b L i, 128 * Z.quot b 128 <= i ->
  b8s_el lo hi b L i = clampmM (Znth i L 0) lo hi.
Proof.
  intros. unfold b8s_el. replace (i <? 128 * Z.quot b 128) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

(* ---- word registers: range predicate and shifts ---- *)
Definition ok4 (V : list Z) : Prop := Zlength V = 4 /\ forall j, 0 <= j < 4 -> 0 <= Znth j V 0 < 4294967296.

Lemma wbyte_def : forall w k, wbyte w k = (w / 256 ^ k) mod 256.
Proof. reflexivity. Qed.

Lemma ok4_unp : forall V, ok4 V -> ok4 (avx_unpackhi_epi64 V V).
Proof.
  intros V [HL H]. unfold ok4, avx_unpackhi_epi64. split.
  - rewrite Zlength_vgen; lia.
  - intros j Hj. rewrite Znth_vgen by lia. destruct (j <? 2) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; apply H; lia.
Qed.

Lemma ok4_srl64 : forall V n, ok4 V -> ok4 (avx_srli_epi64 V n).
Proof.
  intros V n [HL H]. unfold ok4, avx_srli_epi64. rewrite HL. split.
  - rewrite Zlength_vgen; lia.
  - intros j Hj. rewrite Znth_vgen by lia.
    destruct (j mod 2 =? 0); [apply Z.mod_pos_bound; lia | apply Z.mod_pos_bound; lia].
Qed.

Lemma d4_small : forall k, 0 <= k < 4 -> k / 4 = 0 /\ k mod 4 = k.
Proof. intros. split; [apply Z.div_small | apply Z.mod_small]; lia. Qed.

Lemma d4_shift : forall k c, (k + 4 * c) / 4 = k / 4 + c /\ (k + 4 * c) mod 4 = k mod 4.
Proof.
  intros. rewrite (Z.mul_comm 4 c). split; [apply Z.div_add; lia | apply Z.mod_add; lia].
Qed.

Lemma d4_01 : forall k, 0 <= k < 8 -> (k / 4 = 0 \/ k / 4 = 1).
Proof.
  intros k Hk. pose proof (Z.div_mod k 4 ltac:(lia)). pose proof (Z.mod_pos_bound k 4 ltac:(lia)). nia.
Qed.

Lemma byte_unp : forall V k, 0 <= k < 8 ->
  avx_byte_s (avx_unpackhi_epi64 V V) k = avx_byte_s V (k + 8).
Proof.
  intros V k Hk. unfold avx_byte_s, avx_unpackhi_epi64.
  pose proof (d4_01 k Hk) as Hq.
  rewrite Znth_vgen by lia.
  replace (k + 8) with (k + 4 * 2) by lia. rewrite (proj1 (d4_shift k 2)), (proj2 (d4_shift k 2)).
  replace (k / 4 <? 2) with true by (symmetry; apply Z.ltb_lt; lia).
  f_equal. f_equal. f_equal. lia.
Qed.

Lemma byte_srl64 : forall V k, ok4 V -> 0 <= k < 4 ->
  avx_byte_s (avx_srli_epi64 V 32) k = avx_byte_s V (k + 4).
Proof.
  intros V k [HL H] Hk. unfold avx_byte_s, avx_srli_epi64. rewrite HL.
  destruct (d4_small k Hk) as [E1 E2]. rewrite E1, E2.
  replace (k + 4) with (k + 4 * 1) by lia. rewrite (proj1 (d4_shift k 1)), (proj2 (d4_shift k 1)), E1, E2.
  rewrite Znth_vgen by lia. cbv beta zeta.
  change (0 mod 2 =? 0) with true. change (0 / 2) with 0. cbv iota.
  change (2 * 0) with 0. change (0 + 1) with 1.
  pose proof (H 0 ltac:(lia)) as H0. pose proof (H 1 ltac:(lia)) as H1.
  assert (E : Z.shiftr (Znth 0 V 0 + 4294967296 * Znth 1 V 0) 32 = Znth 1 V 0).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 32) with 4294967296.
    rewrite (Z.mul_comm 4294967296 (Znth 1 V 0)), Z.div_add by lia.
    rewrite Z.div_small by lia. lia. }
  rewrite E. rewrite Z.mod_small by lia. f_equal.
Qed.

Lemma byte_srl32 : forall V k, ok4 V -> 0 <= k < 2 ->
  avx_byte_s (avx_srli_epi32 V 16) k = avx_byte_s V (k + 2).
Proof.
  intros V k [HL H] Hk. unfold avx_byte_s, avx_srli_epi32. rewrite HL.
  destruct (d4_small k ltac:(lia)) as [E1 E2]. rewrite E1, E2.
  destruct (d4_small (k + 2) ltac:(lia)) as [E3 E4]. rewrite E3, E4.
  rewrite Znth_vgen by lia.
  pose proof (H 0 ltac:(lia)) as H0.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 16) with 65536.
  unfold wbyte.
  assert (Hk' : k = 0 \/ k = 1) by lia.
  destruct Hk' as [Hk'|Hk']; subst k; simpl;
    change (256 ^ 2) with 65536; change (256 ^ 3) with 16777216; change (256 ^ 1) with 256; change (256 ^ 0) with 1;
    rewrite ?Z.div_1_r; try rewrite Z.div_div by lia; reflexivity.
Qed.

(* the 32- and 16-bit stores of the low part of a register *)
Lemma u32_s32of : forall w, 0 <= w < 4294967296 -> unsigned_last_nbits (s32of w) 32 = w.
Proof.
  intros w Hw. unfold unsigned_last_nbits, s32of. change (2 ^ 32) with 4294967296.
  destruct (Z_lt_dec w 2147483648).
  - replace ((w + 2147483648) mod 4294967296) with (w + 2147483648) by (symmetry; apply Z.mod_small; lia).
    replace (w + 2147483648 - 2147483648) with w by lia. apply Z.mod_small. lia.
  - replace (w + 2147483648) with ((w - 2147483648) + 1 * 4294967296) by lia.
    rewrite Z.mod_add by lia. rewrite (Z.mod_small (w - 2147483648)) by lia.
    replace (w - 2147483648 - 2147483648) with (w + (-1) * 4294967296) by lia.
    rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

Lemma mod_mod_div : forall a c m, 0 < c -> 0 < m -> (a mod (c * m)) mod c = a mod c.
Proof.
  intros. rewrite (Z.rem_mul_r a c m) by lia. rewrite (Z.mul_comm c ((a / c) mod m)). rewrite Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.

Lemma u16_s32of : forall w, 0 <= w < 4294967296 -> unsigned_last_nbits (s32of w) 16 = w mod 65536.
Proof.
  intros w Hw. unfold unsigned_last_nbits. change (2 ^ 16) with 65536.
  pose proof (u32_s32of w Hw) as E. unfold unsigned_last_nbits in E. change (2 ^ 32) with 4294967296 in E.
  rewrite <- (mod_mod_div (s32of w) 65536 65536) by lia. change (65536 * 65536) with 4294967296. rewrite E. reflexivity.
Qed.

Lemma le32_bytes : forall V n, ok4 V -> 0 <= n <= 4 ->
  le_bytes_s (unsigned_last_nbits (avx_cvtsi128_si32 V) 32) n = vgen (fun k => avx_byte_s V k) n.
Proof.
  intros V n [HL H] Hn. unfold avx_cvtsi128_si32. pose proof (H 0 ltac:(lia)) as H0.
  rewrite u32_s32of by lia. unfold le_bytes_s. apply vgen_ext. intros k Hk.
  unfold avx_byte_s. destruct (d4_small k ltac:(lia)) as [E1 E2]; rewrite E1, E2.
  unfold wbyte. rewrite <- s8of_u8of. unfold u8of. reflexivity.
Qed.

Lemma le16_bytes : forall V n, ok4 V -> 0 <= n <= 2 ->
  le_bytes_s (unsigned_last_nbits (avx_cvtsi128_si32 V) 16) n = vgen (fun k => avx_byte_s V k) n.
Proof.
  intros V n [HL H] Hn. unfold avx_cvtsi128_si32. pose proof (H 0 ltac:(lia)) as H0.
  rewrite u16_s32of by lia. unfold le_bytes_s. apply vgen_ext. intros k Hk.
  unfold avx_byte_s. destruct (d4_small k ltac:(lia)) as [E1 E2]; rewrite E1, E2.
  unfold wbyte.
  assert (Hk' : k = 0 \/ k = 1) by lia.
  pose proof (Z.rem_mul_r (Znth 0 V 0) 256 256 ltac:(lia) ltac:(lia)) as M.
  destruct Hk' as [Hk'|Hk']; subst k.
  - rewrite !Z.pow_0_r, !Z.div_1_r. rewrite <- s8of_u8of. unfold u8of.
    change 65536 with (256 * 256). rewrite mod_mod_div by lia. reflexivity.
  - rewrite !Z.pow_1_r. change 65536 with (256 * 256). rewrite M.
    replace ((Znth 0 V 0 mod 256 + 256 * (Znth 0 V 0 / 256 mod 256)) / 256) with (Znth 0 V 0 / 256 mod 256).
    + rewrite <- s8of_u8of. unfold u8of. reflexivity.
    + pose proof (Z.mod_pos_bound (Znth 0 V 0) 256 ltac:(lia)).
      pose proof (Z.mod_pos_bound (Znth 0 V 0 / 256) 256 ltac:(lia)).
      rewrite (Z.mul_comm 256 (Znth 0 V 0 / 256 mod 256)).
      rewrite (Z.div_add (Znth 0 V 0 mod 256) (Znth 0 V 0 / 256 mod 256) 256 ltac:(lia)).
      rewrite (Z.div_small (Znth 0 V 0 mod 256) 256 ltac:(lia)). lia.
Qed.



Lemma ok4_vgen : forall f, (forall j, 0 <= f j < 4294967296) -> ok4 (vgen f 4).
Proof. intros f H. split; [rewrite Zlength_vgen; lia | intros j Hj; rewrite Znth_vgen by lia; apply H]. Qed.

Lemma ok4_max : forall X Y, Zlength X = 4 -> ok4 (avx_max_epi8 X Y).
Proof. intros. unfold avx_max_epi8. rewrite H. apply ok4_vgen. intros. unfold w_map2_s. apply w_of_bytes_range. Qed.

Lemma ok4_min : forall X Y, Zlength X = 4 -> ok4 (avx_min_epi8 X Y).
Proof. intros. unfold avx_min_epi8. rewrite H. apply ok4_vgen. intros. unfold w_map2_s. apply w_of_bytes_range. Qed.

Lemma ok4_load128 : forall T i, ok4 (avx_loadu_i128 T i).
Proof. intros. unfold avx_loadu_i128. apply ok4_vgen. intros. unfold avx_word_of. apply w_of_bytes_range. Qed.

Lemma ok4_clamp128_s : forall T i lo hi,
  ok4 (avx_max_epi8 (avx_min_epi8 (avx_loadu_i128 T i) (avx_cast256_128 (avx_set1_epi8 hi))) (avx_cast256_128 (avx_set1_epi8 lo))).
Proof. intros. apply ok4_max. rewrite Zlength_min_s. apply Zlength_loadu128. Qed.

Lemma b8s_out_zero : forall lo hi b L, b8s_out lo hi b L 0 = nil.
Proof. intros. reflexivity. Qed.

Hint Resolve ok4_clamp128_s : ok4db.

Ltac bchain HL lo hi :=
  repeat first
   [ rewrite byte_srl32 by first [lia | eauto with ok4db]
   | rewrite byte_srl64 by first [lia | eauto with ok4db]
   | rewrite byte_unp by lia
   | rewrite (byte_clampmM128_s _ lo hi _ HL ltac:(lia) ltac:(lia)) by lia ].

Lemma merge_adj_u : forall p q r r' a b n (l1 l2 : list Z), q = p + a -> r = q + b -> r' = r -> 0 <= a -> 0 <= b ->
  CharArray.full q b l2 ** (CharArray.undef_full r n ** CharArray.full p a l1)
  |-- CharArray.undef_full r' n ** CharArray.full p (a + b) (l1 ++ l2).
Proof.
  intros p q r r' a b n l1 l2 Hq Hr Hr' Ha Hb. subst r'.
  pose proof (CharArray.full_merge_to_full p a (a + b) l1 l2) as H1.
  replace (a + b - a) with b in H1 by lia.
  assert (H2 : CharArray.full p a l1 ** CharArray.full q b l2 |-- CharArray.full p (a + b) (l1 ++ l2)).
  { replace q with (p + a * sizeof(CHAR)) by (rewrite sizeof_char; lia). apply H1. lia. }
  sep_apply H2. entailer!.
Qed.

Lemma merge_adj_u2 : forall p q r r' a b n (l1 l2 : list Z), q = p + a -> r = q + b -> r' = r -> 0 <= a -> 0 <= b ->
  CharArray.full q b l2 ** (CharArray.undef_full r n ** CharArray.full p a l1)
  |-- CharArray.full p (a + b) (l1 ++ l2) ** CharArray.undef_full r' n.
Proof.
  intros p q r r' a b n l1 l2 Hq Hr Hr' Ha Hb. subst r'.
  pose proof (CharArray.full_merge_to_full p a (a + b) l1 l2) as H1.
  replace (a + b - a) with b in H1 by lia.
  assert (H2 : CharArray.full p a l1 ** CharArray.full q b l2 |-- CharArray.full p (a + b) (l1 ++ l2)).
  { replace q with (p + a * sizeof(CHAR)) by (rewrite sizeof_char; lia). apply H1. lia. }
  sep_apply H2. entailer!.
Qed.

Hint Resolve ok4_unp ok4_srl64 : ok4db.

Lemma vgen_concat4 : forall (f g0 g1 g2 g3 : Z -> Z),
  (forall k, 0 <= k < 32 -> g0 k = f k) -> (forall k, 0 <= k < 32 -> g1 k = f (32 + k)) ->
  (forall k, 0 <= k < 32 -> g2 k = f (64 + k)) -> (forall k, 0 <= k < 32 -> g3 k = f (96 + k)) ->
  vgen g0 32 ++ vgen g1 32 ++ vgen g2 32 ++ vgen g3 32 = vgen f 128.
Proof.
  intros f g0 g1 g2 g3 H0 H1 H2 H3.
  assert (E1 : vgen f 128 = vgen f 32 ++ vgen (fun i => f (32 + i)) 96) by exact (vgen_app f 32 96 ltac:(lia) ltac:(lia)).
  assert (E2 : vgen (fun i => f (32 + i)) 96 = vgen (fun i => f (32 + i)) 32 ++ vgen (fun i => f (32 + (32 + i))) 64)
    by exact (vgen_app (fun i => f (32 + i)) 32 64 ltac:(lia) ltac:(lia)).
  assert (E3 : vgen (fun i => f (32 + (32 + i))) 64 = vgen (fun i => f (32 + (32 + i))) 32 ++ vgen (fun i => f (32 + (32 + (32 + i)))) 32)
    by exact (vgen_app (fun i => f (32 + (32 + i))) 32 32 ltac:(lia) ltac:(lia)).
  rewrite E1, E2, E3.
  f_equal; [apply vgen_ext; intros; apply H0; lia|].
  f_equal; [apply vgen_ext; intros; rewrite H1 by lia; reflexivity|].
  f_equal; [apply vgen_ext; intros; rewrite H2 by lia; f_equal; lia|].
  apply vgen_ext; intros; rewrite H3 by lia; f_equal; lia.
Qed.

Lemma sbyte0 : forall V, signed_last_nbits (avx_cvtsi128_si32 V) 8 = avx_byte_s V 0.
Proof.
  intros V. unfold avx_cvtsi128_si32, avx_byte_s, wbyte, s8of, signed_last_nbits, s32of.
  replace (0 / 4) with 0 by reflexivity. replace (0 mod 4) with 0 by reflexivity.
  generalize (Znth 0 V 0) as w. intros w.
  replace (256 ^ 0) with 1 by reflexivity. rewrite Z.div_1_r.
  assert (E : ((w + 2147483648) mod 4294967296 - 2147483648) mod 2 ^ 8 = w mod 256).
  { change (2 ^ 8) with 256.
    pose proof (Z.div_mod (w + 2147483648) 4294967296 ltac:(lia)) as D.
    set (q := (w + 2147483648) / 4294967296) in *. set (r := (w + 2147483648) mod 4294967296) in *.
    replace (r - 2147483648) with (w + (- (16777216 * q)) * 256) by lia.
    rewrite Z.mod_add by lia. reflexivity. }
  rewrite E. change (2 ^ (8 - 1)) with 128. change (2 ^ 8) with 256.
  pose proof (Z.mod_pos_bound w 256 ltac:(lia)) as B.
  match goal with |- context[if ?c then _ else _] => destruct c as [Hc|Hc] end.
  - replace ((w mod 256 + 128) mod 256) with (w mod 256 + 128) by (symmetry; apply Z.mod_small; lia). lia.
  - replace (w mod 256 + 128) with ((w mod 256 - 128) + 1 * 256) by lia. rewrite Z.mod_add by lia.
    rewrite (Z.mod_small (w mod 256 - 128) 256) by lia. lia.
Qed.

Lemma b8s_out_snoc : forall lo hi b L K, 0 <= K ->
  b8s_out lo hi b L (K + 1) = b8s_out lo hi b L K ++ (b8s_el lo hi b L K :: nil).
Proof.
  intros. unfold b8s_out. rewrite vgen_app by lia. f_equal.
  unfold vgen. simpl. rewrite Z.add_0_r. reflexivity.
Qed.
