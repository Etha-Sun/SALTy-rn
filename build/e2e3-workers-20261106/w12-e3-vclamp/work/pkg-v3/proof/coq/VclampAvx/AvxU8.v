(* u8 counterparts of the AVX2 vclamp byte-lane algebra (AvxLemmas.v / AvxTail.v): unsigned max/min pipelines
   (max first, then min, on every path), unsigned byte registers, UCharArray helpers, b8u_out extensions. *)
From Coq Require Import ZArith List Lia Bool String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic IntLib.
Import Snaive_C_Rules64.
Require Import VclampSpec.VclampSpec.
Require Import VclampAvx.AvxModel.
Require Import VclampAvx.AvxLemmas.
Require Import VclampAvx.AvxTail.
Local Open Scope string_scope.
Local Open Scope sac.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Import ListNotations.

(* ---- element ranges of an unsigned char array ---- *)
Lemma UCharArray_seg_range_pure : forall (l : list Z) x lo hi,
  UCharArray.seg x lo hi l |-- “ Forall (fun v => 0 <= v <= 255) l ”.
Proof.
  induction l; intros; unfold UCharArray.seg; simpl.
  - entailer!.
  - unfold StoreUCharAsElement.storeA.
    prop_apply (store_uchar_range (x + lo * 1) a). Intros.
    pose proof (IHl x (lo + 1) hi) as IH. unfold UCharArray.seg in IH.
    prop_apply IH. Intros.
    entailer!.
Qed.

Lemma UCharArray_full_range_pure : forall (l : list Z) x n,
  UCharArray.full x n l |-- “ Forall (fun v => 0 <= v <= 255) l ”.
Proof.
  intros. sep_apply (UCharArray.full_to_seg x n l). apply UCharArray_seg_range_pure.
Qed.

Lemma Znth_uchar_range : forall (l : list Z) i, Forall (fun v => 0 <= v <= 255) l -> 0 <= Znth i l 0 <= 255.
Proof.
  intros. unfold Znth.
  destruct (Nat.lt_ge_cases (Z.to_nat i) (List.length l)) as [Hl|Hl].
  - rewrite Forall_forall in H. apply H. apply nth_In. exact Hl.
  - rewrite nth_overflow by exact Hl. lia.
Qed.

(* ---- index normalisation ---- *)
Lemma idxSu : forall x y, Z.quot (x - y) sizeof(UCHAR) = x - y.
Proof. intros. rewrite sizeof_uchar. apply Z.quot_1_r. Qed.

Lemma idxQu : forall x y q, x = y + q * sizeof(UCHAR) -> Z.quot (x - y) sizeof(UCHAR) = q.
Proof. intros. rewrite sizeof_uchar in *. rewrite Z.quot_1_r. lia. Qed.

(* ---- output merges ---- *)
Lemma merge2u : forall output_pre output K b (l1 l2 : list Z), 0 <= K -> 0 <= b ->
  output = output_pre + K * sizeof(UCHAR) ->
  UCharArray.full output b l2 ** UCharArray.full output_pre K l1
  |-- UCharArray.full output_pre (K + b) (l1 ++ l2).
Proof.
  intros output_pre output K b l1 l2 HK Hb Ho.
  pose proof (UCharArray.full_merge_to_full output_pre K (K + b) l1 l2) as H1.
  replace (K + b - K) with b in H1 by lia.
  replace output with (output_pre + K * sizeof(UCHAR)) by lia.
  rewrite (logic_equiv_sepcon_comm (UCharArray.full (output_pre + K * sizeof(UCHAR)) b l2) (UCharArray.full output_pre K l1)).
  apply H1. lia.
Qed.

Lemma merge_outu : forall output_pre output K a b (l1 l2 : list Z), 0 <= K -> 0 <= a -> 0 <= b ->
  output = output_pre + K * sizeof(UCHAR) ->
  UCharArray.full output_pre (K + a) l1 ** UCharArray.full (output + a * sizeof(UCHAR)) b l2
  |-- UCharArray.full output_pre (K + a + b) (l1 ++ l2).
Proof.
  intros output_pre output K a b l1 l2 HK Ha Hb Ho.
  pose proof (UCharArray.full_merge_to_full output_pre (K + a) (K + a + b) l1 l2) as H1.
  replace (K + a + b - (K + a)) with b in H1 by lia.
  replace (output + a * sizeof(UCHAR)) with (output_pre + (K + a) * sizeof(UCHAR)) by (rewrite Ho, sizeof_uchar; lia).
  apply H1. lia.
Qed.

Lemma merge_adj_uu : forall p q r r' a b n (l1 l2 : list Z), q = p + a -> r = q + b -> r' = r -> 0 <= a -> 0 <= b ->
  UCharArray.full q b l2 ** (UCharArray.undef_full r n ** UCharArray.full p a l1)
  |-- UCharArray.undef_full r' n ** UCharArray.full p (a + b) (l1 ++ l2).
Proof.
  intros p q r r' a b n l1 l2 Hq Hr Hr' Ha Hb. subst r'.
  pose proof (UCharArray.full_merge_to_full p a (a + b) l1 l2) as H1.
  replace (a + b - a) with b in H1 by lia.
  assert (H2 : UCharArray.full p a l1 ** UCharArray.full q b l2 |-- UCharArray.full p (a + b) (l1 ++ l2)).
  { replace q with (p + a * sizeof(UCHAR)) by (rewrite sizeof_uchar; lia). apply H1. lia. }
  sep_apply H2. entailer!.
Qed.

Lemma merge_adj_uu2 : forall p q r r' a b n (l1 l2 : list Z), q = p + a -> r = q + b -> r' = r -> 0 <= a -> 0 <= b ->
  UCharArray.full q b l2 ** (UCharArray.undef_full r n ** UCharArray.full p a l1)
  |-- UCharArray.full p (a + b) (l1 ++ l2) ** UCharArray.undef_full r' n.
Proof.
  intros p q r r' a b n l1 l2 Hq Hr Hr' Ha Hb. subst r'.
  pose proof (UCharArray.full_merge_to_full p a (a + b) l1 l2) as H1.
  replace (a + b - a) with b in H1 by lia.
  assert (H2 : UCharArray.full p a l1 ** UCharArray.full q b l2 |-- UCharArray.full p (a + b) (l1 ++ l2)).
  { replace q with (p + a * sizeof(UCHAR)) by (rewrite sizeof_uchar; lia). apply H1. lia. }
  sep_apply H2. entailer!.
Qed.

(* ---- b8u_out (clampMM everywhere) ---- *)
Lemma b8u_out_step : forall lo hi b L K n, 0 <= K -> 0 <= n ->
  b8u_out lo hi b L (K + n) = b8u_out lo hi b L K ++ vgen (fun i => clampMM (Znth (K + i) L 0) lo hi) n.
Proof.
  intros. unfold b8u_out. rewrite vgen_app by lia. reflexivity.
Qed.

Lemma b8u_el_MM : forall lo hi b L i, b8u_el lo hi b L i = clampMM (Znth i L 0) lo hi.
Proof. intros. reflexivity. Qed.

Lemma b8u_out_zero : forall lo hi b L, b8u_out lo hi b L 0 = nil.
Proof. intros. reflexivity. Qed.

Lemma b8u_out_snoc : forall lo hi b L K, 0 <= K ->
  b8u_out lo hi b L (K + 1) = b8u_out lo hi b L K ++ (b8u_el lo hi b L K :: nil).
Proof.
  intros. unfold b8u_out. rewrite vgen_app by lia. f_equal.
  unfold vgen. simpl. rewrite Z.add_0_r. reflexivity.
Qed.

(* ---- the clamp pipelines (unsigned, max then min) ---- *)
Section Clamp_u.
Variables (T : list Z) (lo hi i : Z).
Hypothesis HT : forall j, 0 <= Znth j T 0 <= 255.
Hypothesis Hlo : 0 <= lo <= 255.
Hypothesis Hhi : 0 <= hi <= 255.

Ltac uid := first [ lia | match goal with |- 0 <= Znth ?j _ 0 < 256 => pose proof (HT j); lia end ].

Lemma byte_clampMM256_u : forall k, 0 <= k < 32 ->
  avx_byte_u (avx_min_epu8 (avx_max_epu8 (avx_loadu_i256 T i) (avx_set1_epi8 lo)) (avx_set1_epi8 hi)) k
  = clampMM (Znth (i + k) T 0) lo hi.
Proof.
  intros k Hk. rewrite byte_min_u by (rewrite Zlength_max_u, Zlength_loadu256; lia).
  rewrite byte_max_u by (rewrite Zlength_loadu256; lia).
  rewrite byte_loadu256_u, byte_set1_u, byte_set1_u by lia.
  rewrite !u8of_id by uid. unfold clampMM. reflexivity.
Qed.

Lemma byte_clampMM128_u : forall k, 0 <= k < 16 ->
  avx_byte_u (avx_min_epu8 (avx_max_epu8 (avx_loadu_i128 T i) (avx_cast256_128 (avx_set1_epi8 lo))) (avx_cast256_128 (avx_set1_epi8 hi))) k
  = clampMM (Znth (i + k) T 0) lo hi.
Proof.
  intros k Hk. rewrite byte_min_u by (rewrite Zlength_max_u, Zlength_loadu128; lia).
  rewrite byte_max_u by (rewrite Zlength_loadu128; lia).
  rewrite byte_loadu128_u, byte_cast_u, byte_cast_u, byte_set1_u, byte_set1_u by lia.
  rewrite !u8of_id by uid. unfold clampMM. reflexivity.
Qed.

Lemma store_clampMM256_u : forall n, 0 <= n <= 32 ->
  avx_store_bytes_u (avx_min_epu8 (avx_max_epu8 (avx_loadu_i256 T i) (avx_set1_epi8 lo)) (avx_set1_epi8 hi)) n
  = vgen (fun k => clampMM (Znth (i + k) T 0) lo hi) n.
Proof. intros. unfold avx_store_bytes_u. apply vgen_ext. intros k Hk. apply byte_clampMM256_u. lia. Qed.

Lemma store_clampMM128_u : forall n, 0 <= n <= 16 ->
  avx_store_bytes_u (avx_min_epu8 (avx_max_epu8 (avx_loadu_i128 T i) (avx_cast256_128 (avx_set1_epi8 lo))) (avx_cast256_128 (avx_set1_epi8 hi))) n
  = vgen (fun k => clampMM (Znth (i + k) T 0) lo hi) n.
Proof. intros. unfold avx_store_bytes_u. apply vgen_ext. intros k Hk. apply byte_clampMM128_u. lia. Qed.
End Clamp_u.

(* ---- word registers (unsigned view) ---- *)
Lemma byte_unp_u : forall V k, 0 <= k < 8 ->
  avx_byte_u (avx_unpackhi_epi64 V V) k = avx_byte_u V (k + 8).
Proof.
  intros V k Hk. unfold avx_byte_u, avx_unpackhi_epi64.
  pose proof (d4_01 k Hk) as Hq.
  rewrite Znth_vgen by lia.
  replace (k + 8) with (k + 4 * 2) by lia. rewrite (proj1 (d4_shift k 2)), (proj2 (d4_shift k 2)).
  replace (k / 4 <? 2) with true by (symmetry; apply Z.ltb_lt; lia).
  f_equal. f_equal. f_equal. lia.
Qed.

Lemma byte_srl64_u : forall V k, ok4 V -> 0 <= k < 4 ->
  avx_byte_u (avx_srli_epi64 V 32) k = avx_byte_u V (k + 4).
Proof.
  intros V k [HL H] Hk. unfold avx_byte_u, avx_srli_epi64. rewrite HL.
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

Lemma byte_srl32_u : forall V k, ok4 V -> 0 <= k < 2 ->
  avx_byte_u (avx_srli_epi32 V 16) k = avx_byte_u V (k + 2).
Proof.
  intros V k [HL H] Hk. unfold avx_byte_u, avx_srli_epi32. rewrite HL.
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

Lemma le32_bytes_u : forall V n, ok4 V -> 0 <= n <= 4 ->
  le_bytes_u (unsigned_last_nbits (avx_cvtsi128_si32 V) 32) n = vgen (fun k => avx_byte_u V k) n.
Proof.
  intros V n [HL H] Hn. unfold avx_cvtsi128_si32. pose proof (H 0 ltac:(lia)) as H0.
  rewrite u32_s32of by lia. unfold le_bytes_u. apply vgen_ext. intros k Hk.
  unfold avx_byte_u. destruct (d4_small k ltac:(lia)) as [E1 E2]; rewrite E1, E2.
  unfold wbyte, u8of. rewrite Zmod_mod. reflexivity.
Qed.

Lemma le16_bytes_u : forall V n, ok4 V -> 0 <= n <= 2 ->
  le_bytes_u (unsigned_last_nbits (avx_cvtsi128_si32 V) 16) n = vgen (fun k => avx_byte_u V k) n.
Proof.
  intros V n [HL H] Hn. unfold avx_cvtsi128_si32. pose proof (H 0 ltac:(lia)) as H0.
  rewrite u16_s32of by lia. unfold le_bytes_u. apply vgen_ext. intros k Hk.
  unfold avx_byte_u. destruct (d4_small k ltac:(lia)) as [E1 E2]; rewrite E1, E2.
  unfold wbyte, u8of.
  assert (Hk' : k = 0 \/ k = 1) by lia.
  pose proof (Z.rem_mul_r (Znth 0 V 0) 256 256 ltac:(lia) ltac:(lia)) as M.
  destruct Hk' as [Hk'|Hk']; subst k.
  - rewrite !Z.pow_0_r, !Z.div_1_r. rewrite Zmod_mod.
    change 65536 with (256 * 256). rewrite mod_mod_div by lia. reflexivity.
  - rewrite !Z.pow_1_r. change 65536 with (256 * 256). rewrite M.
    replace ((Znth 0 V 0 mod 256 + 256 * (Znth 0 V 0 / 256 mod 256)) / 256) with (Znth 0 V 0 / 256 mod 256).
    + rewrite Zmod_mod. reflexivity.
    + pose proof (Z.mod_pos_bound (Znth 0 V 0) 256 ltac:(lia)).
      pose proof (Z.mod_pos_bound (Znth 0 V 0 / 256) 256 ltac:(lia)).
      rewrite (Z.mul_comm 256 (Znth 0 V 0 / 256 mod 256)).
      rewrite (Z.div_add (Znth 0 V 0 mod 256) (Znth 0 V 0 / 256 mod 256) 256 ltac:(lia)).
      rewrite (Z.div_small (Znth 0 V 0 mod 256) 256 ltac:(lia)). lia.
Qed.

Lemma ok4_maxu : forall X Y, Zlength X = 4 -> ok4 (avx_max_epu8 X Y).
Proof. intros. unfold avx_max_epu8. rewrite H. apply ok4_vgen. intros. unfold w_map2_u. apply w_of_bytes_range. Qed.

Lemma ok4_minu : forall X Y, Zlength X = 4 -> ok4 (avx_min_epu8 X Y).
Proof. intros. unfold avx_min_epu8. rewrite H. apply ok4_vgen. intros. unfold w_map2_u. apply w_of_bytes_range. Qed.

Lemma ok4_clamp128_u : forall T i lo hi,
  ok4 (avx_min_epu8 (avx_max_epu8 (avx_loadu_i128 T i) (avx_cast256_128 (avx_set1_epi8 lo))) (avx_cast256_128 (avx_set1_epi8 hi))).
Proof. intros. apply ok4_minu. rewrite Zlength_max_u. apply Zlength_loadu128. Qed.

Hint Resolve ok4_clamp128_u : ok4db.

Lemma ubyte0 : forall V, unsigned_last_nbits (avx_cvtsi128_si32 V) 8 = avx_byte_u V 0.
Proof.
  intros V. unfold avx_cvtsi128_si32, avx_byte_u, wbyte, u8of, unsigned_last_nbits, s32of.
  replace (0 / 4) with 0 by reflexivity. replace (0 mod 4) with 0 by reflexivity.
  generalize (Znth 0 V 0) as w. intros w.
  replace (256 ^ 0) with 1 by reflexivity. rewrite Z.div_1_r.
  change (2 ^ 8) with 256.
  pose proof (Z.div_mod (w + 2147483648) 4294967296 ltac:(lia)) as D.
  set (q := (w + 2147483648) / 4294967296) in *. set (r := (w + 2147483648) mod 4294967296) in *.
  replace (r - 2147483648) with (w + (- (16777216 * q)) * 256) by lia.
  rewrite Z.mod_add by lia. rewrite Zmod_mod. reflexivity.
Qed.

Ltac bchain_u HL lo hi :=
  repeat first
   [ rewrite byte_srl32_u by first [lia | eauto with ok4db]
   | rewrite byte_srl64_u by first [lia | eauto with ok4db]
   | rewrite byte_unp_u by lia
   | rewrite (byte_clampMM128_u _ lo hi _ HL ltac:(lia) ltac:(lia)) by lia ].
