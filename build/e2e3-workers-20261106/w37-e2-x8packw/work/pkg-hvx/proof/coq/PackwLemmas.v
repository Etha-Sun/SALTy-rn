(* Lemmas about the RVV intrinsic list models used by the x8c8 packer (VLEN-independent where possible). *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From VektoRvv Require Import RvvModel RvvArray.
From PackwRef Require Import PackwRef PackwK.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

(* byte range of a UCharArray *)
Lemma uc_rec_range : forall (l : list Z) x lo hi,
  store_array_rec StoreUCharAsElement.storeA x lo hi l |-- “ Forall (fun v => 0 <= v < 256) l ”.
Proof.
  induction l; intros; simpl store_array_rec.
  - entailer!; try constructor.
  - unfold StoreUCharAsElement.storeA at 1.
    prop_apply store_uchar_range. prop_apply (IHl x (lo + 1) hi).
    entailer!. constructor; [ unfold Byte.max_unsigned in *; simpl in *; lia | assumption ].
Qed.

Lemma uc_full_facts : forall x n (l : list Z),
  UCharArray.full x n l |-- “ Forall (fun v => 0 <= v < 256) l /\ Zlength l = n ”.
Proof.
  intros. eapply derivable1_trans.
  - apply _derivable1_andp_intros; [ unfold UCharArray.full, store_array; apply uc_rec_range | apply UCharArray.full_Zlength ].
  - unfold derivable1, andp, coq_prop. intros. tauto.
Qed.

Lemma Zlength_vsseg_8 : forall N A vl, 0 <= vl -> Zlength (rv_vsseg_list 8 N vl A) = 8 * vl.
Proof. intros. unfold rv_vsseg_list, vgen. rewrite Zlength_correct, length_map, Zseq_length. lia. Qed.

Lemma elem11 : forall (L : list Z) p, rv_mem_elemC 1 1 L p = Znth p L 0 mod 256.
Proof.
  intros. unfold rv_mem_elemC, rv_mem_byteC, rv_le_bytes, u8.
  change (Z.to_nat 1) with 1%nat. unfold Zseq. simpl.
  rewrite !Z.add_0_r, !Z.div_1_r, !Z.mod_1_r, Z.shiftr_0_r. lia.
Qed.

(* one row of the K tile: the segment load followed by the strided segment store is the identity on the row bytes;
   N = number of lanes of one field (VLEN / 8) *)
Lemma row_vsseg : forall (N : Z) (X T : list Z) k vl,
  Forall (fun v => 0 <= v < 256) X -> 0 <= vl <= N -> 0 <= k -> k + 8 * vl <= Zlength X ->
  rv_vsseg_list 8 N vl (rv_strided_tupleG 1 1 8 N vl k 8 X T) = sublist k (k + 8 * vl) X.
Proof.
  intros N X T k vl HX Hvl Hk Hlen.
  apply (proj2 (list_eq_ext _ _ 0)).
  rewrite Zlength_vsseg_8 by lia. rewrite Zlength_sublist by lia.
  split; [ lia | ].
  intros i Hi.
  rewrite rv_vsseg_lane by lia.
  rewrite Znth_sublist by lia.
  unfold rv_strided_tupleG.
  assert (Hdm := Z.div_mod i 8 ltac:(lia)).
  assert (Hm := Z.mod_pos_bound i 8 ltac:(lia)).
  assert (Hq : 0 <= i / 8 < vl) by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]).
  assert (HN : 0 < N) by lia.
  set (idx := (i mod 8) * N + i / 8).
  assert (Hidx : 0 <= idx < 8 * N) by (unfold idx; nia).
  assert (Hm16 : idx mod N = i / 8) by (unfold idx; rewrite Z.add_comm, Z.mod_add by lia; apply Z.mod_small; lia).
  assert (Hd16 : idx / N = i mod 8) by (unfold idx; rewrite Z.add_comm, Z.div_add by lia; rewrite (Z.div_small (i / 8)) by lia; lia).
  rewrite Znth_vgen by lia.
  rewrite Hm16, Hd16.
  assert (Hlt : (i / 8 <? vl) = true) by (apply Z.ltb_lt; lia).
  rewrite Hlt.
  rewrite elem11.
  replace (k + i / 8 * 8 + 1 * (i mod 8)) with (i + k) by lia.
  assert (Hb : 0 <= Znth (i + k) X 0 < 256).
  { rewrite Forall_forall in HX. apply HX. unfold Znth. apply nth_In.
    apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. rewrite <- Zlength_correct. lia. }
  rewrite (Z.mod_small (Znth (i + k) X 0) 256) by lia. lia.
Qed.

Lemma Znth_zgen : forall (f : Z -> Z) n i d, 0 <= i < n -> Znth i (zgen n f) d = f i.
Proof.
  intros. unfold zgen, Znth.
  assert (Hl : (Z.to_nat i < length (map (fun k => f (Z.of_nat k)) (seq 0 (Z.to_nat n))))%nat)
    by (rewrite length_map, length_seq; lia).
  rewrite (nth_indep _ d (f (Z.of_nat 0)) Hl).
  rewrite (map_nth (fun k => f (Z.of_nat k)) (seq 0 (Z.to_nat n)) 0%nat (Z.to_nat i)).
  rewrite seq_nth by lia. simpl. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma Zlength_zgen : forall f n, 0 <= n -> Zlength (zgen n f) = n.
Proof. intros. apply zgen_length. assumption. Qed.

Lemma Znth_zeros : forall n i, 0 <= i < n -> Znth i (zeros n) 0 = 0.
Proof. intros. unfold zeros. apply Znth_zgen. assumption. Qed.

Lemma Zlength_zeros : forall n, 0 <= n -> Zlength (zeros n) = n.
Proof. intros. unfold zeros. apply zgen_length. assumption. Qed.

(* the zero-filled remainder row: vmv (vl 8) + vle8 tail-undisturbed (vl r) + vse8 (vl 8) *)
Lemma tail_row_vse : forall (X T : list Z) off n r,
  1 <= r <= 7 -> 0 <= off -> off + r <= n -> Zlength X = n -> 0 <= Zlength T ->
  rv_vse_u8_list 8 (rv_vle_u8_tu_list r (rv_vmv_v_x_u8_list 8 0 ++ T) (sublist off n X)) =
  tail_row r (sublist off (off + r) X).
Proof.
  intros X T off n r Hr Ho Hon HX HT.
  assert (HM : Zlength (rv_vmv_v_x_u8_list 8 0 ++ T) = 8 + Zlength T).
  { rewrite Zlength_app. unfold rv_vmv_v_x_u8_list, vgen. rewrite Zlength_correct, length_map, Zseq_length. rewrite Zlength_correct. lia. }
  apply (proj2 (list_eq_ext _ _ 0)).
  assert (HL1 : Zlength (rv_vse_u8_list 8 (rv_vle_u8_tu_list r (rv_vmv_v_x_u8_list 8 0 ++ T) (sublist off n X))) = 8).
  { unfold rv_vse_u8_list, vgen. rewrite Zlength_correct, length_map, Zseq_length. lia. }
  assert (HL2 : Zlength (tail_row r (sublist off (off + r) X)) = 8).
  { unfold tail_row. rewrite Zlength_app, Zlength_sublist by lia. rewrite Zlength_zeros by lia. lia. }
  rewrite HL1, HL2. split; [ reflexivity | ].
  intros j Hj.
  unfold rv_vse_u8_list. rewrite Znth_vgen by lia.
  unfold rv_vle_u8_tu_list. rewrite Znth_vgen by lia.
  unfold tail_row.
  destruct (Z_lt_ge_dec j r) as [Hjr | Hjr].
  - assert (Hb : (j <? r) = true) by (apply Z.ltb_lt; lia). rewrite Hb.
    rewrite (app_Znth1 0 (sublist off (off + r) X) (zeros (8 - r)) j) by (rewrite Zlength_sublist by lia; lia).
    rewrite !Znth_sublist by lia. reflexivity.
  - assert (Hb : (j <? r) = false) by (apply Z.ltb_ge; lia). rewrite Hb.
    rewrite (app_Znth2 0 (sublist off (off + r) X) (zeros (8 - r)) j) by (rewrite Zlength_sublist by lia; lia).
    rewrite Zlength_sublist by lia.
    rewrite Znth_zeros by lia.
    rewrite (app_Znth1 0 (rv_vmv_v_x_u8_list 8 0) T j) by (unfold rv_vmv_v_x_u8_list, vgen; rewrite Zlength_correct, length_map, Zseq_length; lia).
    unfold rv_vmv_v_x_u8_list. rewrite Znth_vgen by lia. unfold u8. reflexivity.
Qed.

Lemma Zlength_bytes_of_words : forall W, Zlength (bytes_of_words W) = 4 * Zlength W.
Proof. intros. unfold bytes_of_words. apply Zlength_rv_vreinterpret_u32_u8. Qed.

Lemma rv_bytes_of_u32_nth : forall w t, 0 <= t < 4 -> Znth t (rv_bytes_of_u32 w) 0 = word_byte w t.
Proof.
  intros. unfold word_byte.
  assert (t = 0 \/ t = 1 \/ t = 2 \/ t = 3) by lia.
  destruct H0 as [-> | [-> | [-> | ->]]].
  - replace (2 ^ (8 * 0)) with 1 by reflexivity. rewrite Z.div_1_r. reflexivity.
  - replace (2 ^ (8 * 1)) with 256 by reflexivity. reflexivity.
  - replace (2 ^ (8 * 2)) with 65536 by reflexivity. reflexivity.
  - replace (2 ^ (8 * 3)) with 16777216 by reflexivity. reflexivity.
Qed.

Lemma Zlength_rv_bytes_of_u32 : forall w, Zlength (rv_bytes_of_u32 w) = 4.
Proof. intros. reflexivity. Qed.

Lemma bw_nth : forall (W : list Z) i t, 0 <= i < Zlength W -> 0 <= t < 4 ->
  Znth (4 * i + t) (bytes_of_words W) 0 = word_byte (Znth i W 0) t.
Proof.
  induction W as [|w W IH]; intros i t Hi Ht.
  - rewrite Zlength_nil in Hi. lia.
  - unfold bytes_of_words, rv_vreinterpret_u32_u8 in *.
    change (flat_map rv_bytes_of_u32 (w :: W)) with (rv_bytes_of_u32 w ++ flat_map rv_bytes_of_u32 W).
    rewrite Zlength_cons in Hi.
    destruct (Z_lt_ge_dec i 1) as [H0 | H1].
    + assert (i = 0) by lia. subst i.
      rewrite app_Znth1 by (rewrite Zlength_rv_bytes_of_u32; lia).
      replace (4 * 0 + t) with t by lia. rewrite rv_bytes_of_u32_nth by lia.
      reflexivity.
    + rewrite app_Znth2 by (rewrite Zlength_rv_bytes_of_u32; lia).
      rewrite Zlength_rv_bytes_of_u32.
      replace (4 * i + t - 4) with (4 * (i - 1) + t) by lia.
      rewrite (IH (i - 1) t) by lia.
      unfold Znth. replace (Z.to_nat i) with (S (Z.to_nat (i - 1))) by lia. reflexivity.
Qed.

Lemma bw_nth_j : forall (W : list Z) j, 0 <= j < 4 * Zlength W ->
  Znth j (bytes_of_words W) 0 = word_byte (Znth (j / 4) W 0) (j mod 4).
Proof.
  intros W j Hj.
  assert (Hj4 : j = 4 * (j / 4) + j mod 4) by (apply Z.div_mod; lia).
  assert (Hm := Z.mod_pos_bound j 4 ltac:(lia)).
  assert (Hq : 0 <= j / 4 < Zlength W) by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]).
  pose proof (bw_nth W (j / 4) (j mod 4) Hq ltac:(lia)) as H.
  rewrite <- Hj4 in H. exact H.
Qed.

(* copy_bias: vle32 (vl n) + whole-register reinterpret + vse8 (vl 4 n) writes the bytes of the n words *)
Lemma bias_vse : forall (W T : list Z) off nn n,
  1 <= n <= 8 -> 0 <= off -> off + n <= nn -> Zlength W = nn -> 0 <= Zlength T ->
  rv_vse_u8_list (n * 4) (rv_vreinterpret_u32_u8 (rv_vle_u32_list n (sublist off nn W) ++ T)) =
  bytes_of_words (sublist off (off + n) W).
Proof.
  intros W T off nn n Hn Ho Hon HW HT.
  apply (proj2 (list_eq_ext _ _ 0)).
  assert (HA : Zlength (rv_vle_u32_list n (sublist off nn W)) = n).
  { unfold rv_vle_u32_list, vgen. rewrite Zlength_correct, length_map, Zseq_length. lia. }
  assert (HL1 : Zlength (rv_vse_u8_list (n * 4) (rv_vreinterpret_u32_u8 (rv_vle_u32_list n (sublist off nn W) ++ T))) = n * 4).
  { unfold rv_vse_u8_list, vgen. rewrite Zlength_correct, length_map, Zseq_length. lia. }
  assert (HL2 : Zlength (bytes_of_words (sublist off (off + n) W)) = n * 4).
  { rewrite Zlength_bytes_of_words, Zlength_sublist by lia. lia. }
  rewrite HL1, HL2. split; [ reflexivity | ].
  intros j Hj.
  unfold rv_vse_u8_list. rewrite Znth_vgen by lia.
  change (rv_vreinterpret_u32_u8 (rv_vle_u32_list n (sublist off nn W) ++ T)) with (bytes_of_words (rv_vle_u32_list n (sublist off nn W) ++ T)).
  assert (Hq : 0 <= j / 4 < n) by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]).
  rewrite bw_nth_j by (rewrite Zlength_app; lia).
  rewrite bw_nth_j by (rewrite Zlength_sublist by lia; lia).
  rewrite app_Znth1 by lia.
  unfold rv_vle_u32_list. rewrite Znth_vgen by lia.
  rewrite !Znth_sublist by lia. reflexivity.
Qed.

(* length of a UIntArray *)
Lemma uint_full_facts : forall x n (l : list Z), UIntArray.full x n l |-- “ Zlength l = n ”.
Proof. intros. apply UIntArray.full_Zlength. Qed.
