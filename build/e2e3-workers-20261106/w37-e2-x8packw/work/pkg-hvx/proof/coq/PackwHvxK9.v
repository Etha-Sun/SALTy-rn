(* HVX K helper, part 9: the remainder rows (k = 1..7 bytes, zero padded to 8) and the whole remainder step. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From CommonLib Require Import CommonLib CommonLibV170.
From VektoRvv Require Import RvvModel RvvArray.
From HvxLib Require Import HvxModel HvxMem HvxExt PackwHvxNet.
From PackwRef Require Import PackwRef PackwK PackwLemmas PackwTile PackwHvxB PackwHvxK PackwHvxK2 PackwHvxK3 PackwHvxK4 PackwHvxK5 PackwHvxK7 PackwHvxK8.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import ListNotations.
Import Snaive_C_Rules64.
Local Open Scope sac.

Lemma le_word_digit_hi : forall (T : list Z) i n t, 0 <= n -> n <= t -> (le_word T i n / 256 ^ t) mod 256 = 0.
Proof.
  intros T i n t Hn Ht.
  pose proof (le_word_range T i n Hn) as [H0 H1].
  assert (Hp : 256 ^ n <= 256 ^ t) by (apply Z.pow_le_mono_r; lia).
  assert (Hq : le_word T i n / 256 ^ t = 0).
  { apply Z.div_small. split; [ exact H0 | lia ]. }
  rewrite Hq. reflexivity.
Qed.

Lemma vstu8_le_k : forall T i v n, bytes_ok T -> 0 <= i -> 1 <= n <= 8 -> i + n <= Zlength T -> v = le_word T i n ->
  hvx_vstu_bytes 8 (hvx_loW (hvx_vshuffW (hvx_vsplat (signed_last_nbits (Z.shiftr v 32) 32)) (hvx_vsplat (signed_last_nbits v 32)) 4)) = tail_row n (sublist i (i + n) T).
Proof.
  intros T i v n HT Hi Hn Hl Hv.
  assert (Hv0 : 0 <= v) by (rewrite Hv; apply le_word_range; lia).
  pose proof (Zlength_hvx_vsplat (signed_last_nbits (Z.shiftr v 32) 32)) as Lh.
  pose proof (Zlength_hvx_vsplat (signed_last_nbits v 32)) as Ll.
  assert (LV : Zlength (hvx_loW (hvx_vshuffW (hvx_vsplat (signed_last_nbits (Z.shiftr v 32) 32)) (hvx_vsplat (signed_last_nbits v 32)) 4)) = 128)
    by (apply Zlength_loW_vshuffW; assumption).
  assert (LS : Zlength (sublist i (i + n) T) = n) by (rewrite Zlength_sublist by lia; lia).
  assert (LZ : Zlength (zeros (8 - n)) = 8 - n) by (apply Zlength_zeros; lia).
  apply list_ext_Znth.
  - unfold hvx_vstu_bytes. rewrite (Zlength_sublist 0 8 _ ltac:(split; [ lia | rewrite LV; lia ])).
    unfold tail_row. rewrite Zlength_app, LS, LZ. lia.
  - intros k Hk. unfold hvx_vstu_bytes in Hk. unfold hvx_vstu_bytes.
    rewrite (Zlength_sublist 0 8 _ ltac:(split; [ lia | rewrite LV; lia ])) in Hk.
    rewrite Znth_sublist by lia.
    rewrite (loW_vshuffW _ _ _ Lh Ll). rewrite vshuff4_fst by lia.
    unfold hvx_vsplat.
    unfold tail_row.
    assert (LS' : Z.of_nat (length (sublist i (i + n) T)) = n) by (rewrite <- Zlength_correct; exact LS).
    assert (K' : Z.of_nat (Z.to_nat k) = k) by (apply Z2Nat.id; lia).
    assert (Hdig : Znth k (sublist i (i + n) T ++ zeros (8 - n)) 0 = (v / 256 ^ k) mod 256).
    { destruct (Z.lt_ge_cases k n) as [Hkn | Hkn].
      - unfold Znth. rewrite app_nth1 by lia.
        change (nth (Z.to_nat k) (sublist i (i + n) T) 0) with (Znth k (sublist i (i + n) T) 0).
        rewrite Znth_sublist by lia. rewrite Hv. rewrite le_word_digit by lia.
        pose proof (bytes_znth T (i + k) HT). replace (k + i) with (i + k) by lia. symmetry. apply Z.mod_small. lia.
      - unfold Znth. rewrite app_nth2 by lia.
        change (nth (Z.to_nat k - length (sublist i (i + n) T)) (zeros (8 - n)) 0) with (nth (Z.to_nat k - length (sublist i (i + n) T)) (zeros (8 - n)) 0).
        rewrite Hv. rewrite le_word_digit_hi by lia.
        assert (Hz : nth (Z.to_nat k - length (sublist i (i + n) T)) (zeros (8 - n)) 0 = Znth (k - n) (zeros (8 - n)) 0).
        { unfold Znth. f_equal. lia. }
        rewrite Hz. apply Znth_zeros. lia. }
    rewrite Hdig.
    destruct (Z.lt_ge_cases k 4) as [H4 | H4].
    + replace (Z.land (k + 0) 4 =? 0) with true by (rewrite Z.add_0_r, (land4_lo k ltac:(lia)); reflexivity).
      rewrite Z.add_0_r. rewrite Znth_hgen by lia. rewrite (Z.mod_small k 4) by lia.
      rewrite (u32_byte_s32 v k) by lia. reflexivity.
    + replace (Z.land (k + 0) 4 =? 0) with false by (rewrite Z.add_0_r; symmetry; apply Z.eqb_neq; apply land4_hi; lia).
      rewrite Z.add_0_r. rewrite Znth_hgen by lia. rewrite (Z.mod_small (k - 4) 4) by lia.
      rewrite (u32_byte_s32_hi v (k - 4) Hv0 ltac:(lia)). replace (4 + (k - 4)) with k by lia. reflexivity.
Qed.

Lemma krem_step : forall X kc kg r o0 o1 o2 o3 o4 o5 o6 o7 pp x d L,
  kc = 8 * kg + r -> 1 <= r <= 7 -> 0 <= kg ->
  (forall oi, In oi (o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: nil) -> 0 <= oi /\ oi + kc <= Zlength X) ->
  d = 64 * kg -> x = pp + d * 1 -> L = sublist 0 d (pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7) ->
  UCharArray.full pp d L **
  UCharArray.full (x + 56 * 1) 8 (tail_row r (sublist (o7 + 8 * kg) (o7 + 8 * kg + r) X)) ** UCharArray.full (x + 48 * 1) 8 (tail_row r (sublist (o6 + 8 * kg) (o6 + 8 * kg + r) X)) **
  UCharArray.full (x + 40 * 1) 8 (tail_row r (sublist (o5 + 8 * kg) (o5 + 8 * kg + r) X)) ** UCharArray.full (x + 32 * 1) 8 (tail_row r (sublist (o4 + 8 * kg) (o4 + 8 * kg + r) X)) **
  UCharArray.full (x + 24 * 1) 8 (tail_row r (sublist (o3 + 8 * kg) (o3 + 8 * kg + r) X)) ** UCharArray.full (x + 16 * 1) 8 (tail_row r (sublist (o2 + 8 * kg) (o2 + 8 * kg + r) X)) **
  UCharArray.full (x + 8 * 1) 8 (tail_row r (sublist (o1 + 8 * kg) (o1 + 8 * kg + r) X)) ** UCharArray.full (x + 0 * 1) 8 (tail_row r (sublist (o0 + 8 * kg) (o0 + 8 * kg + r) X))
  |-- UCharArray.full pp (d + 64) (pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7).
Proof.
  intros X kc kg r o0 o1 o2 o3 o4 o5 o6 o7 pp x d L Hkc Hr Hkg Ho Hd Hx HL.
  pose proof (pack_k8_tail X kc kg r o0 o1 o2 o3 o4 o5 o6 o7 Hkc Hr Hkg Ho) as HT.
  pose proof (merge_tail8 pp x kg L
    (tail_row r (sublist (o0 + 8 * kg) (o0 + 8 * kg + r) X)) (tail_row r (sublist (o1 + 8 * kg) (o1 + 8 * kg + r) X))
    (tail_row r (sublist (o2 + 8 * kg) (o2 + 8 * kg + r) X)) (tail_row r (sublist (o3 + 8 * kg) (o3 + 8 * kg + r) X))
    (tail_row r (sublist (o4 + 8 * kg) (o4 + 8 * kg + r) X)) (tail_row r (sublist (o5 + 8 * kg) (o5 + 8 * kg + r) X))
    (tail_row r (sublist (o6 + 8 * kg) (o6 + 8 * kg + r) X)) (tail_row r (sublist (o7 + 8 * kg) (o7 + 8 * kg + r) X))
    Hkg ltac:(subst d; lia)) as Hm.
  unfold out_pfx, tail_out, kout in Hm.
  assert (HPe : L ++ (tail_row r (sublist (o0 + 8 * kg) (o0 + 8 * kg + r) X) ++ tail_row r (sublist (o1 + 8 * kg) (o1 + 8 * kg + r) X) ++
   tail_row r (sublist (o2 + 8 * kg) (o2 + 8 * kg + r) X) ++ tail_row r (sublist (o3 + 8 * kg) (o3 + 8 * kg + r) X) ++
   tail_row r (sublist (o4 + 8 * kg) (o4 + 8 * kg + r) X) ++ tail_row r (sublist (o5 + 8 * kg) (o5 + 8 * kg + r) X) ++
   tail_row r (sublist (o6 + 8 * kg) (o6 + 8 * kg + r) X) ++ tail_row r (sublist (o7 + 8 * kg) (o7 + 8 * kg + r) X)) = pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7).
  { rewrite HL, Hd. symmetry. exact HT. }
  rewrite HPe in Hm. subst d. exact Hm.
Qed.
