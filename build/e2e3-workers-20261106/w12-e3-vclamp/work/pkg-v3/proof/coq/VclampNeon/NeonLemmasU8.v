(* u8 counterparts of the char-array helpers of NeonLemmas.v *)
From Coq Require Import ZArith List Lia Bool String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic IntLib.
Import Snaive_C_Rules64.
Require Import VclampSpec.VclampSpec.
Require Import VclampNeon.NeonModel.
Require Import VclampNeon.NeonLemmas.
Local Open Scope string_scope.
Local Open Scope sac.
Local Open Scope Z_scope.
Import ListNotations.

(* ---- byte lanes ---- *)
(* ---- generic helper: element ranges of a char array ---- *)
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

Lemma UCharArray_full_range : forall (l : list Z) x n,
  UCharArray.full x n l |-- “ Forall (fun v => 0 <= v <= 255) l ” && UCharArray.full x n l.
Proof.
  intros. prop_apply (UCharArray_full_range_pure l x n). Intros. entailer!.
Qed.

Lemma Znth_uchar_range : forall (l : list Z) i, Forall (fun v => 0 <= v <= 255) l -> 0 <= Znth i l 0 <= 255.
Proof.
  intros. unfold Znth.
  destruct (Nat.lt_ge_cases (Z.to_nat i) (List.length l)) as [Hl|Hl].
  - rewrite Forall_forall in H. apply H. apply nth_In. exact Hl.
  - rewrite nth_overflow by exact Hl. lia.
Qed.

(* ---- index normalisation of witnesses ---- *)
Lemma idxEu : forall (L : list Z) input input_pre n j,
  Znth (Z.quot (input + n * sizeof(UCHAR) - input_pre) sizeof(UCHAR) + j) L 0
  = Znth (Z.quot (input - input_pre) sizeof(UCHAR) + (n + j)) L 0.
Proof.
  intros. rewrite sizeof_uchar. rewrite !Z.quot_1_r. f_equal. lia.
Qed.

Lemma idxSu : forall x y, Z.quot (x - y) sizeof(UCHAR) = x - y.
Proof.
  intros. rewrite sizeof_uchar. apply Z.quot_1_r.
Qed.

Lemma idxQu : forall x y q, x = y + q * sizeof(UCHAR) -> Z.quot (x - y) sizeof(UCHAR) = q.
Proof.
  intros. rewrite sizeof_uchar in *. rewrite Z.quot_1_r. lia.
Qed.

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

Lemma ext8_lane_u : forall a b n j, 0 <= j < 8 -> 0 <= n -> j + n < 8 ->
  lane8u (ext8 a b n) j = lane8u a (j + n).
Proof.
  intros. unfold ext8.
  assert (Hj : j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7) by lia.
  destruct Hj as [?|[?|[?|[?|[?|[?|[?|?]]]]]]]; subst j;
    first [ rewrite lane8u_pack8_0 | rewrite lane8u_pack8_1 | rewrite lane8u_pack8_2 | rewrite lane8u_pack8_3
          | rewrite lane8u_pack8_4 | rewrite lane8u_pack8_5 | rewrite lane8u_pack8_6 | rewrite lane8u_pack8_7 ];
    rewrite ext_byte_lt by lia; apply ub_id; apply lane8u_range.
Qed.
