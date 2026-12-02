(* Lemmas about the unpool model and the array carve / uncarve steps used by the VCs of the x32-unpool units. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Import ListNotations.
Require Import UnpoolSpec.UnpoolSpec.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Local Open Scope sac.

(* ---------------------------------------------------------------- pure list facts *)

Lemma sublist_sublist_L : forall (S : list Z) a w N,
  0 <= a -> 0 <= w -> a + w <= N -> N <= Zlength S ->
  sublist w (N - a) (sublist a N S) = sublist (a + w) N S.
Proof.
  intros S a w N Ha Hw HaN HN.
  unfold sublist.
  rewrite (firstn_skipn_comm (Z.to_nat (N - a)) (Z.to_nat a) (firstn (Z.to_nat N) S)).
  replace (Z.to_nat a + Z.to_nat (N - a))%nat with (Z.to_nat N) by lia.
  rewrite firstn_firstn.
  replace (Nat.min (Z.to_nat N) (Z.to_nat N)) with (Z.to_nat N) by lia.
  rewrite skipn_skipn.
  replace (Z.to_nat w + Z.to_nat a)%nat with (Z.to_nat (a + w)) by lia.
  reflexivity.
Qed.

Lemma sublist_sub0_L : forall (S : list Z) a w N,
  0 <= a -> 0 <= w -> a + w <= N -> N <= Zlength S ->
  sublist 0 w (sublist a N S) = sublist a (a + w) S.
Proof.
  intros S a w N Ha Hw HaN HN.
  unfold sublist.
  rewrite skipn_O.
  rewrite (firstn_skipn_comm (Z.to_nat w) (Z.to_nat a) (firstn (Z.to_nat N) S)).
  rewrite firstn_firstn.
  replace (Nat.min (Z.to_nat a + Z.to_nat w) (Z.to_nat N)) with (Z.to_nat a + Z.to_nat w)%nat by lia.
  replace (Z.to_nat (a + w)) with (Z.to_nat a + Z.to_nat w)%nat by lia.
  reflexivity.
Qed.

Lemma Znth_unpool_tab : forall y Off j, 0 <= j < Zlength Off -> Znth j (unpool_tab y Off) 0 = y + 4 * Znth j Off 0.
Proof.
  intros y Off j H.
  unfold unpool_tab, Znth.
  rewrite Zlength_correct in H.
  assert (Hn : (Z.to_nat j < length Off)%nat) by lia.
  clear H.
  revert Hn. generalize (Z.to_nat j) as n. clear j.
  induction Off as [|o r IH]; intros n Hn; simpl in Hn; [lia|].
  destruct n; simpl; [reflexivity|].
  apply IH. lia.
Qed.

Lemma rep_0 : forall v, rep v 0 = [].
Proof. intros. reflexivity. Qed.

Lemma sublist_0_0 : forall (l : list Z), sublist 0 0 l = [].
Proof. intros. reflexivity. Qed.

Lemma fills_sub0 : forall S Off c v, fills S (sublist 0 0 Off) c v = S.
Proof. intros. rewrite sublist_0_0. reflexivity. Qed.

(* ---------------------------------------------------------------- array carve / uncarve *)

(* cut the window [a, a + w) out of a full array: prefix, an undef window, suffix *)
Lemma uint_carve : forall y N S a w, 0 <= a -> 0 <= w -> a + w <= N -> Zlength S = N ->
  UIntArray.full y N S |--
  UIntArray.full y a (sublist 0 a S) **
  UIntArray.undef_full (y + a * sizeof_front_end_type FET_uint) w **
  UIntArray.full (y + (a + w) * sizeof_front_end_type FET_uint) (N - a - w) (sublist (a + w) N S).
Proof.
  intros y N S a w Ha Hw HaN HS.
  sep_apply (UIntArray.full_split_to_full y a N S (ltac:(lia))).
  sep_apply (UIntArray.full_split_to_full (y + a * sizeof_front_end_type FET_uint) w (N - a) (sublist a N S) (ltac:(lia))).
  rewrite (sublist_sublist_L S a w N) by lia.
  rewrite (sublist_sub0_L S a w N) by lia.
  sep_apply (UIntArray.full_to_undef_full (y + a * sizeof_front_end_type FET_uint) w (sublist a (a + w) S)).
  replace (y + a * sizeof_front_end_type FET_uint + w * sizeof_front_end_type FET_uint)
    with (y + (a + w) * sizeof_front_end_type FET_uint) by ring.
  replace (N - a - w) with ((N - a) - w) by lia.
  cancel.
Qed.

(* put the three pieces back *)
Lemma uint_uncarve : forall y N P W Q a w, 0 <= a -> 0 <= w -> a + w <= N ->
  UIntArray.full y a P **
  UIntArray.full (y + a * sizeof_front_end_type FET_uint) w W **
  UIntArray.full (y + (a + w) * sizeof_front_end_type FET_uint) (N - a - w) Q
  |-- UIntArray.full y N (P ++ W ++ Q).
Proof.
  intros y N P W Q a w Ha Hw HaN.
  replace (y + (a + w) * sizeof_front_end_type FET_uint)
    with (y + a * sizeof_front_end_type FET_uint + w * sizeof_front_end_type FET_uint) by ring.
  replace (N - a - w) with ((N - a) - w) by lia.
  sep_apply (UIntArray.full_merge_to_full (y + a * sizeof_front_end_type FET_uint) w (N - a) W Q (ltac:(lia))).
  sep_apply (UIntArray.full_merge_to_full y a N P (W ++ Q) (ltac:(lia))).
  cancel.
Qed.

Lemma Zlength_unpool_tab : forall y Off, Zlength (unpool_tab y Off) = Zlength Off.
Proof.
  intros. unfold unpool_tab. rewrite !Zlength_correct, length_map. reflexivity.
Qed.

Lemma sublist_same_L : forall (l : list Z) a, sublist a a l = [].
Proof.
  intros l a. unfold sublist.
  apply skipn_all2.
  rewrite length_firstn.
  lia.
Qed.

Lemma rep_app_L : forall v a b, 0 <= a -> 0 <= b -> rep v a ++ rep v b = rep v (a + b).
Proof.
  intros. unfold rep. rewrite <- List.repeat_app.
  f_equal. lia.
Qed.

Lemma vse_vmv_rep : forall L n fill, 0 <= n <= L -> rv_vse_u32_list n (rv_vmv_v_x_u32_list L fill) = rep fill n.
Proof.
  intros L n fill Hn.
  unfold rv_vse_u32_list.
  set (V := rv_vmv_v_x_u32_list L fill).
  assert (HV : forall j, 0 <= j < L -> Znth j V 0 = fill mod 4294967296).
  { intros j Hj. unfold V, rv_vmv_v_x_u32_list. rewrite Znth_vgen by lia. reflexivity. }
  assert (HL : Zlength (vgen n (fun j => Znth j V 0)) = n) by (apply Zlength_vgen; lia).
  assert (HLn : length (vgen n (fun j => Znth j V 0)) = Z.to_nat n) by (rewrite Zlength_correct in HL; lia).
  unfold rep.
  apply (nth_ext _ _ 0 0).
  - rewrite repeat_length. exact HLn.
  - intros i Hi. rewrite HLn in Hi.
    assert (Hz : Znth (Z.of_nat i) (vgen n (fun j => Znth j V 0)) 0 = nth i (vgen n (fun j => Znth j V 0)) 0).
    { unfold Znth. rewrite Nat2Z.id. reflexivity. }
    rewrite <- Hz.
    rewrite Znth_vgen by lia.
    rewrite HV by lia.
    assert (Hin : In (nth i (repeat (fill mod 4294967296) (Z.to_nat n)) 0) (repeat (fill mod 4294967296) (Z.to_nat n))).
    { apply nth_In. rewrite repeat_length. exact Hi. }
    symmetry. apply (repeat_spec (Z.to_nat n)). exact Hin.
Qed.

Lemma Znth_sub_tab : forall y Off j, 0 <= j < Zlength Off ->
  Znth 0 (sublist j (Zlength Off) (unpool_tab y Off)) 0 = y + 4 * Znth j Off 0.
Proof.
  intros y Off j H.
  rewrite Znth_sublist by (try rewrite Zlength_unpool_tab; lia).
  rewrite Z.add_0_l.
  apply Znth_unpool_tab. lia.
Qed.

Lemma tab_snoc_L : forall (T : list Z) j K, 0 <= j < K -> K <= Zlength T ->
  sublist 0 j T ++ sublist 0 1 (sublist j K T) = sublist 0 (j + 1) T.
Proof.
  intros T j K Hj HK.
  rewrite (sublist_sub0_L T j 1 K) by lia.
  rewrite (sublist_split 0 (j + 1) j T) by lia.
  reflexivity.
Qed.

Lemma Zlength_replace_Znth_L : forall n a (l : list Z), Zlength (replace_Znth n a l) = Zlength l.
Proof.
  intros n a l. unfold replace_Znth.
  rewrite !Zlength_correct. f_equal.
  revert l. generalize (Z.to_nat n) as k. induction k as [|k IH]; intros [|x l]; simpl; auto.
Qed.

Lemma Zlength_scat_L : forall Off X I S n N, Zlength S = N -> Zlength (scat Off X I S n) = N.
Proof.
  intros Off X I S n N H. unfold scat.
  induction (Z.to_nat n) as [|k IH]; simpl; [exact H|].
  unfold scat_step. rewrite Zlength_replace_Znth_L. exact IH.
Qed.

(* ---------------------------------------------------------------- scatter step: open / close the three arrays *)

Lemma uint_at : forall p i n (l : list Z), 0 <= i < n ->
  UIntArray.full p n l |-- (p + i * sizeof_front_end_type FET_uint) # UInt |-> Znth i l 0 ** UIntArray.missing_i p i 0 n l.
Proof.
  intros p i n l H.
  pose proof (UIntArray.full_split_to_missing_i p i n l 0 H) as M.
  unfold StoreUIntAsElement.storeA in M.
  exact M.
Qed.

Lemma uint_back : forall p i n (l : list Z) v, 0 <= i < n ->
  (p + i * sizeof_front_end_type FET_uint) # UInt |-> v ** UIntArray.missing_i p i 0 n l |-- UIntArray.full p n (replace_Znth i v l).
Proof.
  intros p i n l v H.
  pose proof (UIntArray.missing_i_merge_to_full p i n v l H) as M.
  unfold StoreUIntAsElement.storeA in M.
  exact M.
Qed.

Lemma uint_merge_rep : forall P d n v, 0 <= d -> 0 <= n ->
  UIntArray.full (P + d * sizeof_front_end_type FET_uint) n (rep v n) ** UIntArray.full P d (rep v d)
  |-- UIntArray.full P (d + n) (rep v (d + n)).
Proof.
  intros P d n v Hd Hn.
  pose proof (UIntArray.full_merge_to_full P d (d + n) (rep v d) (rep v n) (ltac:(lia))) as M.
  replace (d + n - d) with n in M by lia.
  rewrite rep_app_L in M by lia.
  rewrite (logic_equiv_sepcon_comm (UIntArray.full (P + d * sizeof_front_end_type FET_uint) n (rep v n))).
  exact M.
Qed.

Lemma uint_full0 : forall p v, UIntArray.full p 0 (rep v 0) |-- emp.
Proof.
  intros. rewrite rep_0. rewrite UIntArray.full_empty. entailer!.
Qed.

Lemma ptr_full0 : forall p (l : list Z), PtrArray.full p 0 l |-- emp.
Proof.
  intros p l.
  prop_apply (PtrArray.full_Zlength p 0 l).
  Intros_p H.
  destruct l as [|a l']; [|rewrite Zlength_cons in H; pose proof (Zlength_nonneg l'); lia].
  rewrite PtrArray.full_empty. entailer!.
Qed.

Lemma scat_zero_L : forall Off X I S, scat Off X I S 0 = S.
Proof. intros. reflexivity. Qed.

Lemma scat_succ_L : forall Off X I S t, 0 <= t ->
  scat Off X I S (t + 1) = replace_Znth (Znth (Znth t I 0) Off 0 + t) (Znth t X 0) (scat Off X I S t).
Proof.
  intros Off X I S t Ht.
  unfold scat.
  replace (Z.to_nat (t + 1)) with (Datatypes.S (Z.to_nat t)) by lia.
  simpl. unfold scat_step.
  rewrite Z2Nat.id by lia.
  reflexivity.
Qed.

Lemma sublist_snoc_L : forall (l : list Z) j, 0 <= j < Zlength l -> sublist 0 (j + 1) l = sublist 0 j l ++ [Znth j l 0].
Proof.
  intros l j H.
  rewrite (sublist_split 0 (j + 1) j l) by lia.
  f_equal.
  apply sublist_single.
  lia.
Qed.

(* ---------------------------------------------------------------- the fill phase *)

Lemma fills_snoc : forall S Off c v j, 0 <= j < Zlength Off ->
  fills S (sublist 0 (j + 1) Off) c v = set_range (fills S (sublist 0 j Off) c v) (Znth j Off 0) c v.
Proof.
  intros S Off c v j H.
  rewrite (sublist_snoc_L Off j H).
  rewrite fills_app.
  reflexivity.
Qed.

Lemma Zlength_fills_win : forall Out Off c v N j,
  unpool_win_ok Off c N -> Zlength Out = N -> 0 <= c -> 0 <= j <= Zlength Off ->
  Zlength (fills Out (sublist 0 j Off) c v) = N.
Proof.
  intros Out Off c v N j Hw HN Hc Hj.
  assert (Hk : forall k : nat, Z.of_nat k <= Zlength Off -> Zlength (fills Out (sublist 0 (Z.of_nat k) Off) c v) = N).
  { induction k as [|k IH]; intros Hk.
    - change (Z.of_nat 0) with 0. rewrite fills_sub0. exact HN.
    - rewrite Nat2Z.inj_succ in *.
      rewrite <- Z.add_1_r in *.
      assert (Hj' : 0 <= Z.of_nat k < Zlength Off) by lia.
      pose proof (Hw (Z.of_nat k) Hj') as Hwk.
      pose proof (IH ltac:(lia)) as IHk.
      rewrite fills_snoc by lia.
      rewrite Zlength_set_range; lia. }
  replace j with (Z.of_nat (Z.to_nat j)) by lia.
  apply Hk. lia.
Qed.

Lemma set_range_split : forall S N a c v, Zlength S = N -> 0 <= a -> 0 <= c -> a + c <= N ->
  set_range S a c v = sublist 0 a S ++ (rep v c ++ sublist (a + c) N S).
Proof.
  intros S N a c v HS Ha Hc HaN.
  unfold set_range. rewrite HS. reflexivity.
Qed.

Lemma Zlength_fills_all : forall Out Off c v N,
  unpool_win_ok Off c N -> Zlength Out = N -> 0 <= c -> Zlength (fills Out Off c v) = N.
Proof.
  intros Out Off c v N Hw HN Hc.
  pose proof (Zlength_fills_win Out Off c v N (Zlength Off) Hw HN Hc ltac:(pose proof (Zlength_nonneg Off); lia)) as H.
  rewrite (sublist_self Off (Zlength Off) eq_refl) in H.
  exact H.
Qed.

