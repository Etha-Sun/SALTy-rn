(* Loop-step facts for the lowered HVX x8-lut kernel: byte range of UCharArray, vector loads of sublists, the
   128-byte block lemma, and the spatial merge/split steps used by the entailment proofs. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From LutSpec Require Import LutSpec.
From HvxL Require Import HvxModel.
From HvxP Require Import HvxLutCore.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Lemma hv_rec_range : forall (l : list Z) x lo hi,
  store_array_rec StoreUCharAsElement.storeA x lo hi l |-- “ Forall is_byte l ”.
Proof.
  induction l; intros; simpl store_array_rec.
  - entailer!; try constructor.
  - unfold StoreUCharAsElement.storeA at 1.
    prop_apply store_uchar_range. prop_apply (IHl x (lo + 1) hi).
    entailer!. constructor; [ unfold is_byte; unfold Byte.max_unsigned in *; simpl in *; lia | assumption ].
Qed.

Lemma hv_full_range : forall x n (l : list Z), UCharArray.full x n l |-- “ Forall is_byte l ”.
Proof. intros. unfold UCharArray.full, store_array. apply hv_rec_range. Qed.

Lemma hv_full_facts : forall x n (l : list Z), UCharArray.full x n l |-- “ Forall is_byte l /\ Zlength l = n ”.
Proof.
  intros. eapply derivable1_trans.
  - apply _derivable1_andp_intros; [ apply hv_full_range | apply UCharArray.full_Zlength ].
  - unfold derivable1, andp, coq_prop. intros. tauto.
Qed.

Lemma hv_vloadu_in : forall (L : list Z) a, 0 <= a -> a + 128 <= Zlength L -> hvx_vloadu L a = sublist a (a + 128) L.
Proof.
  intros L a Ha Hb.
  apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite hvx_vloadu_length, Zlength_sublist by lia. lia.
  - intros i Hi. rewrite hvx_vloadu_length in Hi.
    rewrite hvx_vloadu_lane by lia. rewrite Znth_sublist by lia. f_equal. lia.
Qed.

Lemma hv_vloadu_sub : forall (L : list Z) a b, 0 <= a -> a + 128 <= b -> b <= Zlength L ->
  hvx_vloadu (sublist a b L) 0 = hvx_vloadu L a.
Proof.
  intros L a b Ha Hb Hc.
  rewrite hv_vloadu_in by (try rewrite Zlength_sublist; lia).
  rewrite hv_vloadu_in by lia.
  rewrite lut_sublist_sublist by lia. f_equal; lia.
Qed.

Lemma hv_forall_sublist : forall (L : list Z) a b, Forall is_byte L -> Forall is_byte (sublist a b L).
Proof.
  intros L a b H. rewrite Forall_forall in *. intros x Hx. apply H.
  unfold sublist in Hx.
  pose proof (firstn_skipn (Z.to_nat a) (firstn (Z.to_nat b) L)) as E.
  assert (In x (firstn (Z.to_nat b) L)) by (rewrite <- E; apply in_or_app; right; exact Hx).
  pose proof (firstn_skipn (Z.to_nat b) L) as E2.
  rewrite <- E2. apply in_or_app. left. assumption.
Qed.

Lemma hv_block : forall TB A N k, Zlength TB = 256 -> Zlength A = N -> Forall is_byte (sublist k N A) -> 0 <= k -> k + 128 <= N ->
  hvx_lut_vy (hvx_lut_vtable (hvx_vloadu TB 0)) (hvx_lut_vtable (hvx_vloadu (sublist 128 256 TB) 0)) (hvx_vloadu (sublist k N A) 0)
  = lut_list TB (sublist k (k + 128) A).
Proof.
  intros TB A N k HTB HA Hbyte Hk Hkn.
  assert (Hs : sublist k (k + 128) A = sublist 0 128 (sublist k N A)).
  { rewrite lut_sublist_sublist by lia. f_equal; lia. }
  assert (Hc : Forall is_byte (hvx_vloadu A k)).
  { rewrite hv_vloadu_in by lia. rewrite Hs. apply hv_forall_sublist. exact Hbyte. }
  rewrite (hv_vloadu_sub A k N) by lia.
  rewrite (hv_vloadu_sub TB 128 256) by lia.
  change (hvx_lut_block TB (hvx_vloadu A k) = lut_list TB (sublist k (k + 128) A)).
  rewrite hvx_lut_core by assumption.
  rewrite hv_vloadu_in by lia. reflexivity.
Qed.

Lemma hv_in_step : forall (A : list Z) ip i k N, Zlength A = N -> 0 <= k -> k + 128 <= N -> i = ip + k * sizeof ( UCHAR ) ->
  UCharArray.full i (N - k) (sublist k N A) ** UCharArray.full ip k (sublist 0 k A)
  |-- UCharArray.full (i + 128 * sizeof ( UCHAR )) (N - (k + 128)) (sublist (k + 128) N A)
      ** UCharArray.full ip (k + 128) (sublist 0 (k + 128) A).
Proof.
  intros A ip i k N HA Hk Hkn Hi. subst i.
  sep_apply (UCharArray.full_split_to_full (ip + k * sizeof ( UCHAR )) 128 (N - k) (sublist k N A)); [ | lia ].
  rewrite (lut_sublist_sublist A 0 128 k N) by lia.
  rewrite (lut_sublist_sublist A 128 (N - k) k N) by lia.
  replace (N - k - 128) with (N - (k + 128)) by lia.
  replace (0 + k) with k by lia. replace (128 + k) with (k + 128) by lia.
  replace (N - k + k) with N by lia.
  pose proof (UCharArray.full_merge_to_full ip k (k + 128) (sublist 0 k A) (sublist k (k + 128) A) ltac:(lia)) as M.
  replace (k + 128 - k) with 128 in M by lia.
  rewrite <- sublist_split in M by lia.
  sep_apply M.
  entailer!.
Qed.

Lemma hv_out_step : forall (TB A : list Z) op o k, 0 <= k -> k + 128 <= Zlength A -> o = op + k * sizeof ( UCHAR ) ->
  UCharArray.full o 128 (lut_list TB (sublist k (k + 128) A)) ** UCharArray.full op k (lut_list TB (sublist 0 k A))
  |-- UCharArray.full op (k + 128) (lut_list TB (sublist 0 (k + 128) A)).
Proof.
  intros TB A op o k Hk Hkn Ho. subst o.
  pose proof (UCharArray.full_merge_to_full op k (k + 128) (lut_list TB (sublist 0 k A)) (lut_list TB (sublist k (k + 128) A)) ltac:(lia)) as M.
  replace (k + 128 - k) with 128 in M by lia.
  rewrite <- lut_list_app in M. rewrite <- sublist_split in M by lia.
  sep_apply M.
  entailer!.
Qed.

Lemma hv_sublist_nil : forall (l : list Z) a b, b <= a -> sublist a b l = nil.
Proof.
  intros l a b H. unfold sublist. apply skipn_all2.
  rewrite firstn_length. lia.
Qed.

Lemma hv_emp_uc : forall a n (l : list Z), n = 0 -> UCharArray.full a n l |-- emp.
Proof.
  intros a n l Hn. subst n.
  apply (add_pure_split (Zlength l = 0) _ _ (UCharArray.full_Zlength a 0 l)).
  apply coq_prop_andp_left. intro H. apply Zlength_nil_inv in H. subst l.
  eapply derivable1_trans; [ apply (proj1 (UCharArray.full_empty a 0)) | ].
  apply coq_prop_andp_left. intros _. apply derivable1_refl.
Qed.

Lemma hv_ceil : forall bp k b, 0 < b -> b < 128 -> k = bp - b -> Z.modulo k 128 = 0 -> 0 <= k ->
  Z.div (bp + 127) 128 * 128 = k + 128 /\ Z.div bp 128 * 128 = k.
Proof.
  intros bp k b H1 H2 H3 H4 H5.
  pose proof (Z.div_mod k 128 ltac:(lia)) as Hq. rewrite H4 in Hq.
  assert (E1 : Z.div k 128 = Z.div bp 128) by (apply (Z.div_unique_pos bp 128 (Z.div k 128) b); lia).
  assert (E2 : Z.div k 128 + 1 = Z.div (bp + 127) 128) by (apply (Z.div_unique_pos (bp + 127) 128 (Z.div k 128 + 1) (b - 1)); lia).
  rewrite <- E1, <- E2. split; lia.
Qed.

Lemma hv_or_len : forall acc vx t r, Zlength acc = 128 -> Zlength vx = 128 -> Zlength (hvx_vlut32or acc vx t r) = 128.
Proof. intros. rewrite hvx_vlut32or_length; lia. Qed.

Lemma hv_l32_len : forall vx t r, Zlength vx = 128 -> Zlength (hvx_vlut32 vx t r) = 128.
Proof. intros. rewrite hvx_vlut32_length; lia. Qed.

Lemma hv_vy_len : forall t0 t1 vx, Zlength vx = 128 -> Zlength (hvx_lut_vy t0 t1 vx) = 128.
Proof.
  intros. unfold hvx_lut_vy. cbv zeta.
  repeat (first [ apply hv_or_len | apply hv_l32_len ]).
  all: assumption.
Qed.

Lemma hv_out_snoc : forall (P Y : list Z) j, 0 <= j -> j < Zlength Y ->
  (P ++ sublist 0 j Y) ++ (Znth j Y 0 :: nil) = P ++ sublist 0 (j + 1) Y.
Proof.
  intros. rewrite <- app_assoc. f_equal.
  rewrite (sublist_split 0 (j + 1) j Y) by lia. rewrite (@sublist_single Z 0 j Y) by lia. reflexivity.
Qed.

Lemma hv_snoc0 : forall (P Y : list Z), 0 < Zlength Y -> P ++ (Znth 0 Y 0 :: nil) = P ++ sublist 0 1 Y.
Proof.
  intros. f_equal. change (sublist 0 1 Y) with (sublist 0 (0 + 1) Y).
  rewrite (@sublist_single Z 0 0 Y) by lia. reflexivity.
Qed.

Ltac hv_ylen :=
  match goal with
  | |- context [Znth _ ?Y _] =>
      assert (Zlength Y = 128) by (repeat (first [ apply hv_or_len | apply hv_l32_len ]); apply hvx_vloadu_length)
  end.

Lemma hv_lut_sub : forall TB X a b, sublist a b (lut_list TB X) = lut_list TB (sublist a b X).
Proof. intros. unfold sublist, lut_list. rewrite firstn_map, skipn_map. reflexivity. Qed.

Lemma hv_lut_prefix : forall TB A k bp N, Zlength A = N -> 0 <= k -> k <= bp -> bp <= k + 128 -> k + 128 <= N ->
  lut_list TB (sublist 0 k A) ++ sublist 0 (bp - k) (lut_list TB (sublist k (k + 128) A)) = lut_list TB (sublist 0 bp A).
Proof.
  intros TB A k bp N HA Hk Hb Hc Hd.
  rewrite hv_lut_sub. rewrite lut_sublist_sublist by lia.
  replace (0 + k) with k by lia. replace (bp - k + k) with bp by lia.
  rewrite <- lut_list_app. f_equal. rewrite (sublist_split 0 bp k A) by lia. reflexivity.
Qed.

Lemma hv_ceil_q : forall bp k b, 0 < b -> b < 128 -> k = bp - b -> Z.rem k 128 = 0 -> 0 <= k ->
  Z.quot (bp + 127) 128 * 128 = k + 128 /\ Z.quot bp 128 * 128 = k.
Proof.
  intros bp k b H1 H2 H3 H4 H5. rewrite Z.rem_mod_nonneg in H4 by lia.
  rewrite !Z.quot_div_nonneg by lia. apply hv_ceil with b; assumption.
Qed.
