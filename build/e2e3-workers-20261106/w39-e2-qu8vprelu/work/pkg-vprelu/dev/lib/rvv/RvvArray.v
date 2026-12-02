(* VektoRvv.RvvArray -- supervisor ruling 10: the store contracts consume undef_full(p, vl); the lemma full |-- undef_full lets callers
   whose output buffer holds an initialised value ("overwrite", W07/W08 style) use them.  These are QCP's own lemmas, restated per
   array module used by the library so that the dependency is explicit and checked. *)
From Coq Require Import ZArith List.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope sac.

Lemma full_to_undef_char : forall x n l, CharArray.full x n l |-- CharArray.undef_full x n.
Proof. intros. apply CharArray.full_to_undef_full. Qed.
Lemma full_to_undef_uchar : forall x n l, UCharArray.full x n l |-- UCharArray.undef_full x n.
Proof. intros. apply UCharArray.full_to_undef_full. Qed.
Lemma full_to_undef_ushort : forall x n l, UShortArray.full x n l |-- UShortArray.undef_full x n.
Proof. intros. apply UShortArray.full_to_undef_full. Qed.
Lemma full_to_undef_uint : forall x n l, UIntArray.full x n l |-- UIntArray.undef_full x n.
Proof. intros. apply UIntArray.full_to_undef_full. Qed.
Lemma full_to_undef_float : forall x n l, FloatArray.full x n l |-- FloatArray.undef_full x n.
Proof. intros. apply FloatArray.full_to_undef_full. Qed.

From Coq Require Import Lia.

(* v1.6.6: only active destination cells are owned. Every gap, inactive cell,
   and external resource is outside these assertions and is preserved by frame. *)
Import ListNotations.
Local Open Scope Z_scope.
Fixpoint rv_sparse_undef_nat (p s : Z) (n : nat) : Assertion :=
  match n with
  | O => emp
  | S k => (p # UInt |->_) ** rv_sparse_undef_nat (p+s) s k
  end.
Fixpoint rv_sparse_full_nat (p s : Z) (n : nat) (A : list Z) : Assertion :=
  match n with
  | O => emp
  | S k => (p # UInt |-> (hd 0 A)) ** rv_sparse_full_nat (p+s) s k (tl A)
  end.
Definition rv_sparse_undef (p s vl : Z) : Assertion :=
  rv_sparse_undef_nat p s (Z.to_nat vl).
Definition rv_sparse_full (p s vl : Z) (A : list Z) : Assertion :=
  rv_sparse_full_nat p s (Z.to_nat vl) A.
Lemma rv_sparse_undef_zero : forall p s, rv_sparse_undef p s 0 = emp.
Proof. reflexivity. Qed.
Lemma rv_sparse_full_zero : forall p s A, rv_sparse_full p s 0 A = emp.
Proof. reflexivity. Qed.
Lemma rv_sparse_undef_cons : forall p s vl, 0 <= vl ->
  rv_sparse_undef p s (vl+1) = (p # UInt |->_) ** rv_sparse_undef (p+s) s vl.
Proof. intros. unfold rv_sparse_undef. rewrite Z2Nat.inj_add by lia. simpl.
  rewrite Nat.add_1_r. reflexivity. Qed.
Lemma rv_sparse_full_cons : forall p s vl A, 0 <= vl ->
  rv_sparse_full p s (vl+1) A =
    (p # UInt |-> (hd 0 A)) ** rv_sparse_full (p+s) s vl (tl A).
Proof. intros. unfold rv_sparse_full. rewrite Z2Nat.inj_add by lia. simpl.
  rewrite Nat.add_1_r. reflexivity. Qed.
Lemma rv_sparse_full_to_undef_nat : forall n p s A,
  rv_sparse_full_nat p s n A |-- rv_sparse_undef_nat p s n.
Proof.
  induction n; intros; simpl; [entailer!|].
  apply derivable1_sepcon_mono; [apply store_uint_undef_store_uint|apply IHn].
Qed.
Lemma rv_sparse_full_to_undef : forall p s vl A,
  rv_sparse_full p s vl A |-- rv_sparse_undef p s vl.
Proof. intros. apply rv_sparse_full_to_undef_nat. Qed.
Lemma rv_sparse_frame : forall p s vl A (F : Assertion),
  rv_sparse_full p s vl A ** F |-- rv_sparse_undef p s vl ** F.
Proof. intros. apply derivable1_sepcon_mono;
  [apply rv_sparse_full_to_undef|entailer!]. Qed.
Lemma rv_sparse_full_nat_prefix : forall n p s A,
  rv_sparse_full_nat p s n (firstn n A) = rv_sparse_full_nat p s n A.
Proof.
  induction n; intros; [reflexivity|].
  destruct A; cbn [firstn rv_sparse_full_nat hd tl]; [reflexivity|].
  rewrite IHn; reflexivity.
Qed.
Lemma rv_sparse_two_with_gap : forall p a b (F : Assertion),
  rv_sparse_full p 8 2 [a;b] ** F --||--
  ((p # UInt |-> a) ** ((p+8) # UInt |-> b) ** emp) ** F.
Proof. intros. unfold rv_sparse_full; simpl; split; entailer!. Qed.

(* ------------------------------------------------------------------------------------------------------------------------------
   v1.7.0 helper lemmas on lists *)
Lemma rv_firstn_app_len : forall (l r : list Z), firstn (length l) (l ++ r) = l.
Proof. induction l; intros; simpl; [reflexivity|]. rewrite IHl. reflexivity. Qed.
Lemma rv_skipn_app_len : forall (l r : list Z), skipn (length l) (l ++ r) = r.
Proof. induction l; intros; simpl; [reflexivity|]. apply IHl. Qed.
Lemma rv_firstn_skipn_app3 : forall (A B R : list Z) n, (length A + length B = n)%nat ->
  firstn n (A ++ B ++ R) = A ++ B /\ skipn n (A ++ B ++ R) = R.
Proof.
  intros A B R n H. rewrite app_assoc. rewrite <- length_app in H. subst n. split;
  [apply rv_firstn_app_len | apply rv_skipn_app_len].
Qed.
Lemma rv_sep4 : forall (a b c d : Assertion), (a ** c) ** (b ** d) |-- (a ** b) ** (c ** d).
Proof. intros. entailer!. Qed.
Lemma rv_range8 : forall k : Z, 0 <= k < 8 -> k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7.
Proof. intros k H. lia. Qed.
Lemma rv_mod64_div8 : forall q : Z,
  (q mod 64) / 8 = 0 \/ (q mod 64) / 8 = 1 \/ (q mod 64) / 8 = 2 \/ (q mod 64) / 8 = 3 \/
  (q mod 64) / 8 = 4 \/ (q mod 64) / 8 = 5 \/ (q mod 64) / 8 = 6 \/ (q mod 64) / 8 = 7.
Proof.
  intros. apply rv_range8. pose proof (Z.mod_pos_bound q 64 ltac:(lia)) as B.
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia.
Qed.
Lemma rv_nth8 : forall (A0 A1 A2 A3 A4 A5 A6 A7 : list Z) (k : Z), 0 <= k < 8 ->
  nth (Z.to_nat k) [A0; A1; A2; A3; A4; A5; A6; A7] nil =
  if k =? 0 then A0 else if k =? 1 then A1 else if k =? 2 then A2 else if k =? 3 then A3 else
  if k =? 4 then A4 else if k =? 5 then A5 else if k =? 6 then A6 else A7.
Proof. intros A0 A1 A2 A3 A4 A5 A6 A7 k H. destruct (rv_range8 k H) as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst k; reflexivity. Qed.

(* ------------------------------------------------------------------------------------------------------------------------------
   v1.7.0 (E2, w37 x8-packw): sliced resources for strided SEGMENT stores (vssseg8e8: 8-byte slices at base + stride*i).
   Only the slices are owned; gaps, inactive positions and all other memory stay in the frame (same idea as rv_sparse_* above, but the
   slice is a block of w bytes instead of one UInt).  Slice i of a content list V is firstn w (skipn (w*i) V). *)
Fixpoint rv_sliced_undef_nat (p s w : Z) (n : nat) : Assertion :=
  match n with
  | O => emp
  | S k => UCharArray.undef_full p w ** rv_sliced_undef_nat (p+s) s w k
  end.
Fixpoint rv_sliced_full_nat (p s w : Z) (n : nat) (V : list Z) : Assertion :=
  match n with
  | O => emp
  | S k => UCharArray.full p w (firstn (Z.to_nat w) V) ** rv_sliced_full_nat (p+s) s w k (skipn (Z.to_nat w) V)
  end.
Definition rv_sliced_undef (p s vl w : Z) : Assertion := rv_sliced_undef_nat p s w (Z.to_nat vl).
Definition rv_sliced_full (p s vl w : Z) (V : list Z) : Assertion := rv_sliced_full_nat p s w (Z.to_nat vl) V.
(* the active slices are pairwise disjoint: at most one slice, or |stride| >= slice width *)
Definition rv_sliced_disjoint (vl s w : Z) : Prop := vl <= 1 \/ w <= Z.abs s.
Lemma rv_sliced_undef_zero : forall p s w, rv_sliced_undef p s 0 w = emp.
Proof. reflexivity. Qed.
Lemma rv_sliced_full_zero : forall p s w V, rv_sliced_full p s 0 w V = emp.
Proof. reflexivity. Qed.
Lemma rv_sliced_full_cons : forall p s vl w V, 0 <= vl ->
  rv_sliced_full p s (vl+1) w V =
    UCharArray.full p w (firstn (Z.to_nat w) V) ** rv_sliced_full (p+s) s vl w (skipn (Z.to_nat w) V).
Proof. intros. unfold rv_sliced_full. rewrite Z2Nat.inj_add by lia. simpl. rewrite Nat.add_1_r. reflexivity. Qed.
Lemma rv_sliced_full_to_undef_nat : forall n p s w V,
  rv_sliced_full_nat p s w n V |-- rv_sliced_undef_nat p s w n.
Proof.
  induction n; intros; simpl; [entailer!|].
  apply derivable1_sepcon_mono; [apply UCharArray.full_to_undef_full|apply IHn].
Qed.
Lemma rv_sliced_full_to_undef : forall p s vl w V, rv_sliced_full p s vl w V |-- rv_sliced_undef p s vl w.
Proof. intros. apply rv_sliced_full_to_undef_nat. Qed.
Lemma rv_sliced_frame : forall p s vl w V (F : Assertion),
  rv_sliced_full p s vl w V ** F |-- rv_sliced_undef p s vl w ** F.
Proof. intros. apply derivable1_sepcon_mono; [apply rv_sliced_full_to_undef|entailer!]. Qed.

(* two adjacent byte arrays make one *)
Lemma rv_uchar_merge : forall x n m l1 l2, 0 <= n -> 0 <= m ->
  UCharArray.full x n l1 ** UCharArray.full (x + n) m l2 |-- UCharArray.full x (n+m) (l1 ++ l2).
Proof.
  intros x n m l1 l2 Hn Hm.
  pose proof (UCharArray.full_merge_to_full x n (n+m) l1 l2 ltac:(lia)) as H.
  replace (n + m - n) with m in H by lia.
  unfold StoreUCharAsElement.sizeA in H. rewrite sizeof_uchar in H.
  replace (n * 1) with n in H by lia. exact H.
Qed.

(* row-wise zip of two slice contents (widths w1, w2): row i = row i of V1 ++ row i of V2 *)
Fixpoint rv_zip_rows (w1 w2 : Z) (n : nat) (V1 V2 : list Z) : list Z :=
  match n with
  | O => nil
  | S k => firstn (Z.to_nat w1) V1 ++ firstn (Z.to_nat w2) V2 ++
           rv_zip_rows w1 w2 k (skipn (Z.to_nat w1) V1) (skipn (Z.to_nat w2) V2)
  end.
Lemma rv_zip_rows_length : forall n w1 w2 V1 V2, 0 <= w1 -> 0 <= w2 ->
  length V1 = (Z.to_nat w1 * n)%nat -> length V2 = (Z.to_nat w2 * n)%nat ->
  length (rv_zip_rows w1 w2 n V1 V2) = ((Z.to_nat w1 + Z.to_nat w2) * n)%nat.
Proof.
  induction n; intros w1 w2 V1 V2 H1 H2 L1 L2; simpl; [rewrite Nat.mul_0_r; reflexivity|].
  assert (M1 : Nat.min (Z.to_nat w1) (length V1) = Z.to_nat w1) by (rewrite L1; apply Nat.min_l; nia).
  assert (M2 : Nat.min (Z.to_nat w2) (length V2) = Z.to_nat w2) by (rewrite L2; apply Nat.min_l; nia).
  rewrite !length_app, !length_firstn, M1, M2.
  rewrite IHn by (try assumption; rewrite length_skipn; rewrite ?L1, ?L2; nia).
  nia.
Qed.

(* two slice resources with equal stride and adjacent bases p, p+w1 merge into one resource of width w1+w2 *)
Lemma rv_sliced_merge_nat : forall n p s w1 w2 V1 V2, 0 <= w1 -> 0 <= w2 ->
  length V1 = (Z.to_nat w1 * n)%nat -> length V2 = (Z.to_nat w2 * n)%nat ->
  rv_sliced_full_nat p s w1 n V1 ** rv_sliced_full_nat (p + w1) s w2 n V2 |--
  rv_sliced_full_nat p s (w1 + w2) n (rv_zip_rows w1 w2 n V1 V2).
Proof.
  induction n; intros p s w1 w2 V1 V2 H1 H2 L1 L2; simpl; [entailer!|].
  assert (LA : length (firstn (Z.to_nat w1) V1) = Z.to_nat w1) by (rewrite length_firstn; rewrite L1; apply Nat.min_l; nia).
  assert (LB : length (firstn (Z.to_nat w2) V2) = Z.to_nat w2) by (rewrite length_firstn; rewrite L2; apply Nat.min_l; nia).
  destruct (rv_firstn_skipn_app3 (firstn (Z.to_nat w1) V1) (firstn (Z.to_nat w2) V2)
              (rv_zip_rows w1 w2 n (skipn (Z.to_nat w1) V1) (skipn (Z.to_nat w2) V2)) (Z.to_nat (w1 + w2))
              ltac:(rewrite LA, LB; lia)) as [F S'].
  rewrite F, S'.
  assert (IH' := IHn (p + s) s w1 w2 (skipn (Z.to_nat w1) V1) (skipn (Z.to_nat w2) V2) H1 H2
                  ltac:(rewrite length_skipn; rewrite L1; nia) ltac:(rewrite length_skipn; rewrite L2; nia)).
  replace (p + w1 + s) with (p + s + w1) by lia.
  eapply derivable1_trans; [apply rv_sep4|].
  apply derivable1_sepcon_mono; [apply rv_uchar_merge; lia|exact IH'].
Qed.

(* when the stride equals the slice width the slices tile a contiguous block *)
Lemma rv_sliced_contig_nat : forall n p w V, 0 <= w -> length V = (Z.to_nat w * n)%nat ->
  rv_sliced_full_nat p w w n V |-- UCharArray.full p (w * Z.of_nat n) V.
Proof.
  induction n; intros p w V Hw LV.
  - simpl. rewrite Nat.mul_0_r in LV. apply length_zero_iff_nil in LV. subst V.
    replace (w * Z.of_nat 0) with 0 by (simpl; lia).
    rewrite UCharArray.full_empty. entailer!.
  - simpl rv_sliced_full_nat.
    assert (LA : length (skipn (Z.to_nat w) V) = (Z.to_nat w * n)%nat) by (rewrite length_skipn, LV; nia).
    assert (LF : length (firstn (Z.to_nat w) V) = Z.to_nat w) by (rewrite length_firstn, LV; apply Nat.min_l; nia).
    eapply derivable1_trans.
    { apply derivable1_sepcon_mono; [entailer!|apply (IHn (p + w) w (skipn (Z.to_nat w) V) Hw LA)]. }
    eapply derivable1_trans; [apply rv_uchar_merge; [lia|nia]|].
    rewrite firstn_skipn.
    replace (w + w * Z.of_nat n) with (w * Z.of_nat (S n)) by (rewrite Nat2Z.inj_succ; lia).
    entailer!.
Qed.

(* ---- eight 8-byte-slice resources of one x8-packw tile (bases b + 8n, stride 64) -> one contiguous 64*vl byte block *)
Definition rv_join8_zip (n : nat) (V0 V1 V2 V3 V4 V5 V6 V7 : list Z) : list Z :=
  rv_zip_rows 32 32 n (rv_zip_rows 16 16 n (rv_zip_rows 8 8 n V0 V1) (rv_zip_rows 8 8 n V2 V3))
                      (rv_zip_rows 16 16 n (rv_zip_rows 8 8 n V4 V5) (rv_zip_rows 8 8 n V6 V7)).
Lemma rv_sep8 : forall (a0 a1 a2 a3 a4 a5 a6 a7 : Assertion),
  a0 ** (a1 ** (a2 ** (a3 ** (a4 ** (a5 ** (a6 ** a7)))))) |--
  (a0 ** a1) ** ((a2 ** a3) ** ((a4 ** a5) ** (a6 ** a7))).
Proof. intros. entailer!. Qed.
Lemma rv_sep_merge4 : forall (a b c d : Assertion), (a ** (b ** (c ** d))) |-- ((a ** b) ** (c ** d)).
Proof. intros. entailer!. Qed.
Lemma rv_sliced_join8_nat : forall n b V0 V1 V2 V3 V4 V5 V6 V7,
  length V0 = (8 * n)%nat -> length V1 = (8 * n)%nat -> length V2 = (8 * n)%nat -> length V3 = (8 * n)%nat ->
  length V4 = (8 * n)%nat -> length V5 = (8 * n)%nat -> length V6 = (8 * n)%nat -> length V7 = (8 * n)%nat ->
  rv_sliced_full_nat b 64 8 n V0 ** (rv_sliced_full_nat (b+8) 64 8 n V1 ** (rv_sliced_full_nat (b+16) 64 8 n V2 **
    (rv_sliced_full_nat (b+24) 64 8 n V3 ** (rv_sliced_full_nat (b+32) 64 8 n V4 ** (rv_sliced_full_nat (b+40) 64 8 n V5 **
    (rv_sliced_full_nat (b+48) 64 8 n V6 ** rv_sliced_full_nat (b+56) 64 8 n V7)))))) |--
  UCharArray.full b (64 * Z.of_nat n) (rv_join8_zip n V0 V1 V2 V3 V4 V5 V6 V7).
Proof.
  intros n b V0 V1 V2 V3 V4 V5 V6 V7 L0 L1 L2 L3 L4 L5 L6 L7.
  set (Z01 := rv_zip_rows 8 8 n V0 V1). set (Z23 := rv_zip_rows 8 8 n V2 V3).
  set (Z45 := rv_zip_rows 8 8 n V4 V5). set (Z67 := rv_zip_rows 8 8 n V6 V7).
  assert (LZ01 : length Z01 = (16 * n)%nat) by (subst Z01; rewrite rv_zip_rows_length; simpl; lia).
  assert (LZ23 : length Z23 = (16 * n)%nat) by (subst Z23; rewrite rv_zip_rows_length; simpl; lia).
  assert (LZ45 : length Z45 = (16 * n)%nat) by (subst Z45; rewrite rv_zip_rows_length; simpl; lia).
  assert (LZ67 : length Z67 = (16 * n)%nat) by (subst Z67; rewrite rv_zip_rows_length; simpl; lia).
  set (Z0123 := rv_zip_rows 16 16 n Z01 Z23). set (Z4567 := rv_zip_rows 16 16 n Z45 Z67).
  assert (LZ0123 : length Z0123 = (32 * n)%nat) by (subst Z0123; rewrite rv_zip_rows_length; simpl; lia).
  assert (LZ4567 : length Z4567 = (32 * n)%nat) by (subst Z4567; rewrite rv_zip_rows_length; simpl; lia).
  set (Zf := rv_zip_rows 32 32 n Z0123 Z4567).
  assert (LZf : length Zf = (64 * n)%nat) by (subst Zf; rewrite rv_zip_rows_length; simpl; lia).
  assert (M01 := rv_sliced_merge_nat n b 64 8 8 V0 V1 ltac:(lia) ltac:(lia) ltac:(simpl; lia) ltac:(simpl; lia)).
  assert (M23 := rv_sliced_merge_nat n (b+16) 64 8 8 V2 V3 ltac:(lia) ltac:(lia) ltac:(simpl; lia) ltac:(simpl; lia)).
  assert (M45 := rv_sliced_merge_nat n (b+32) 64 8 8 V4 V5 ltac:(lia) ltac:(lia) ltac:(simpl; lia) ltac:(simpl; lia)).
  assert (M67 := rv_sliced_merge_nat n (b+48) 64 8 8 V6 V7 ltac:(lia) ltac:(lia) ltac:(simpl; lia) ltac:(simpl; lia)).
  replace (b + 16 + 8) with (b + 24) in M23 by lia.
  replace (b + 32 + 8) with (b + 40) in M45 by lia.
  replace (b + 48 + 8) with (b + 56) in M67 by lia.
  replace (8 + 8) with 16 in M01, M23, M45, M67 by lia.
  assert (M0123 := rv_sliced_merge_nat n b 64 16 16 Z01 Z23 ltac:(lia) ltac:(lia) ltac:(simpl; lia) ltac:(simpl; lia)).
  assert (M4567 := rv_sliced_merge_nat n (b+32) 64 16 16 Z45 Z67 ltac:(lia) ltac:(lia) ltac:(simpl; lia) ltac:(simpl; lia)).
  replace (b + 32 + 16) with (b + 48) in M4567 by lia.
  replace (16 + 16) with 32 in M0123, M4567 by lia.
  assert (Mf := rv_sliced_merge_nat n b 64 32 32 Z0123 Z4567 ltac:(lia) ltac:(lia) ltac:(simpl; lia) ltac:(simpl; lia)).
  replace (b + 32) with (b + 32) in Mf by lia.
  replace (32 + 32) with 64 in Mf by lia.
  assert (Mc := rv_sliced_contig_nat n b 64 Zf ltac:(lia) ltac:(simpl; lia)).
  eapply derivable1_trans; [apply rv_sep8|].
  eapply derivable1_trans.
  { apply derivable1_sepcon_mono; [exact M01|]. apply derivable1_sepcon_mono; [exact M23|].
    apply derivable1_sepcon_mono; [exact M45|exact M67]. }
  eapply derivable1_trans; [apply rv_sep_merge4|].
  eapply derivable1_trans.
  { apply derivable1_sepcon_mono; [exact M0123|exact M4567]. }
  eapply derivable1_trans; [exact Mf|].
  exact Mc.
Qed.

(* lane formula of the row-wise zip *)
Lemma rv_zip_rows_nth : forall n w1 w2 V1 V2 q, 0 < w1 -> 0 < w2 ->
  length V1 = (Z.to_nat w1 * n)%nat -> length V2 = (Z.to_nat w2 * n)%nat -> 0 <= q < (w1 + w2) * Z.of_nat n ->
  nth (Z.to_nat q) (rv_zip_rows w1 w2 n V1 V2) 0 =
    if q mod (w1 + w2) <? w1 then nth (Z.to_nat (w1 * (q / (w1 + w2)) + q mod (w1 + w2))) V1 0
    else nth (Z.to_nat (w2 * (q / (w1 + w2)) + (q mod (w1 + w2) - w1))) V2 0.
Proof.
  induction n; intros w1 w2 V1 V2 q Hw1 Hw2 L1 L2 Hq; [nia|].
  assert (LA : length (firstn (Z.to_nat w1) V1) = Z.to_nat w1) by (rewrite length_firstn, L1; apply Nat.min_l; nia).
  assert (LB : length (firstn (Z.to_nat w2) V2) = Z.to_nat w2) by (rewrite length_firstn, L2; apply Nat.min_l; nia).
  simpl rv_zip_rows.
  destruct (Z_lt_dec q (w1 + w2)) as [Hd|Hd].
  - rewrite (Z.div_small q (w1 + w2)) by lia. rewrite (Z.mod_small q (w1 + w2)) by lia.
    destruct (Z_lt_dec q w1) as [H1|H1].
    + replace (q <? w1) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite app_nth1 by (rewrite LA; lia).
      rewrite nth_firstn by lia.
      f_equal. lia.
    + replace (q <? w1) with false by (symmetry; apply Z.ltb_ge; lia).
      rewrite app_nth2 by (rewrite LA; lia). rewrite LA.
      rewrite app_nth1 by (rewrite LB; lia).
      rewrite nth_firstn by lia.
      f_equal. lia.
  - assert (Hr : (q - (w1 + w2)) mod (w1 + w2) = q mod (w1 + w2)).
    { replace (q - (w1 + w2)) with (q + (-1) * (w1 + w2)) by lia. apply Z.mod_add. lia. }
    assert (Hq' : (q - (w1 + w2)) / (w1 + w2) = q / (w1 + w2) - 1).
    { replace (q - (w1 + w2)) with (q + (-1) * (w1 + w2)) by lia. rewrite Z.div_add by lia. lia. }
    assert (Hlt : 0 <= q mod (w1 + w2) < w1 + w2) by (apply Z.mod_pos_bound; lia).
    rewrite app_nth2 by (rewrite LA; lia). rewrite LA.
    rewrite app_nth2 by (rewrite LB; lia). rewrite LB.
    assert (Hidx : (Z.to_nat q - Z.to_nat w1 - Z.to_nat w2)%nat = Z.to_nat (q - (w1 + w2))) by lia.
    rewrite Hidx.
    assert (IH := IHn w1 w2 (skipn (Z.to_nat w1) V1) (skipn (Z.to_nat w2) V2) (q - (w1 + w2)) Hw1 Hw2
                    ltac:(rewrite length_skipn, L1; nia) ltac:(rewrite length_skipn, L2; nia)
                    ltac:(rewrite Nat2Z.inj_succ in Hq; nia)).
    assert (Ht : 1 <= q / (w1 + w2)) by (apply Z.div_le_lower_bound; lia).
    assert (P1 : 0 <= w1 * (q / (w1 + w2) - 1)) by (apply Z.mul_nonneg_nonneg; lia).
    assert (P2 : 0 <= w2 * (q / (w1 + w2) - 1)) by (apply Z.mul_nonneg_nonneg; lia).
    rewrite IH, Hr, Hq'.
    rewrite !nth_skipn.
    set (t := q / (w1 + w2)) in *. set (r := q mod (w1 + w2)) in *.
    destruct (r <? w1) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; f_equal; rewrite ?Z.mul_sub_distr_l; lia.
Qed.

(* row / offset form: row i, offset r < w1 + w2 (no division in the statement) *)
Lemma rv_zip_rows_nth_i : forall n w1 w2 V1 V2 i r, 0 < w1 -> 0 < w2 ->
  length V1 = (Z.to_nat w1 * n)%nat -> length V2 = (Z.to_nat w2 * n)%nat -> 0 <= i < Z.of_nat n -> 0 <= r < w1 + w2 ->
  nth (Z.to_nat ((w1 + w2) * i + r)) (rv_zip_rows w1 w2 n V1 V2) 0 =
    if r <? w1 then nth (Z.to_nat (w1 * i + r)) V1 0 else nth (Z.to_nat (w2 * i + (r - w1))) V2 0.
Proof.
  intros n w1 w2 V1 V2 i r Hw1 Hw2 L1 L2 Hi Hr.
  assert (E1 : ((w1 + w2) * i + r) mod (w1 + w2) = r).
  { rewrite Z.add_comm, Z.mul_comm, Z.mod_add by lia. apply Z.mod_small. lia. }
  assert (E2 : ((w1 + w2) * i + r) / (w1 + w2) = i).
  { rewrite Z.add_comm, Z.mul_comm, Z.div_add by lia. rewrite (Z.div_small r) by lia. lia. }
  rewrite rv_zip_rows_nth by (try assumption; nia).
  rewrite E1, E2. reflexivity.
Qed.
(* same, with the literal row width d and nat widths k1 k2 supplied (for automation with numerals) *)
Lemma rv_zip_rows_nth_k : forall n w1 w2 d k1 k2 V1 V2 i r, d = w1 + w2 -> Z.of_nat k1 = w1 -> Z.of_nat k2 = w2 ->
  0 < w1 -> 0 < w2 -> length V1 = (k1 * n)%nat -> length V2 = (k2 * n)%nat -> 0 <= i < Z.of_nat n -> 0 <= r < d ->
  nth (Z.to_nat (d * i + r)) (rv_zip_rows w1 w2 n V1 V2) 0 =
    if r <? w1 then nth (Z.to_nat (w1 * i + r)) V1 0 else nth (Z.to_nat (w2 * i + (r - w1))) V2 0.
Proof.
  intros n w1 w2 d k1 k2 V1 V2 i r Hd H1 H2 Hw1 Hw2 L1 L2 Hi Hr. subst w1 w2 d.
  apply rv_zip_rows_nth_i; [assumption|assumption|rewrite Nat2Z.id; assumption|rewrite Nat2Z.id; assumption|assumption|assumption].
Qed.

(* pointwise form of the joined content: byte j of slice i of block k of the tile is byte j of slice i of V_k *)
Lemma rv_join8_zip_nth : forall n V0 V1 V2 V3 V4 V5 V6 V7 i k j,
  length V0 = (8 * n)%nat -> length V1 = (8 * n)%nat -> length V2 = (8 * n)%nat -> length V3 = (8 * n)%nat ->
  length V4 = (8 * n)%nat -> length V5 = (8 * n)%nat -> length V6 = (8 * n)%nat -> length V7 = (8 * n)%nat ->
  0 <= i < Z.of_nat n -> 0 <= k < 8 -> 0 <= j < 8 ->
  nth (Z.to_nat (64 * i + (8 * k + j))) (rv_join8_zip n V0 V1 V2 V3 V4 V5 V6 V7) 0 =
  nth (Z.to_nat (8 * i + j)) (nth (Z.to_nat k) [V0; V1; V2; V3; V4; V5; V6; V7] nil) 0.
Proof.
  intros n V0 V1 V2 V3 V4 V5 V6 V7 i k j L0 L1 L2 L3 L4 L5 L6 L7 Hi Hk Hj.
  assert (LZ01 : length (rv_zip_rows 8 8 n V0 V1) = (16 * n)%nat) by (rewrite rv_zip_rows_length; simpl; lia).
  assert (LZ23 : length (rv_zip_rows 8 8 n V2 V3) = (16 * n)%nat) by (rewrite rv_zip_rows_length; simpl; lia).
  assert (LZ45 : length (rv_zip_rows 8 8 n V4 V5) = (16 * n)%nat) by (rewrite rv_zip_rows_length; simpl; lia).
  assert (LZ67 : length (rv_zip_rows 8 8 n V6 V7) = (16 * n)%nat) by (rewrite rv_zip_rows_length; simpl; lia).
  assert (LZ0123 : length (rv_zip_rows 16 16 n (rv_zip_rows 8 8 n V0 V1) (rv_zip_rows 8 8 n V2 V3)) = (32 * n)%nat)
    by (rewrite rv_zip_rows_length; simpl; lia).
  assert (LZ4567 : length (rv_zip_rows 16 16 n (rv_zip_rows 8 8 n V4 V5) (rv_zip_rows 8 8 n V6 V7)) = (32 * n)%nat)
    by (rewrite rv_zip_rows_length; simpl; lia).
  rewrite (rv_nth8 V0 V1 V2 V3 V4 V5 V6 V7 k Hk).
  unfold rv_join8_zip.
  repeat (
    first
    [ match goal with
      | |- context [nth (Z.to_nat (?d * ?i' + ?r')) (rv_zip_rows ?w1 ?w2 ?n' ?V1' ?V2') 0] =>
          let k1 := eval cbv in (Z.to_nat w1) in
          let k2 := eval cbv in (Z.to_nat w2) in
          rewrite (rv_zip_rows_nth_k n' w1 w2 d k1 k2 V1' V2' i' r') by lia
      end
    | match goal with
      | |- context [if ?c then _ else _] => destruct c eqn:?E
      end;
      repeat match goal with
      | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
      | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
      | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
      | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
      end ]).
  all: first [exfalso; lia | f_equal; lia].
Qed.

(* ---- Z-form entry points used by callers (lengths as Zlength facts, as delivered by Zlength_vsseg) *)
From AUXLib Require Import ListLib.
Lemma rv_length_of_Zlength : forall (V : list Z) m, 0 <= m -> Zlength V = 8 * m -> length V = (8 * Z.to_nat m)%nat.
Proof. intros V m Hm H. rewrite Zlength_correct in H. lia. Qed.
Lemma rv_sliced_join8 : forall b vl V0 V1 V2 V3 V4 V5 V6 V7, 0 <= vl ->
  Zlength V0 = 8 * vl -> Zlength V1 = 8 * vl -> Zlength V2 = 8 * vl -> Zlength V3 = 8 * vl ->
  Zlength V4 = 8 * vl -> Zlength V5 = 8 * vl -> Zlength V6 = 8 * vl -> Zlength V7 = 8 * vl ->
  rv_sliced_full b 64 vl 8 V0 ** (rv_sliced_full (b+8) 64 vl 8 V1 ** (rv_sliced_full (b+16) 64 vl 8 V2 **
    (rv_sliced_full (b+24) 64 vl 8 V3 ** (rv_sliced_full (b+32) 64 vl 8 V4 ** (rv_sliced_full (b+40) 64 vl 8 V5 **
    (rv_sliced_full (b+48) 64 vl 8 V6 ** rv_sliced_full (b+56) 64 vl 8 V7)))))) |--
  UCharArray.full b (64 * vl) (rv_join8_zip (Z.to_nat vl) V0 V1 V2 V3 V4 V5 V6 V7).
Proof.
  intros b vl V0 V1 V2 V3 V4 V5 V6 V7 Hvl Z0 Z1 Z2 Z3 Z4 Z5 Z6 Z7. unfold rv_sliced_full.
  pose proof (rv_sliced_join8_nat (Z.to_nat vl) b V0 V1 V2 V3 V4 V5 V6 V7
    (rv_length_of_Zlength _ _ Hvl Z0) (rv_length_of_Zlength _ _ Hvl Z1) (rv_length_of_Zlength _ _ Hvl Z2) (rv_length_of_Zlength _ _ Hvl Z3)
    (rv_length_of_Zlength _ _ Hvl Z4) (rv_length_of_Zlength _ _ Hvl Z5) (rv_length_of_Zlength _ _ Hvl Z6) (rv_length_of_Zlength _ _ Hvl Z7)) as H.
  rewrite Z2Nat.id in H by lia. exact H.
Qed.
Lemma rv_join8_zip_length : forall n V0 V1 V2 V3 V4 V5 V6 V7,
  length V0 = (8 * n)%nat -> length V1 = (8 * n)%nat -> length V2 = (8 * n)%nat -> length V3 = (8 * n)%nat ->
  length V4 = (8 * n)%nat -> length V5 = (8 * n)%nat -> length V6 = (8 * n)%nat -> length V7 = (8 * n)%nat ->
  length (rv_join8_zip n V0 V1 V2 V3 V4 V5 V6 V7) = (64 * n)%nat.
Proof.
  intros n V0 V1 V2 V3 V4 V5 V6 V7 L0 L1 L2 L3 L4 L5 L6 L7.
  assert (LZ01 : length (rv_zip_rows 8 8 n V0 V1) = (16 * n)%nat) by (rewrite rv_zip_rows_length; simpl; lia).
  assert (LZ23 : length (rv_zip_rows 8 8 n V2 V3) = (16 * n)%nat) by (rewrite rv_zip_rows_length; simpl; lia).
  assert (LZ45 : length (rv_zip_rows 8 8 n V4 V5) = (16 * n)%nat) by (rewrite rv_zip_rows_length; simpl; lia).
  assert (LZ67 : length (rv_zip_rows 8 8 n V6 V7) = (16 * n)%nat) by (rewrite rv_zip_rows_length; simpl; lia).
  assert (LZ0123 : length (rv_zip_rows 16 16 n (rv_zip_rows 8 8 n V0 V1) (rv_zip_rows 8 8 n V2 V3)) = (32 * n)%nat)
    by (rewrite rv_zip_rows_length; simpl; lia).
  assert (LZ4567 : length (rv_zip_rows 16 16 n (rv_zip_rows 8 8 n V4 V5) (rv_zip_rows 8 8 n V6 V7)) = (32 * n)%nat)
    by (rewrite rv_zip_rows_length; simpl; lia).
  unfold rv_join8_zip. rewrite rv_zip_rows_length; simpl; lia.
Qed.
Lemma Zlength_rv_join8_zip : forall vl V0 V1 V2 V3 V4 V5 V6 V7, 0 <= vl ->
  Zlength V0 = 8 * vl -> Zlength V1 = 8 * vl -> Zlength V2 = 8 * vl -> Zlength V3 = 8 * vl ->
  Zlength V4 = 8 * vl -> Zlength V5 = 8 * vl -> Zlength V6 = 8 * vl -> Zlength V7 = 8 * vl ->
  Zlength (rv_join8_zip (Z.to_nat vl) V0 V1 V2 V3 V4 V5 V6 V7) = 64 * vl.
Proof.
  intros vl V0 V1 V2 V3 V4 V5 V6 V7 Hvl Z0 Z1 Z2 Z3 Z4 Z5 Z6 Z7.
  pose proof (rv_join8_zip_length (Z.to_nat vl) V0 V1 V2 V3 V4 V5 V6 V7
    (rv_length_of_Zlength _ _ Hvl Z0) (rv_length_of_Zlength _ _ Hvl Z1) (rv_length_of_Zlength _ _ Hvl Z2) (rv_length_of_Zlength _ _ Hvl Z3)
    (rv_length_of_Zlength _ _ Hvl Z4) (rv_length_of_Zlength _ _ Hvl Z5) (rv_length_of_Zlength _ _ Hvl Z6) (rv_length_of_Zlength _ _ Hvl Z7)) as H.
  rewrite Zlength_correct, H. lia.
Qed.
(* lane form of the joined block: byte j of slice i of tile column k is byte j of slice i of V_k *)
Lemma rv_join8_zip_lane : forall vl V0 V1 V2 V3 V4 V5 V6 V7 i k j, 0 <= vl ->
  Zlength V0 = 8 * vl -> Zlength V1 = 8 * vl -> Zlength V2 = 8 * vl -> Zlength V3 = 8 * vl ->
  Zlength V4 = 8 * vl -> Zlength V5 = 8 * vl -> Zlength V6 = 8 * vl -> Zlength V7 = 8 * vl ->
  0 <= i < vl -> 0 <= k < 8 -> 0 <= j < 8 ->
  Znth (64 * i + (8 * k + j)) (rv_join8_zip (Z.to_nat vl) V0 V1 V2 V3 V4 V5 V6 V7) 0 =
  Znth (8 * i + j) (Znth k [V0; V1; V2; V3; V4; V5; V6; V7] nil) 0.
Proof.
  intros vl V0 V1 V2 V3 V4 V5 V6 V7 i k j Hvl Z0 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Hi Hk Hj.
  unfold Znth.
  apply (rv_join8_zip_nth (Z.to_nat vl) V0 V1 V2 V3 V4 V5 V6 V7 i k j
    (rv_length_of_Zlength _ _ Hvl Z0) (rv_length_of_Zlength _ _ Hvl Z1) (rv_length_of_Zlength _ _ Hvl Z2) (rv_length_of_Zlength _ _ Hvl Z3)
    (rv_length_of_Zlength _ _ Hvl Z4) (rv_length_of_Zlength _ _ Hvl Z5) (rv_length_of_Zlength _ _ Hvl Z6) (rv_length_of_Zlength _ _ Hvl Z7)).
  - rewrite Z2Nat.id by lia. lia.
  - assumption.
  - assumption.
Qed.
