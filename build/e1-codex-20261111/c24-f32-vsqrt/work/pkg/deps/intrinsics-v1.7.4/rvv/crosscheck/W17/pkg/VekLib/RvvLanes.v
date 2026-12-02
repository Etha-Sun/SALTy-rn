(* Shared RVV lane algebra (VLEN-independent): functional model of the RVV intrinsic contracts of the s8/u8
   rmin/rmax/rminmax packages.  Vectors are lists of Z (lanes).
   vmax_tu_list/vmin_tu_list vl M Y : lane j < vl -> zmax/zmin(M[j],Y[j]); lane j >= vl -> M[j] (tail-undisturbed;
   the maskedoff operand is the first source operand, as the contract requires).
   mx_inv/mn_inv P vl V : every lane V[0,vl) is an element of the consumed prefix P and every element of P is
   dominated by some lane (max: P[i] <= V[j]; min: V[j] <= P[i]).
   vsetvl_rel : RVV 1.0 vsetvl e8m8 three-section non-deterministic model. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic.
From VekLib Require Import Vspec.
Import Snaive_C_Rules64.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Definition vsetvl_rel (N avl vl : Z) : Prop :=
  (avl <= N /\ vl = avl) \/
  (N < avl /\ avl < 2 * N /\ avl <= 2 * vl /\ vl <= N) \/
  (2 * N <= avl /\ vl = N).

Definition vl_room (N batch vl0 : Z) : Prop := batch <= vl0 \/ vl0 = N.

Lemma zmax_choice : forall a b, zmax a b = a \/ zmax a b = b.
Proof. intros. unfold zmax. lia. Qed.
Lemma zmin_choice : forall a b, zmin a b = a \/ zmin a b = b.
Proof. intros. unfold zmin. lia. Qed.

Ltac zl_of l :=
  match goal with
  | |- context[CharArray.full ?p ?n l] => prop_apply (CharArray.full_Zlength p n l)
  | |- context[UCharArray.full ?p ?n l] => prop_apply (UCharArray.full_Zlength p n l)
  end.

Lemma rv_sublist_0_0 : forall (l : list Z), sublist 0 0 l = nil.
Proof. intros; unfold sublist; simpl; reflexivity. Qed.

Lemma rv_sublist_snoc : forall (l : list Z) i n,
  Zlength l = n -> 0 <= i < n -> sublist 0 (i + 1) l = sublist 0 i l ++ [Znth i l 0].
Proof.
  intros. rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia. reflexivity.
Qed.

Lemma rv_sublist_cons : forall (l : list Z) i n,
  n <= Zlength l -> 0 <= i < n -> sublist i n l = Znth i l 0 :: sublist (i + 1) n l.
Proof.
  intros. rewrite (sublist_split i n (i + 1) l) by lia.
  rewrite (sublist_single 0 i l) by lia. reflexivity.
Qed.

Lemma rv_Zlength_sub0 : forall (l : list Z) i n, Zlength l = n -> 0 <= i <= n -> Zlength (sublist 0 i l) = i.
Proof. intros. rewrite Zlength_sublist by lia. lia. Qed.

Lemma rv_copy_init : forall (V W : list Z) n, Zlength W = n -> W = sublist 0 0 V ++ sublist 0 n W.
Proof.
  intros. rewrite rv_sublist_0_0. simpl. symmetry. apply sublist_self. lia.
Qed.

Lemma rv_copy_step : forall (V W : list Z) n i,
  Zlength V = n -> n <= Zlength W -> 0 <= i < n ->
  replace_Znth i (Znth i V 0) (sublist 0 i V ++ sublist i n W) = sublist 0 (i + 1) V ++ sublist (i + 1) n W.
Proof.
  intros.
  rewrite (rv_sublist_snoc V i n) by auto.
  rewrite (rv_sublist_cons W i n) by auto.
  pose proof (rv_Zlength_sub0 V i n H ltac:(lia)) as HL.
  rewrite replace_Znth_app_r by lia.
  rewrite replace_Znth_nothing by lia.
  rewrite HL. replace (i - i) with 0 by lia.
  rewrite <- app_assoc. simpl. reflexivity.
Qed.

Lemma rv_copy_final : forall (V W : list Z) n, Zlength V = n -> sublist 0 n V ++ sublist n n W = V.
Proof.
  intros.
  assert (sublist n n W = nil) by (unfold sublist; rewrite skipn_all2; auto; rewrite length_firstn; lia).
  rewrite H0, app_nil_r. apply sublist_self. lia.
Qed.

Lemma rv_copy_len : forall (V W : list Z) n i,
  Zlength V = n -> 0 <= i < n -> Zlength (sublist 0 i V ++ sublist i n W) = n -> n <= Zlength W.
Proof.
  intros.
  rewrite Zlength_app in H1. rewrite (rv_Zlength_sub0 V i n) in H1 by lia.
  rewrite Zlength_sublist' in H1. rewrite Zlength_correct. zify. lia.
Qed.

Lemma rv_Znth_nil : forall i, Znth i (@nil Z) 0 = 0.
Proof. intros. unfold Znth. destruct (Z.to_nat i); reflexivity. Qed.

Lemma rv_Znth_tl : forall (Y : list Z) i, i > 0 -> Znth (i - 1) (tl Y) 0 = Znth i Y 0.
Proof.
  intros Y i H. destruct Y as [|y Y']; simpl.
  - rewrite !rv_Znth_nil. reflexivity.
  - rewrite Znth_cons by lia. reflexivity.
Qed.

Lemma rv_vsetvl_le : forall N avl vl, 0 < avl -> vsetvl_rel N avl vl -> vl <= N.
Proof. intros N avl vl H H1. unfold vsetvl_rel in H1. lia. Qed.

Lemma rv_room_init : forall N avl vl, 0 <= avl -> vsetvl_rel N avl vl -> vl_room N (avl - vl) vl.
Proof. intros N avl vl H0 H1. unfold vsetvl_rel in H1. unfold vl_room. lia. Qed.

Lemma rv_room_step : forall N b v0 r, vl_room N b v0 -> 1 <= r -> vl_room N (b - r) v0.
Proof. intros N b v0 r H Hr. unfold vl_room in *. lia. Qed.

Lemma rv_room_le : forall N b v0 r, vl_room N b v0 -> r <= b -> r <= N -> r <= v0.
Proof. intros N b v0 r H Hb Hn. unfold vl_room in *. lia. Qed.

Lemma rv_sub_sub : forall (l : list Z) a b c d,
  0 <= a <= b -> 0 <= c -> b + c <= d -> d <= Zlength l ->
  sublist a b (sublist c d l) = sublist (a + c) (b + c) l.
Proof.
  intros l a b c d Ha Hc Hbc Hd.
  apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite !Zlength_sublist by (try rewrite Zlength_sublist; lia). lia.
  - intros i Hi.
    rewrite Zlength_sublist in Hi by (try rewrite Zlength_sublist; lia).
    rewrite !Znth_sublist by (try rewrite Zlength_sublist; lia).
    f_equal. lia.
Qed.

Lemma rv_chunk : forall (A : list Z) bp batch r,
  0 <= r -> r <= batch -> batch <= bp -> Zlength A = bp ->
  sublist 0 (bp - batch) A ++ sublist 0 r (sublist (bp - batch) bp A) = sublist 0 (bp - batch + r) A.
Proof.
  intros A bp batch r Hr Hb Hbp HA.
  rewrite (rv_sub_sub A 0 r (bp - batch) bp) by lia.
  rewrite (sublist_split 0 (bp - batch + r) (bp - batch) A) by lia.
  replace (0 + (bp - batch)) with (bp - batch) by lia.
  replace (r + (bp - batch)) with (bp - batch + r) by lia.
  reflexivity.
Qed.

Lemma rv_sublist_end : forall (A : list Z) n, Zlength A = n -> sublist n n A = nil.
Proof.
  intros A n H. pose proof (Zlength_nonneg A).
  assert (HL : Zlength (sublist n n A) = 0) by (rewrite Zlength_sublist by lia; lia).
  destruct (sublist n n A) as [|x t] eqn:E; [reflexivity|].
  rewrite Zlength_cons in HL. pose proof (Zlength_nonneg t). lia.
Qed.

(* ======== max ======== *)
Fixpoint vmax_tu_list (vl : Z) (M Y : list Z) : list Z :=
  match M with
  | nil => nil
  | m :: M' => (if Z_lt_dec 0 vl then zmax m (hd 0 Y) else m) :: vmax_tu_list (vl - 1) M' (tl Y)
  end.

Definition mx_inv (P : list Z) (vl0 : Z) (V : list Z) : Prop :=
  (forall j, 0 <= j < vl0 -> exists i, 0 <= i < Zlength P /\ Znth j V 0 = Znth i P 0) /\
  (forall i, 0 <= i < Zlength P -> exists j, 0 <= j < vl0 /\ Znth i P 0 <= Znth j V 0).

Lemma rv_vmax_Zlength : forall (M Y : list Z) vl, Zlength (vmax_tu_list vl M Y) = Zlength M.
Proof.
  intros Ml. induction Ml as [|a Ml' IHMl]; intros; simpl.
  - reflexivity.
  - rewrite !Zlength_cons, IHMl. reflexivity.
Qed.

Lemma rv_vmax_Znth : forall (M Y : list Z) vl i, 0 <= i < Zlength M ->
  Znth i (vmax_tu_list vl M Y) 0 = if Z_lt_dec i vl then zmax (Znth i M 0) (Znth i Y 0) else Znth i M 0.
Proof.
  intros Ml. induction Ml as [|m M' IH]; intros Y vl i Hi.
  - rewrite Zlength_nil in Hi. lia.
  - rewrite Zlength_cons in Hi. simpl.
    destruct (Z.eq_dec i 0) as [->|Hne].
    + rewrite !Znth0_cons.
      destruct Y as [|y Y']; simpl; rewrite ?Znth0_cons.
      * destruct (Z_lt_dec 0 vl), (Z_lt_dec 0 vl); try lia; reflexivity.
      * destruct (Z_lt_dec 0 vl); reflexivity.
    + assert (Hpos : i > 0) by lia.
      rewrite !Znth_cons by lia.
      rewrite (IH (tl Y) (vl - 1) (i - 1)) by lia.
      rewrite (rv_Znth_tl Y i) by lia.
      destruct (Z_lt_dec (i - 1) (vl - 1)), (Z_lt_dec i vl); try lia; reflexivity.
Qed.

Lemma rv_rmax_fold_app : forall (l1 l2 : list Z) acc, rmax_fold acc (l1 ++ l2) = rmax_fold (rmax_fold acc l1) l2.
Proof. induction l1; intros; simpl.
  - reflexivity.
  - apply IHl1.
Qed.

Lemma rv_fold_step_max : forall (V : list Z) init i n,
  Zlength V = n -> 0 <= i < n ->
  rmax_fold init (sublist 0 (i + 1) V) = zmax (rmax_fold init (sublist 0 i V)) (Znth i V 0).
Proof.
  intros. rewrite (rv_sublist_snoc V i n) by auto.
  rewrite rv_rmax_fold_app. reflexivity.
Qed.

Lemma rv_vmax_step : forall (M Y : list Z) vl i n,
  Zlength M = n -> 0 <= i < n ->
  sublist 0 (i + 1) (vmax_tu_list vl M Y) =
  sublist 0 i (vmax_tu_list vl M Y) ++ [if Z_lt_dec i vl then zmax (Znth i M 0) (Znth i Y 0) else Znth i M 0].
Proof.
  intros Ml Y vl i n H H0.
  rewrite (rv_sublist_snoc (vmax_tu_list vl Ml Y) i n)
    by (try rewrite rv_vmax_Zlength; lia).
  rewrite rv_vmax_Znth by lia. reflexivity.
Qed.

Lemma rv_vmax_app : forall (Ml Y : list Z) vl i n x,
  Zlength Ml = n -> 0 <= i < n ->
  x = (if Z_lt_dec i vl then zmax (Znth i Ml 0) (Znth i Y 0) else Znth i Ml 0) ->
  sublist 0 (i + 1) (vmax_tu_list vl Ml Y) = sublist 0 i (vmax_tu_list vl Ml Y) ++ [x].
Proof. intros. subst x. apply rv_vmax_step with (n := n); auto. Qed.

Lemma rv_vmax_full : forall (Ml Y : list Z) vl n,
  Zlength Ml = n -> sublist 0 n (vmax_tu_list vl Ml Y) = vmax_tu_list vl Ml Y.
Proof. intros. apply sublist_self. rewrite rv_vmax_Zlength. auto. Qed.

Lemma rv_fold_ge_init_max : forall (l : list Z) init, init <= rmax_fold init l.
Proof.
  induction l as [|x t IH]; intros init; simpl.
  - lia.
  - specialize (IH (zmax init x)). unfold zmax in *. lia.
Qed.

Lemma rv_fold_ge_elem_max : forall (l : list Z) init i, 0 <= i < Zlength l -> Znth i l 0 <= rmax_fold init l.
Proof.
  induction l as [|x t IH]; intros init i Hi.
  - rewrite Zlength_nil in Hi. lia.
  - rewrite Zlength_cons in Hi. simpl.
    destruct (Z.eq_dec i 0) as [->|Hne].
    + rewrite Znth0_cons. pose proof (rv_fold_ge_init_max t (zmax init x)). unfold zmax in *. lia.
    + rewrite Znth_cons by lia. apply IH. lia.
Qed.

Lemma rv_fold_cases_max : forall (l : list Z) init,
  rmax_fold init l = init \/ exists i, 0 <= i < Zlength l /\ rmax_fold init l = Znth i l 0.
Proof.
  induction l as [|x t IH]; intros init; simpl.
  - left. reflexivity.
  - destruct (IH (zmax init x)) as [E | [i [Hi E]]].
    + destruct (zmax_choice init x) as [Hc|Hc].
      * left. rewrite E. exact Hc.
      * right. exists 0. split; [rewrite Zlength_cons; pose proof (Zlength_nonneg t); lia|].
        rewrite Znth0_cons, E. exact Hc.
    + right. exists (i + 1). split; [rewrite Zlength_cons; lia|].
      rewrite E. rewrite Znth_cons by lia. replace (i + 1 - 1) with i by lia. reflexivity.
Qed.

Lemma rv_mx_fold : forall (P V : list Z) vl init,
  0 <= vl <= Zlength V -> mx_inv P vl V ->
  rmax_fold init (sublist 0 vl V) = rmax_fold init P.
Proof.
  intros P V vl init Hvl [H1 H2].
  assert (HS : Zlength (sublist 0 vl V) = vl) by (rewrite Zlength_sublist by lia; lia).
  apply Z.le_antisymm.
  - destruct (rv_fold_cases_max (sublist 0 vl V) init) as [E | [j [Hj E]]].
    + rewrite E. apply rv_fold_ge_init_max.
    + rewrite E. rewrite HS in Hj. rewrite (Znth_sublist0 0 j vl V) by lia.
      destruct (H1 j) as [i [Hi Ei]]; [lia|].
      rewrite Ei. apply rv_fold_ge_elem_max. lia.
  - destruct (rv_fold_cases_max P init) as [E | [i [Hi E]]].
    + rewrite E. apply rv_fold_ge_init_max.
    + rewrite E. destruct (H2 i Hi) as [j [Hj Ej]].
      eapply Z.le_trans; [exact Ej|].
      rewrite <- (Znth_sublist0 0 j vl V) by lia.
      apply rv_fold_ge_elem_max. lia.
Qed.

Lemma rv_mx_base : forall (A T : list Z) r,
  0 <= r <= Zlength A -> mx_inv (sublist 0 r A) r (sublist 0 r A ++ T).
Proof.
  intros A T r Hr.
  assert (HS : Zlength (sublist 0 r A) = r) by (rewrite Zlength_sublist by lia; lia).
  split; intros j Hj.
  - exists j. split; [lia|].
    rewrite app_Znth1 by lia. reflexivity.
  - exists j. split; [lia|].
    rewrite app_Znth1 by lia. lia.
Qed.

Lemma rv_mx_step : forall (A V W : list Z) k r vl0 N,
  0 <= k -> 0 <= r -> k + r <= Zlength A -> Zlength V = N -> r <= vl0 -> vl0 <= N ->
  (forall j, 0 <= j < r -> Znth j W 0 = Znth (k + j) A 0) ->
  mx_inv (sublist 0 k A) vl0 V ->
  mx_inv (sublist 0 (k + r) A) vl0 (vmax_tu_list r V W).
Proof.
  intros A V W k r vl0 N Hk Hr Hkr HV Hrv Hvn HW [H1 H2].
  assert (HPk : Zlength (sublist 0 k A) = k) by (rewrite Zlength_sublist by lia; lia).
  assert (HPkr : Zlength (sublist 0 (k + r) A) = k + r) by (rewrite Zlength_sublist by lia; lia).
  split; [intros j Hj | intros i Hj].
  - rewrite rv_vmax_Znth by lia.
    destruct (Z_lt_dec j r) as [Hjr|Hjr].
    + destruct (zmax_choice (Znth j V 0) (Znth j W 0)) as [Hm|Hm]; rewrite Hm.
      * destruct (H1 j) as [i [Hi Ei]]; [lia|].
        exists i. split; [lia|]. rewrite Ei.
        rewrite (Znth_sublist0 0 i k A) by lia. rewrite (Znth_sublist0 0 i (k + r) A) by lia.
        reflexivity.
      * rewrite HW by lia.
        exists (k + j). split; [lia|]. rewrite (Znth_sublist0 0 (k + j) (k + r) A) by lia. reflexivity.
    + destruct (H1 j) as [i [Hi Ei]]; [lia|].
      exists i. split; [lia|]. rewrite Ei.
      rewrite (Znth_sublist0 0 i k A) by lia. rewrite (Znth_sublist0 0 i (k + r) A) by lia.
      reflexivity.
  - rewrite HPkr in Hj.
    destruct (Z_lt_dec i k) as [Hik|Hik].
    + destruct (H2 i) as [j [Hjv Ej]]; [lia|].
      exists j. split; [lia|].
      rewrite rv_vmax_Znth by lia.
      rewrite (Znth_sublist0 0 i (k + r) A) by lia.
      rewrite (Znth_sublist0 0 i k A) in Ej by lia.
      destruct (Z_lt_dec j r); unfold zmax; lia.
    + exists (i - k). split; [lia|].
      rewrite rv_vmax_Znth by lia.
      destruct (Z_lt_dec (i - k) r); [|lia].
      rewrite (Znth_sublist0 0 i (k + r) A) by lia.
      rewrite HW by lia. replace (k + (i - k)) with i by lia.
      unfold zmax. lia.
Qed.

Lemma rv_rmax_values_all : forall (A : list Z) init n,
  Zlength A = n -> rmax_values init n A = rmax_fold init A.
Proof.
  intros A init n H. unfold rmax_values.
  rewrite firstn_all2; [reflexivity|].
  rewrite Zlength_correct in H. lia.
Qed.

(* ======== min ======== *)
Fixpoint vmin_tu_list (vl : Z) (M Y : list Z) : list Z :=
  match M with
  | nil => nil
  | m :: M' => (if Z_lt_dec 0 vl then zmin m (hd 0 Y) else m) :: vmin_tu_list (vl - 1) M' (tl Y)
  end.

Definition mn_inv (P : list Z) (vl0 : Z) (V : list Z) : Prop :=
  (forall j, 0 <= j < vl0 -> exists i, 0 <= i < Zlength P /\ Znth j V 0 = Znth i P 0) /\
  (forall i, 0 <= i < Zlength P -> exists j, 0 <= j < vl0 /\ Znth j V 0 <= Znth i P 0).

Lemma rv_vmin_Zlength : forall (M Y : list Z) vl, Zlength (vmin_tu_list vl M Y) = Zlength M.
Proof.
  intros Ml. induction Ml as [|a Ml' IHMl]; intros; simpl.
  - reflexivity.
  - rewrite !Zlength_cons, IHMl. reflexivity.
Qed.

Lemma rv_vmin_Znth : forall (M Y : list Z) vl i, 0 <= i < Zlength M ->
  Znth i (vmin_tu_list vl M Y) 0 = if Z_lt_dec i vl then zmin (Znth i M 0) (Znth i Y 0) else Znth i M 0.
Proof.
  intros Ml. induction Ml as [|m M' IH]; intros Y vl i Hi.
  - rewrite Zlength_nil in Hi. lia.
  - rewrite Zlength_cons in Hi. simpl.
    destruct (Z.eq_dec i 0) as [->|Hne].
    + rewrite !Znth0_cons.
      destruct Y as [|y Y']; simpl; rewrite ?Znth0_cons.
      * destruct (Z_lt_dec 0 vl), (Z_lt_dec 0 vl); try lia; reflexivity.
      * destruct (Z_lt_dec 0 vl); reflexivity.
    + assert (Hpos : i > 0) by lia.
      rewrite !Znth_cons by lia.
      rewrite (IH (tl Y) (vl - 1) (i - 1)) by lia.
      rewrite (rv_Znth_tl Y i) by lia.
      destruct (Z_lt_dec (i - 1) (vl - 1)), (Z_lt_dec i vl); try lia; reflexivity.
Qed.

Lemma rv_rmin_fold_app : forall (l1 l2 : list Z) acc, rmin_fold acc (l1 ++ l2) = rmin_fold (rmin_fold acc l1) l2.
Proof. induction l1; intros; simpl.
  - reflexivity.
  - apply IHl1.
Qed.

Lemma rv_fold_step_min : forall (V : list Z) init i n,
  Zlength V = n -> 0 <= i < n ->
  rmin_fold init (sublist 0 (i + 1) V) = zmin (rmin_fold init (sublist 0 i V)) (Znth i V 0).
Proof.
  intros. rewrite (rv_sublist_snoc V i n) by auto.
  rewrite rv_rmin_fold_app. reflexivity.
Qed.

Lemma rv_vmin_step : forall (M Y : list Z) vl i n,
  Zlength M = n -> 0 <= i < n ->
  sublist 0 (i + 1) (vmin_tu_list vl M Y) =
  sublist 0 i (vmin_tu_list vl M Y) ++ [if Z_lt_dec i vl then zmin (Znth i M 0) (Znth i Y 0) else Znth i M 0].
Proof.
  intros Ml Y vl i n H H0.
  rewrite (rv_sublist_snoc (vmin_tu_list vl Ml Y) i n)
    by (try rewrite rv_vmin_Zlength; lia).
  rewrite rv_vmin_Znth by lia. reflexivity.
Qed.

Lemma rv_vmin_app : forall (Ml Y : list Z) vl i n x,
  Zlength Ml = n -> 0 <= i < n ->
  x = (if Z_lt_dec i vl then zmin (Znth i Ml 0) (Znth i Y 0) else Znth i Ml 0) ->
  sublist 0 (i + 1) (vmin_tu_list vl Ml Y) = sublist 0 i (vmin_tu_list vl Ml Y) ++ [x].
Proof. intros. subst x. apply rv_vmin_step with (n := n); auto. Qed.

Lemma rv_vmin_full : forall (Ml Y : list Z) vl n,
  Zlength Ml = n -> sublist 0 n (vmin_tu_list vl Ml Y) = vmin_tu_list vl Ml Y.
Proof. intros. apply sublist_self. rewrite rv_vmin_Zlength. auto. Qed.

Lemma rv_fold_ge_init_min : forall (l : list Z) init, rmin_fold init l <= init.
Proof.
  induction l as [|x t IH]; intros init; simpl.
  - lia.
  - specialize (IH (zmin init x)). unfold zmin in *. lia.
Qed.

Lemma rv_fold_ge_elem_min : forall (l : list Z) init i, 0 <= i < Zlength l -> rmin_fold init l <= Znth i l 0.
Proof.
  induction l as [|x t IH]; intros init i Hi.
  - rewrite Zlength_nil in Hi. lia.
  - rewrite Zlength_cons in Hi. simpl.
    destruct (Z.eq_dec i 0) as [->|Hne].
    + rewrite Znth0_cons. pose proof (rv_fold_ge_init_min t (zmin init x)). unfold zmin in *. lia.
    + rewrite Znth_cons by lia. apply IH. lia.
Qed.

Lemma rv_fold_cases_min : forall (l : list Z) init,
  rmin_fold init l = init \/ exists i, 0 <= i < Zlength l /\ rmin_fold init l = Znth i l 0.
Proof.
  induction l as [|x t IH]; intros init; simpl.
  - left. reflexivity.
  - destruct (IH (zmin init x)) as [E | [i [Hi E]]].
    + destruct (zmin_choice init x) as [Hc|Hc].
      * left. rewrite E. exact Hc.
      * right. exists 0. split; [rewrite Zlength_cons; pose proof (Zlength_nonneg t); lia|].
        rewrite Znth0_cons, E. exact Hc.
    + right. exists (i + 1). split; [rewrite Zlength_cons; lia|].
      rewrite E. rewrite Znth_cons by lia. replace (i + 1 - 1) with i by lia. reflexivity.
Qed.

Lemma rv_mn_fold : forall (P V : list Z) vl init,
  0 <= vl <= Zlength V -> mn_inv P vl V ->
  rmin_fold init (sublist 0 vl V) = rmin_fold init P.
Proof.
  intros P V vl init Hvl [H1 H2].
  assert (HS : Zlength (sublist 0 vl V) = vl) by (rewrite Zlength_sublist by lia; lia).
  symmetry; apply Z.le_antisymm.
  - destruct (rv_fold_cases_min (sublist 0 vl V) init) as [E | [j [Hj E]]].
    + rewrite E. apply rv_fold_ge_init_min.
    + rewrite E. rewrite HS in Hj. rewrite (Znth_sublist0 0 j vl V) by lia.
      destruct (H1 j) as [i [Hi Ei]]; [lia|].
      rewrite Ei. apply rv_fold_ge_elem_min. lia.
  - destruct (rv_fold_cases_min P init) as [E | [i [Hi E]]].
    + rewrite E. apply rv_fold_ge_init_min.
    + rewrite E. destruct (H2 i Hi) as [j [Hj Ej]].
      eapply Z.le_trans; [|exact Ej].
      rewrite <- (Znth_sublist0 0 j vl V) by lia.
      apply rv_fold_ge_elem_min. lia.
Qed.

Lemma rv_mn_base : forall (A T : list Z) r,
  0 <= r <= Zlength A -> mn_inv (sublist 0 r A) r (sublist 0 r A ++ T).
Proof.
  intros A T r Hr.
  assert (HS : Zlength (sublist 0 r A) = r) by (rewrite Zlength_sublist by lia; lia).
  split; intros j Hj.
  - exists j. split; [lia|].
    rewrite app_Znth1 by lia. reflexivity.
  - exists j. split; [lia|].
    rewrite app_Znth1 by lia. lia.
Qed.

Lemma rv_mn_step : forall (A V W : list Z) k r vl0 N,
  0 <= k -> 0 <= r -> k + r <= Zlength A -> Zlength V = N -> r <= vl0 -> vl0 <= N ->
  (forall j, 0 <= j < r -> Znth j W 0 = Znth (k + j) A 0) ->
  mn_inv (sublist 0 k A) vl0 V ->
  mn_inv (sublist 0 (k + r) A) vl0 (vmin_tu_list r V W).
Proof.
  intros A V W k r vl0 N Hk Hr Hkr HV Hrv Hvn HW [H1 H2].
  assert (HPk : Zlength (sublist 0 k A) = k) by (rewrite Zlength_sublist by lia; lia).
  assert (HPkr : Zlength (sublist 0 (k + r) A) = k + r) by (rewrite Zlength_sublist by lia; lia).
  split; [intros j Hj | intros i Hj].
  - rewrite rv_vmin_Znth by lia.
    destruct (Z_lt_dec j r) as [Hjr|Hjr].
    + destruct (zmin_choice (Znth j V 0) (Znth j W 0)) as [Hm|Hm]; rewrite Hm.
      * destruct (H1 j) as [i [Hi Ei]]; [lia|].
        exists i. split; [lia|]. rewrite Ei.
        rewrite (Znth_sublist0 0 i k A) by lia. rewrite (Znth_sublist0 0 i (k + r) A) by lia.
        reflexivity.
      * rewrite HW by lia.
        exists (k + j). split; [lia|]. rewrite (Znth_sublist0 0 (k + j) (k + r) A) by lia. reflexivity.
    + destruct (H1 j) as [i [Hi Ei]]; [lia|].
      exists i. split; [lia|]. rewrite Ei.
      rewrite (Znth_sublist0 0 i k A) by lia. rewrite (Znth_sublist0 0 i (k + r) A) by lia.
      reflexivity.
  - rewrite HPkr in Hj.
    destruct (Z_lt_dec i k) as [Hik|Hik].
    + destruct (H2 i) as [j [Hjv Ej]]; [lia|].
      exists j. split; [lia|].
      rewrite rv_vmin_Znth by lia.
      rewrite (Znth_sublist0 0 i (k + r) A) by lia.
      rewrite (Znth_sublist0 0 i k A) in Ej by lia.
      destruct (Z_lt_dec j r); unfold zmin; lia.
    + exists (i - k). split; [lia|].
      rewrite rv_vmin_Znth by lia.
      destruct (Z_lt_dec (i - k) r); [|lia].
      rewrite (Znth_sublist0 0 i (k + r) A) by lia.
      rewrite HW by lia. replace (k + (i - k)) with i by lia.
      unfold zmin. lia.
Qed.

Lemma rv_rmin_values_all : forall (A : list Z) init n,
  Zlength A = n -> rmin_values init n A = rmin_fold init A.
Proof.
  intros A init n H. unfold rmin_values.
  rewrite firstn_all2; [reflexivity|].
  rewrite Zlength_correct in H. lia.
Qed.

