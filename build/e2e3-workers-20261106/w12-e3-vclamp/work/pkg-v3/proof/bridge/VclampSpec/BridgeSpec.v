(* Bridge-level definitions of the vclamp packages: the specification of the comparator `compare_outputs_<S>`
   (cmp_ret) and the negated observation used by the program-level counterexample (outputs_differ). *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VclampSpec Require Import VclampSpec.
Local Open Scope Z_scope.

Definition cmp_ret (X Y : list Z) : Z := if list_eq_dec Z.eq_dec X Y then 1 else 0.
Definition outputs_differ (X Y : list Z) : Prop := X <> Y.

Lemma cmp_ret_eq : forall X Y, X = Y -> cmp_ret X Y = 1.
Proof. intros. subst. unfold cmp_ret. destruct (list_eq_dec Z.eq_dec Y Y); [reflexivity | congruence]. Qed.

Lemma cmp_ret_ne : forall X Y, X <> Y -> cmp_ret X Y = 0.
Proof. intros. unfold cmp_ret. destruct (list_eq_dec Z.eq_dec X Y); [congruence | reflexivity]. Qed.

Lemma a_ne_b8s_full : forall lo hi L, hi < lo -> outputs_differ (a_out lo hi 64 L 64) (b8s_out lo hi 64 L 64).
Proof.
  intros lo hi L H E.
  assert (E0 : Znth 0 (a_out lo hi 64 L 64) 0 = Znth 0 (b8s_out lo hi 64 L 64) 0) by (rewrite E; reflexivity).
  unfold a_out, b8s_out in E0. rewrite !Znth_vgen in E0 by lia.
  assert (HA : a_el lo hi 64 L 0 = clampMM (Znth 0 L 0) lo hi) by reflexivity.
  assert (HB : b8s_el lo hi 64 L 0 = clampmM (Znth 0 L 0) lo hi) by reflexivity.
  rewrite HA, HB, clampMM_inv, clampmM_inv in E0 by assumption. lia.
Qed.

Lemma a_ne_b8u_full : forall lo hi L, hi < lo -> outputs_differ (a_out lo hi 1 L 1) (b8u_out lo hi 1 L 1).
Proof. exact a_ne_b8u. Qed.

Lemma sublist_succ_eq : forall (X Y : list Z) i, 0 <= i -> i < Zlength X -> Zlength X = Zlength Y ->
  Znth i X 0 = Znth i Y 0 -> sublist 0 i X = sublist 0 i Y -> sublist 0 (i + 1) X = sublist 0 (i + 1) Y.
Proof.
  intros X Y i Hi HX HL Hn Hs.
  apply Znth_ext.
  - rewrite !Zlength_sublist by lia. reflexivity.
  - intros j Hj.
    rewrite Zlength_sublist in Hj by lia.
    rewrite !Znth_sublist0 by lia.
    destruct (Z.eq_dec j i) as [->|Hne]; [exact Hn|].
    assert (Hj' : j < i) by lia.
    assert (E : Znth j (sublist 0 i X) 0 = Znth j (sublist 0 i Y) 0) by (rewrite Hs; reflexivity).
    rewrite !Znth_sublist0 in E by lia. exact E.
Qed.

Lemma cmp_full : forall (X Y : list Z) i, 0 <= i -> Zlength X = i -> Zlength Y = i -> sublist 0 i X = sublist 0 i Y -> cmp_ret X Y = 1.
Proof.
  intros X Y i Hi HX HY Hs.
  apply cmp_ret_eq.
  rewrite sublist_self in Hs by lia.
  rewrite sublist_self in Hs by lia. exact Hs.
Qed.

Lemma cmp_diff : forall (X Y : list Z) i, Znth i X 0 <> Znth i Y 0 -> cmp_ret X Y = 0.
Proof.
  intros X Y i Hn. apply cmp_ret_ne. intro E. apply Hn. rewrite E. reflexivity.
Qed.
