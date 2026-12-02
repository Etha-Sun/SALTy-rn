(* Carving and joining of a UCharArray around one store (the vse of the RVV target writes into an `undef_full` window). *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import XtLib.XtBaseE XtLib.XtDefs XtLib.XtLemmas.
Local Open Scope sac.

Lemma xt_sublist_sublist : forall (S : list Z) a m n, 0 <= a -> 0 <= m -> a + m <= n -> n <= Zlength S ->
  sublist m (n - a) (sublist a n S) = sublist (a + m) n S.
Proof.
  intros S a m n Ha Hm Hamn Hn.
  assert (HL : Zlength (sublist a n S) = n - a) by (apply Zlength_sublist; lia).
  apply xt_gen_ext.
  - rewrite Zlength_sublist by lia. rewrite Zlength_sublist by lia. lia.
  - intros k Hk. rewrite Zlength_sublist in Hk by lia.
    rewrite Znth_sublist by lia.
    rewrite Znth_sublist by lia.
    rewrite Znth_sublist by lia. f_equal. lia.
Qed.

Lemma xt_split3 : forall p n S a m, 0 <= a -> 0 <= m -> a + m <= n -> Zlength S = n ->
  UCharArray.full p n S |--
    UCharArray.full p a (sublist 0 a S) ** UCharArray.undef_full (p + a) m **
    UCharArray.full (p + a + m) (n - a - m) (sublist (a + m) n S).
Proof.
  intros p n S a m Ha Hm Hamn HS.
  sep_apply (UCharArray.full_split_to_full p a n S) ; [| lia].
  sep_apply (UCharArray.full_split_to_full (p + a * sizeof(UCHAR)) m (n - a) (sublist a n S)) ; [| lia].
  sep_apply (UCharArray.full_to_undef_full (p + a * sizeof(UCHAR)) m (sublist 0 m (sublist a n S))).
  rewrite xt_sublist_sublist by lia.
  rewrite sizeof_uchar.
  replace (p + a * 1) with (p + a) by lia.
  replace (p + a + m * 1) with (p + a + m) by lia.
  replace (n - a - m) with (n - a - m) by lia.
  entailer!.
Qed.

Lemma xt_put_split : forall S a m V n, 0 <= a -> 0 <= m -> a + m <= n -> Zlength S = n -> Zlength V = m ->
  (sublist 0 a S ++ V) ++ sublist (a + m) n S = xt_put S a V.
Proof.
  intros S a m V n Ha Hm Hamn HS HV.
  assert (L1 : Zlength (sublist 0 a S) = a) by (rewrite Zlength_sublist; lia).
  assert (L2 : Zlength (sublist (a + m) n S) = n - a - m) by (rewrite Zlength_sublist; lia).
  apply xt_gen_ext.
  - rewrite Zlength_xt_put. rewrite !Zlength_app. lia.
  - intros k Hk. rewrite Zlength_app, Zlength_app in Hk.
    rewrite Znth_xt_put by lia.
    rewrite HV.
    destruct (Z.ltb_spec k a) as [H1 | H1].
    + rewrite app_Znth1 by (rewrite Zlength_app; lia).
      rewrite app_Znth1 by lia.
      rewrite Znth_sublist by lia.
      destruct (Z.leb_spec a k); [lia |]. simpl. f_equal. lia.
    + destruct (Z.ltb_spec k (a + m)) as [H2 | H2].
      * rewrite app_Znth1 by (rewrite Zlength_app; lia).
        rewrite app_Znth2 by lia. rewrite L1.
        destruct (Z.leb_spec a k); [| lia]. simpl.
        destruct (Z.ltb_spec k (a + m)); [| lia]. simpl. reflexivity.
      * rewrite app_Znth2 by (rewrite Zlength_app; lia).
        rewrite Zlength_app, L1, HV.
        rewrite Znth_sublist by lia.
        destruct (Z.leb_spec a k); [| lia].
        destruct (Z.ltb_spec k (a + m)); [lia |]. simpl. f_equal. lia.
Qed.

Lemma xt_merge2 : forall p a m A V, Zlength V = m - a -> 0 <= a -> a <= m ->
  UCharArray.full p a A ** UCharArray.full (p + a) (m - a) V |-- UCharArray.full p m (A ++ V).
Proof.
  intros p a m A V HV Ha Ham.
  pose proof (UCharArray.full_merge_to_full p a m A V ltac:(lia)) as H0.
  rewrite sizeof_uchar in H0.
  replace (p + a * 1) with (p + a) in H0 by lia.
  exact H0.
Qed.

Lemma xt_join3 : forall p n S a m V, 0 <= a -> 0 <= m -> a + m <= n -> Zlength S = n -> Zlength V = m ->
  UCharArray.full p a (sublist 0 a S) ** UCharArray.full (p + a) m V **
  UCharArray.full (p + a + m) (n - a - m) (sublist (a + m) n S) |--
  UCharArray.full p n (xt_put S a V).
Proof.
  intros p n S a m V Ha Hm Hamn HS HV.
  assert (L1 : Zlength (sublist 0 a S) = a) by (rewrite Zlength_sublist; lia).
  eapply derivable1_trans.
  { pose proof (xt_merge2 p a (a + m) (sublist 0 a S) V ltac:(lia) ltac:(lia) ltac:(lia)) as M1.
    replace (a + m - a) with m in M1 by lia.
    apply derivable1_sepcon_mono; [exact M1 | apply derivable1_refl]. }
  replace (n - a - m) with (n - (a + m)) by lia.
  replace (p + a + m) with (p + (a + m)) by lia.
  eapply derivable1_trans; [apply (xt_merge2 p (a + m) n (sublist 0 a S ++ V) (sublist (a + m) n S)) | ].
  - rewrite Zlength_sublist; lia.
  - lia.
  - lia.
  - rewrite xt_put_split by lia. entailer!.
Qed.
