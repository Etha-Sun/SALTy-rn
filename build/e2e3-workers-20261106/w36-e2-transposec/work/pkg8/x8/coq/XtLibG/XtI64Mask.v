(* Bridge between the int64 view and the byte view of a table of masks (the AVX x64 kernel reads `mask_table` of int64 values with a 256-bit
   unaligned load whose library contract is in bytes): Int64Array.full of values in {0, -1} entails UCharArray.full of the little-endian bytes. *)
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
Require Import XtLib.XtBaseE XtLib.XtDefs XtLib.XtLemmas XtLib.XtMemE.
Local Open Scope sac.

Definition xt_b8 (v : Z) : list Z := repeat (if Z.eqb v 0 then 0 else 255) 8.
Fixpoint xt_mtb (L : list Z) : list Z := match L with nil => nil | a :: l => xt_b8 a ++ xt_mtb l end.

Lemma xt_uc1 : forall p b, store_uchar p b |-- UCharArray.full p 1 (b :: nil).
Proof.
  intros p b.
  eapply derivable1_trans; [ | apply (proj2 (UCharArray.full_unfold p 1 nil b)) ].
  unfold StoreUCharAsElement.storeA. rewrite sizeof_uchar.
  replace (p + 0 * 1) with p by lia.
  eapply derivable1_trans; [ | apply derivable1_sepcon_mono; [ apply derivable1_refl | apply (proj2 (UCharArray.seg_empty p 1 1)) ] ].
  entailer!.
Qed.

Lemma xt_uc_cons : forall p b n l, Zlength l = n ->
  store_uchar p b ** UCharArray.full (p + 1) n l |-- UCharArray.full p (n + 1) (b :: l).
Proof.
  intros p b n l Hl. pose proof (Zlength_nonneg l).
  eapply derivable1_trans; [ apply derivable1_sepcon_mono; [ apply xt_uc1 | apply derivable1_refl ] | ].
  pose proof (xt_merge2 p 1 (n + 1) (b :: nil) l ltac:(simpl; lia) ltac:(lia) ltac:(lia)) as M.
  replace (n + 1 - 1) with n in M by lia.
  exact M.
Qed.

Fixpoint xt_sts (p : Z) (n : nat) (c : Z) : Assertion :=
  match n with O => emp | S k => store_uchar p c ** xt_sts (p + 1) k c end.

Lemma xt_sts_full : forall n p c, 0 <= c <= 255 -> xt_sts p n c |-- UCharArray.full p (Z.of_nat n) (repeat c n).
Proof.
  induction n as [| n IH]; intros p c Hc.
  - simpl. eapply derivable1_trans; [ | apply (proj2 (UCharArray.full_empty p 0)) ]. entailer!.
  - simpl xt_sts. eapply derivable1_trans; [ apply derivable1_sepcon_mono; [ apply derivable1_refl | apply (IH (p + 1) c Hc) ] | ].
    pose proof (xt_uc_cons p c (Z.of_nat n) (repeat c n) ltac:(rewrite Zlength_correct, repeat_length; reflexivity)) as M.
    replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia. exact M.
Qed.

Lemma xt_peel2 : forall x t n m r, 0 <= x < 256 -> x + 256 * t = n -> n mod 256 = r -> n / 256 = m -> x = r /\ t = m.
Proof.
  intros x t n m r Hx H Hr Hm. subst n. split.
  - rewrite (Z.mul_comm 256 t), Z.mod_add in Hr by lia. rewrite Z.mod_small in Hr by lia. lia.
  - rewrite (Z.mul_comm 256 t), Z.div_add in Hm by lia. rewrite (Z.div_small x 256) in Hm by lia. lia.
Qed.

Ltac peel x t r m :=
  match goal with Hh : x + 256 * t = ?n |- _ =>
    let e := fresh "e" in let f := fresh "f" in
    destruct (xt_peel2 x t n m r ltac:(lia) Hh ltac:(reflexivity) ltac:(reflexivity)) as [e f]
  end.

Lemma xt_dig8 : forall c y x1 x2 x3 x4 x5 x6 x7 x8, (y = 0 /\ c = 0) \/ (y = -1 /\ c = 255) ->
  0 <= x1 < 256 -> 0 <= x2 < 256 -> 0 <= x3 < 256 -> 0 <= x4 < 256 -> 0 <= x5 < 256 -> 0 <= x6 < 256 -> 0 <= x7 < 256 -> 0 <= x8 < 256 ->
  y mod 2 ^ 64 = x1 mod 2 ^ 8 + x2 mod 2 ^ 8 * 2 ^ 8 + x3 mod 2 ^ 8 * 2 ^ 16 + x4 mod 2 ^ 8 * 2 ^ 24 + x5 mod 2 ^ 8 * 2 ^ 32 + x6 mod 2 ^ 8 * 2 ^ 40 +
    x7 mod 2 ^ 8 * 2 ^ 48 + x8 mod 2 ^ 8 * 2 ^ 56 ->
  x1 = c /\ x2 = c /\ x3 = c /\ x4 = c /\ x5 = c /\ x6 = c /\ x7 = c /\ x8 = c.
Proof.
  intros c y x1 x2 x3 x4 x5 x6 x7 x8 Hy B1 B2 B3 B4 B5 B6 B7 B8 H.
  rewrite (Z.mod_small x1 (2 ^ 8)), (Z.mod_small x2 (2 ^ 8)), (Z.mod_small x3 (2 ^ 8)), (Z.mod_small x4 (2 ^ 8)),
    (Z.mod_small x5 (2 ^ 8)), (Z.mod_small x6 (2 ^ 8)), (Z.mod_small x7 (2 ^ 8)), (Z.mod_small x8 (2 ^ 8)) in H
    by (change (2 ^ 8) with 256; lia).
  change (2 ^ 8) with 256 in H. change (2 ^ 16) with 65536 in H. change (2 ^ 24) with 16777216 in H. change (2 ^ 32) with 4294967296 in H.
  change (2 ^ 40) with 1099511627776 in H. change (2 ^ 48) with 281474976710656 in H. change (2 ^ 56) with 72057594037927936 in H.
  destruct Hy as [[Ha Hb] | [Ha Hb]]; subst y c.
  - assert (E : 0 mod 2 ^ 64 = 0) by reflexivity. rewrite E in H.
    assert (Hn : x1 + 256 * (x2 + 256 * (x3 + 256 * (x4 + 256 * (x5 + 256 * (x6 + 256 * (x7 + 256 * x8)))))) = 0) by lia.
    peel x1 (x2 + 256 * (x3 + 256 * (x4 + 256 * (x5 + 256 * (x6 + 256 * (x7 + 256 * x8)))))) 0 0.
    peel x2 (x3 + 256 * (x4 + 256 * (x5 + 256 * (x6 + 256 * (x7 + 256 * x8))))) 0 0.
    peel x3 (x4 + 256 * (x5 + 256 * (x6 + 256 * (x7 + 256 * x8)))) 0 0.
    peel x4 (x5 + 256 * (x6 + 256 * (x7 + 256 * x8))) 0 0.
    peel x5 (x6 + 256 * (x7 + 256 * x8)) 0 0.
    peel x6 (x7 + 256 * x8) 0 0.
    peel x7 x8 0 0.
    lia.
  - assert (E : (-1) mod 2 ^ 64 = 18446744073709551615) by reflexivity. rewrite E in H.
    assert (Hn : x1 + 256 * (x2 + 256 * (x3 + 256 * (x4 + 256 * (x5 + 256 * (x6 + 256 * (x7 + 256 * x8)))))) = 18446744073709551615) by lia.
    peel x1 (x2 + 256 * (x3 + 256 * (x4 + 256 * (x5 + 256 * (x6 + 256 * (x7 + 256 * x8)))))) 255 72057594037927935.
    peel x2 (x3 + 256 * (x4 + 256 * (x5 + 256 * (x6 + 256 * (x7 + 256 * x8))))) 255 281474976710655.
    peel x3 (x4 + 256 * (x5 + 256 * (x6 + 256 * (x7 + 256 * x8)))) 255 1099511627775.
    peel x4 (x5 + 256 * (x6 + 256 * (x7 + 256 * x8))) 255 4294967295.
    peel x5 (x6 + 256 * (x7 + 256 * x8)) 255 16777215.
    peel x6 (x7 + 256 * x8) 255 65535.
    peel x7 x8 255 255.
    lia.
Qed.

Lemma xt_cell_aux : forall p v c, (v = 0 /\ c = 0) \/ (v = -1 /\ c = 255) ->
  store_int64 p v |-- UCharArray.full p 8 (repeat c 8).
Proof.
  intros p v c Hv.
  eapply derivable1_trans; [ apply (proj1 (store_int64_store_uchar p v)) | ].
  Intros v1 v2 v3 v4 v5 v6 v7 v8.
  prop_apply (store_uchar_range p v1); Intros.
  prop_apply (store_uchar_range (p + 1) v2); Intros.
  prop_apply (store_uchar_range (p + 2) v3); Intros.
  prop_apply (store_uchar_range (p + 3) v4); Intros.
  prop_apply (store_uchar_range (p + 4) v5); Intros.
  prop_apply (store_uchar_range (p + 5) v6); Intros.
  prop_apply (store_uchar_range (p + 6) v7); Intros.
  prop_apply (store_uchar_range (p + 7) v8); Intros.
  unfold merge_int64 in *.
  change Byte.max_unsigned with 255 in *.
  assert (Hall : v1 = c /\ v2 = c /\ v3 = c /\ v4 = c /\ v5 = c /\ v6 = c /\ v7 = c /\ v8 = c).
  { apply (xt_dig8 c v v1 v2 v3 v4 v5 v6 v7 v8 Hv); try (change (2 ^ 8) with 256); try lia; assumption. }
  destruct Hall as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8). subst v1 v2 v3 v4 v5 v6 v7 v8.
  assert (Hc : 0 <= c <= 255) by (destruct Hv as [[Ha Hb] | [Ha Hb]]; subst; lia).
  pose proof (xt_sts_full 8 p c Hc) as M. simpl in M.
  replace (p + 1 + 1) with (p + 2) in M by lia. replace (p + 2 + 1) with (p + 3) in M by lia. replace (p + 3 + 1) with (p + 4) in M by lia.
  replace (p + 4 + 1) with (p + 5) in M by lia. replace (p + 5 + 1) with (p + 6) in M by lia. replace (p + 6 + 1) with (p + 7) in M by lia.
  eapply derivable1_trans; [ | exact M ]. entailer!.
Qed.

Lemma xt_cell : forall p v, (v = 0 \/ v = -1) -> store_int64 p v |-- UCharArray.full p 8 (xt_b8 v).
Proof.
  intros p v Hv. unfold xt_b8.
  destruct Hv as [H | H]; subst v; [ apply (xt_cell_aux p 0 0) | apply (xt_cell_aux p (-1) 255) ]; tauto.
Qed.

Lemma Zlength_xt_b8 : forall v, Zlength (xt_b8 v) = 8.
Proof. intros v. unfold xt_b8. rewrite Zlength_correct, repeat_length. reflexivity. Qed.

Lemma Zlength_xt_mtb : forall (L : list Z), Zlength (xt_mtb L) = 8 * Zlength L.
Proof.
  intros L. induction L as [| a l IH]; [reflexivity |]. cbn [xt_mtb].
  rewrite Zlength_app, Zlength_xt_b8, IH, Zlength_cons. lia.
Qed.

Lemma xt_i64_cons : forall x n a l,
  Int64Array.full x (n + 1) (a :: l) |-- store_int64 x a ** Int64Array.full (x + 8) n l.
Proof.
  intros x n a l.
  eapply derivable1_trans; [ apply (proj1 (Int64Array.full_unfold x (n + 1) l a)) | ].
  eapply derivable1_trans.
  { apply derivable1_sepcon_mono; [ apply derivable1_refl | apply (Int64Array.seg_to_full x 1 (n + 1) l) ]. }
  unfold StoreInt64AsElement.storeA. try (unfold StoreInt64AsElement.sizeA). rewrite ?sizeof_int64.
  replace (x + 0 * 8) with x by lia. replace (n + 1 - 1) with n by lia. replace (x + 1 * 8) with (x + 8) by lia.
  entailer!.
Qed.

Lemma xt_i64arr : forall (L : list Z) (x : Z), Forall (fun v => v = 0 \/ v = -1) L ->
  Int64Array.full x (Zlength L) L |-- UCharArray.full x (8 * Zlength L) (xt_mtb L).
Proof.
  intros L. induction L as [| a l IH]; intros x HF.
  - simpl. rewrite Zlength_nil.
    eapply derivable1_trans; [ apply (proj1 (Int64Array.full_empty x 0)) | ].
    eapply derivable1_trans; [ | apply (proj2 (UCharArray.full_empty x (8 * 0))) ].
    entailer!.
  - inversion HF as [| a' l' Ha HFl]; subst.
    rewrite Zlength_cons.
    eapply derivable1_trans; [ apply (xt_i64_cons x (Zlength l) a l) | ].
    eapply derivable1_trans.
    { apply derivable1_sepcon_mono; [ apply (xt_cell x a Ha) | apply (IH (x + 8) HFl) ]. }
    simpl xt_mtb.
    pose proof (Zlength_nonneg l).
    pose proof (xt_merge2 x 8 (8 * (Z.succ (Zlength l))) (xt_b8 a) (xt_mtb l)
                  ltac:(rewrite Zlength_xt_mtb; lia) ltac:(lia) ltac:(lia)) as M.
    replace (8 * Z.succ (Zlength l) - 8) with (8 * Zlength l) in M by lia.
    exact M.
Qed.

Definition xt_masktab : list Z := (-1) :: (-1) :: (-1) :: (-1) :: 0 :: 0 :: 0 :: nil.

Lemma xt_masktab_full : forall x,
  Int64Array.full x 7 xt_masktab |-- UCharArray.full x 56 (xt_mtb xt_masktab).
Proof.
  intros x.
  pose proof (xt_i64arr xt_masktab x ltac:(unfold xt_masktab; repeat constructor; tauto)) as M.
  assert (Hl : Zlength xt_masktab = 7) by reflexivity.
  rewrite Hl in M. exact M.
Qed.

Lemma xt_i64_end : forall (l : list Z) (x : Z), l <> nil ->
  Int64Array.full x (Zlength l) l |-- “ 0 <= x /\ x + 8 * (Zlength l - 1) + 7 <= addr_max_unsigned ”.
Proof.
  intros l. induction l as [| a l IH]; intros x Hne; [congruence |].
  rewrite Zlength_cons.
  replace (Z.succ (Zlength l)) with (Zlength l + 1) by lia.
  eapply derivable1_trans; [ apply xt_i64_cons | ].
  prop_apply (valid_store_int64 x a). Intros.
  destruct l as [| b l'].
  - rewrite Zlength_nil. unfold isvalidptr_int64 in *. entailer!; try (split; lia); try lia.
  - eapply derivable1_trans; [ apply derivable1_sepcon_mono; [ apply derivable1_refl | apply (IH (x + 8) ltac:(discriminate)) ] | ].
    Intros. unfold isvalidptr_int64 in *. entailer!; try (split; lia); try lia.
Qed.

Lemma xt_masktab_valid : forall x, Int64Array.full x 7 xt_masktab |-- “ 0 <= x /\ x + 55 <= addr_max_unsigned ”.
Proof.
  intros x. pose proof (xt_i64_end xt_masktab x ltac:(discriminate)) as M.
  assert (Hl : Zlength xt_masktab = 7) by reflexivity. rewrite Hl in M.
  prop_apply (xt_i64_end xt_masktab x ltac:(discriminate)). rewrite Hl. Intros. entailer!; try (split; lia); try lia.
Qed.
