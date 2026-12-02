(* Auxiliary facts for the AVX2 verification conditions. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Import SeparationLogic.
From PreluSpec Require Import AvxChar PreluCore PreluSpec PreluX86.
From X86Contracts Require Import X86Lanes X86Lists.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma Forall_sublist_gen : forall (P : Z -> Prop) l lo hi, Forall P l -> Forall P (sublist lo hi l).
Proof.
  intros P l lo hi H. unfold sublist.
  pose proof (firstn_skipn (Z.to_nat hi) l) as E1. rewrite <- E1 in H.
  apply Forall_app in H as [H _].
  pose proof (firstn_skipn (Z.to_nat lo) (firstn (Z.to_nat hi) l)) as E2. rewrite <- E2 in H.
  apply Forall_app in H as [_ H]. exact H.
Qed.

Lemma int8_list_sublist : forall l lo hi, int8_list l -> int8_list (sublist lo hi l).
Proof. intros. apply Forall_sublist_gen. assumption. Qed.

Lemma char_full_keep : forall p n l, CharArray.full p n l |-- “ int8_list l ” ** CharArray.full p n l.
Proof.
  intros. prop_apply (char_full_range p n l). Intros.
  entailer!. apply derivable1_truep_intros.
Qed.

Lemma char_split3 : forall p n q m l, 0 <= m -> p <= q -> q + m <= p + n ->
  CharArray.full p n l |--
  CharArray.full q m (sublist (q - p) ((q - p) + m) l) **
  (CharArray.full (q + m) (p + n - (q + m)) (sublist ((q - p) + m) n l) **
   CharArray.full p (q - p) (sublist 0 (q - p) l)).
Proof.
  intros p n q m l Hm Hpq Hqm.
  prop_apply (CharArray.full_Zlength p n l). Intros.
  sep_apply_l_atomic (CharArray.full_split_to_full p (q - p) n l).
  - dump_pre_spatial. lia.
  - sep_apply_l_atomic (CharArray.full_split_to_full (p + (q - p) * sizeof(CHAR)) m (n - (q - p)) (sublist (q - p) n l)).
    + dump_pre_spatial. lia.
    + rewrite sublist_sublist_gen by lia.
      rewrite sublist_sublist_gen by lia.
      replace (q - p + 0) with (q - p) by lia.
      replace (q - p + (n - (q - p))) with n by lia.
      rewrite !sizeof_char, !Z.mul_1_r.
      replace (p + (q - p)) with q by lia.
      replace (n - (q - p) - m) with (p + n - (q + m)) by lia.
      cancel.
Qed.

Lemma char_join2g : forall p n k l l1 l2 r q, 0 <= k <= n -> Zlength l = n ->
  l1 = sublist 0 k l -> l2 = sublist k n l -> r = n - k -> q = p + k ->
  CharArray.full p k l1 ** CharArray.full q r l2 |-- CharArray.full p n l.
Proof.
  intros p n k l l1 l2 r q Hk Hl E1 E2 E3 E4. subst l1 l2 r q.
  pose proof (CharArray.full_merge_to_full p k n (sublist 0 k l) (sublist k n l)) as HM.
  rewrite sizeof_char, Z.mul_1_r in HM.
  assert (HK : 0 <= k <= n) by lia. specialize (HM HK).
  sep_apply HM.
  rewrite <- sublist_split by lia.
  rewrite sublist_self by lia.
  entailer!.
Qed.

Lemma char_join3 : forall p n q m l, 0 <= m -> p <= q -> q + m <= p + n -> Zlength l = n ->
  CharArray.full q m (sublist (q - p) ((q - p) + m) l) **
  (CharArray.full (q + m) (p + n - (q + m)) (sublist ((q - p) + m) n l) **
   CharArray.full p (q - p) (sublist 0 (q - p) l))
  |-- CharArray.full p n l.
Proof.
  intros p n q m l Hm Hpq Hqm Hl.
  pose proof (char_join2g q (n - (q - p)) m (sublist (q - p) n l)
    (sublist (q - p) ((q - p) + m) l) (sublist ((q - p) + m) n l) (p + n - (q + m)) (q + m)) as J2.
  assert (Hs : Zlength (sublist (q - p) n l) = n - (q - p)) by (rewrite Zlength_sublist by lia; lia).
  specialize (J2 ltac:(lia) Hs).
  specialize (J2 ltac:(rewrite sublist_sublist_gen by lia; f_equal; lia)).
  specialize (J2 ltac:(rewrite sublist_sublist_gen by lia; f_equal; lia)).
  specialize (J2 ltac:(lia) ltac:(lia)).
  sep_apply J2.
  pose proof (char_join2g p n (q - p) l (sublist 0 (q - p) l) (sublist (q - p) n l) (n - (q - p)) q) as J1.
  specialize (J1 ltac:(lia) Hl eq_refl eq_refl eq_refl ltac:(lia)).
  sep_apply J1.
  entailer!.
Qed.

Lemma char_join3f : forall p n q m l F, 0 <= m -> p <= q -> q + m <= p + n -> Zlength l = n ->
  CharArray.full q m (sublist (q - p) ((q - p) + m) l) **
  (CharArray.full (q + m) (p + n - (q + m)) (sublist ((q - p) + m) n l) **
   (CharArray.full p (q - p) (sublist 0 (q - p) l) ** F))
  |-- CharArray.full p n l ** F.
Proof.
  intros p n q m l F Hm Hpq Hqm Hl.
  pose proof (char_join3 p n q m l Hm Hpq Hqm Hl) as J.
  eapply derivable1_trans; [apply derivable1_sepcon_mono; [apply derivable1_refl | apply derivable1_sepcon_assoc1] | ].
  eapply derivable1_trans; [apply derivable1_sepcon_assoc1 | ].
  apply derivable1_sepcon_mono; [exact J | apply derivable1_refl].
Qed.

Lemma sc_assoc2 : forall a b c : Assertion, (a ** b) ** c |-- a ** (b ** c).
Proof.
  intros.
  rewrite derivable1_sepcon_comm.
  rewrite derivable1_sepcon_assoc1.
  rewrite <- (derivable1_sepcon_comm (b ** c) a).
  rewrite <- (derivable1_sepcon_assoc1 b c a).
  rewrite <- (derivable1_sepcon_comm (c ** a) b).
  apply derivable1_refl.
Qed.

Lemma char_join3L : forall p n q m l, 0 <= m -> p <= q -> q + m <= p + n -> Zlength l = n -> forall F,
  ((F ** CharArray.full q m (sublist (q - p) ((q - p) + m) l)) **
   CharArray.full (q + m) (p + n - (q + m)) (sublist ((q - p) + m) n l)) **
  CharArray.full p (q - p) (sublist 0 (q - p) l)
  |-- F ** CharArray.full p n l.
Proof.
  intros p n q m l Hm Hpq Hqm Hl F.
  pose proof (char_join3 p n q m l Hm Hpq Hqm Hl) as J.
  eapply derivable1_trans; [apply sc_assoc2 | ].
  eapply derivable1_trans; [apply sc_assoc2 | ].
  apply derivable1_sepcon_mono; [apply derivable1_refl | exact J].
Qed.

Lemma char_join3g : forall p n q m l a b r s, 0 <= m -> p <= q -> q + m <= p + n -> Zlength l = n ->
  a = q - p -> b = a + m -> r = p + n - (q + m) -> s = a -> forall F,
  CharArray.full q m (sublist a b l) **
  (CharArray.full (q + m) r (sublist b n l) **
   (CharArray.full p s (sublist 0 a l) ** F))
  |-- CharArray.full p n l ** F.
Proof.
  intros p n q m l a b r s Hm Hpq Hqm Hl Ha Hb Hr Hs F. subst a b r s.
  apply char_join3f; assumption.
Qed.

Lemma char_join3h : forall p n q m l a b r s, 0 <= m -> p <= q -> q + m <= p + n -> Zlength l = n ->
  a = q - p -> b = a + m -> r = p + n - (q + m) -> s = a ->
  CharArray.full q m (sublist a b l) **
  (CharArray.full (q + m) r (sublist b n l) ** CharArray.full p s (sublist 0 a l))
  |-- CharArray.full p n l.
Proof.
  intros p n q m l a b r s Hm Hpq Hqm Hl Ha Hb Hr Hs. subst a b r s.
  apply char_join3; assumption.
Qed.

Lemma int8_prelu_list : forall zpa zpb zpo pm nm mn mx A B, int8_list (prelu_list zpa zpb zpo pm nm mn mx A B).
Proof.
  intros zpa zpb zpo pm nm mn mx A. unfold int8_list. induction A as [|a A IH]; intros B.
  - cbn [prelu_list]. destruct B; constructor.
  - destruct B as [|b B]; cbn [prelu_list]; [constructor|].
    constructor.
    + unfold prelu_elem, prelu_core. cbv zeta. apply sat8_range.
    + apply IH.
Qed.

Lemma int8_prelu_app : forall zpa zpb zpo pm nm mn mx A B W lo hi, int8_list W ->
  int8_list (prelu_list zpa zpb zpo pm nm mn mx A B ++ sublist lo hi W).
Proof.
  intros. unfold int8_list. apply Forall_app. split.
  - apply int8_prelu_list.
  - apply Forall_sublist_gen. assumption.
Qed.

Lemma int8_x86_byte : forall w k, -128 <= x86_byte w k <= 127.
Proof. intros. unfold x86_byte. apply wrap8_range. Qed.

Lemma int8_storeu_si64 : forall V, int8_list (x86_storeu_si64_list V).
Proof.
  intros. unfold int8_list, x86_storeu_si64_list, x86_st64.
  repeat (constructor; [apply int8_x86_byte|]); constructor.
Qed.

Lemma int8_storeu_si32 : forall V, int8_list (x86_storeu_si32_list V).
Proof.
  intros. unfold int8_list, x86_storeu_si32_list, x86_st32.
  repeat (constructor; [apply int8_x86_byte|]); constructor.
Qed.

Lemma int8_storeu_si16 : forall V, int8_list (x86_storeu_si16_list V).
Proof.
  intros. unfold int8_list, x86_storeu_si16_list, x86_st16.
  repeat (constructor; [apply int8_x86_byte|]); constructor.
Qed.

Lemma Zlength_plapp : forall zpa zpb zpo pm nm mn mx A B W k bp,
  Zlength A = bp + 16 -> Zlength B = bp + 16 -> Zlength W = bp -> 0 <= k <= bp ->
  Zlength (prelu_list zpa zpb zpo pm nm mn mx (sublist 0 k A) (sublist 0 k B) ++ sublist k bp W) = bp.
Proof.
  intros. rewrite Zlength_app. rewrite Zlength_prelu_list by (rewrite !Zlength_sublist by lia; lia).
  rewrite !Zlength_sublist by lia. lia.
Qed.

Lemma Zlength_plapp1 : forall zpa zpb zpo pm nm mn mx A B W k bp lo hi,
  Zlength A = bp + 16 -> Zlength B = bp + 16 -> Zlength W = bp -> 0 <= k <= bp -> 0 <= lo <= hi -> hi <= bp ->
  Zlength (sublist lo hi (prelu_list zpa zpb zpo pm nm mn mx (sublist 0 k A) (sublist 0 k B) ++ sublist k bp W)) = hi - lo.
Proof.
  intros. rewrite Zlength_sublist by (rewrite Zlength_plapp by assumption; lia). lia.
Qed.

Lemma Zlength_plapp2 : forall zpa zpb zpo pm nm mn mx A B W k bp lo hi lo2 hi2,
  Zlength A = bp + 16 -> Zlength B = bp + 16 -> Zlength W = bp -> 0 <= k <= bp -> 0 <= lo2 <= hi2 -> hi2 <= bp ->
  0 <= lo <= hi -> hi <= hi2 - lo2 ->
  Zlength (sublist lo hi (sublist lo2 hi2 (prelu_list zpa zpb zpo pm nm mn mx (sublist 0 k A) (sublist 0 k B) ++ sublist k bp W))) = hi - lo.
Proof.
  intros. rewrite Zlength_sublist by (rewrite Zlength_sublist by (rewrite Zlength_plapp by assumption; lia); lia). lia.
Qed.

Lemma sublist_00 : forall X : list Z, sublist 0 0 X = nil.
Proof. reflexivity. Qed.

Lemma join3 : forall (X : list Z) a a2 b c d,
  0 <= a -> a <= b -> a2 = a -> c = b -> d = Zlength X -> b <= d ->
  (sublist 0 a X ++ sublist a2 b X) ++ sublist c d X = X.
Proof.
  intros X a a2 b c d Ha Hab E1 E2 E3 Hb. subst a2 c d.
  rewrite <- sublist_split by lia.
  rewrite <- sublist_split by lia.
  apply sublist_self. reflexivity.
Qed.

Lemma sublist_idx : forall (X : list Z) a b a' b', a = a' -> b = b' -> sublist a b X = sublist a' b' X.
Proof. intros. subst. reflexivity. Qed.

Ltac sl1 := first [reflexivity | (apply sublist_idx; lia)].
Ltac sl2 := first [sl1 | (f_equal; sl1)].
Ltac sl3 := first [sl1 | (f_equal; sl2)].
Ltac sl4 := first [sl1 | (f_equal; sl3)].
Ltac sl_eq := sl4.

Lemma join4 : forall (X : list Z) a a2 b c d e f,
  0 <= a -> a <= b -> b <= d -> a2 = a -> c = b -> e = d -> f = Zlength X -> d <= f ->
  ((sublist 0 a X ++ sublist a2 b X) ++ sublist c d X) ++ sublist e f X = X.
Proof.
  intros X a a2 b c d e f Ha Hab Hbd E1 E2 E3 E4 Hd. subst a2 c e f.
  rewrite <- sublist_split by lia.
  rewrite <- sublist_split by lia.
  rewrite <- sublist_split by lia.
  apply sublist_self. reflexivity.
Qed.

Lemma orp_r1 : forall P Q R : Assertion, P |-- Q -> P |-- Q || R.
Proof. intros. eapply derivable1_trans; [exact H | apply derivable1_orp_intros1]. Qed.

Lemma orp_r2 : forall P Q R : Assertion, P |-- R -> P |-- Q || R.
Proof. intros. eapply derivable1_trans; [exact H | apply derivable1_orp_intros2]. Qed.

Ltac close1 := first [ assumption | reflexivity | (subst; rewrite ?Z.add_0_r in *; reflexivity) | lia
  | (apply int8_prelu_app; assumption) | apply int8_storeu_si64 | apply int8_storeu_si32 | apply int8_storeu_si16
  | (first [ (apply join4; lia) | sl_eq ]) ].

Ltac or_leaf := solve [ repeat eExists; entailer!; try (rewrite ?sizeof_char, ?Z.mul_1_r in *); try close1 ].

Ltac pick_or :=
  first [ (apply orp_r1; pick_or) | (apply orp_r2; pick_or) | or_leaf ].