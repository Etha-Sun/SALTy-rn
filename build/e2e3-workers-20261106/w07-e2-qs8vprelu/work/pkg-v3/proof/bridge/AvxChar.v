(* Facts about CharArray used by the AVX2 strategies: every element of a char array is an int8. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Definition int8_list (l : list Z) : Prop := Forall (fun x => -128 <= x <= 127) l.

Lemma char_seg_range : forall l p lo hi,
  CharArray.seg p lo hi l |-- “ int8_list l ”.
Proof.
  induction l; intros; unfold CharArray.seg; simpl.
  - entailer!. constructor.
  - sep_apply (store_char_range (p + lo * 1) a).
    Intros.
    pose proof (IHl p (lo + 1) hi) as HI.
    unfold CharArray.seg in HI; simpl in HI.
    sep_apply HI.
    Intros.
    entailer!.
    constructor; [ | assumption ].
    unfold Byte.min_signed, Byte.max_signed in *. simpl in *. lia.
Qed.

Lemma char_full_range : forall p n l, CharArray.full p n l |-- “ int8_list l ”.
Proof.
  intros. sep_apply CharArray.full_to_seg. apply char_seg_range.
Qed.

Lemma sublist_sublist_gen : forall (X : list Z) a b r s,
  0 <= a -> 0 <= r -> r <= s -> s <= b - a -> b <= Zlength X ->
  sublist r s (sublist a b X) = sublist (a + r) (a + s) X.
Proof.
  intros X a b r s Ha Hr Hrs Hs Hb.
  apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite !Zlength_sublist by (try rewrite Zlength_sublist; lia). lia.
  - intro i. rewrite !Zlength_sublist by (try rewrite Zlength_sublist; lia). intro Hi.
    rewrite Znth_sublist by (try rewrite Zlength_sublist; lia).
    rewrite Znth_sublist by (try rewrite Zlength_sublist; lia).
    rewrite Znth_sublist by (try rewrite Zlength_sublist; lia).
    f_equal. lia.
Qed.
