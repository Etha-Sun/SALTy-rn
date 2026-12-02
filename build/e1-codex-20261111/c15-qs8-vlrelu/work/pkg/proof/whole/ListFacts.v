From Coq Require Import ZArith Lia List.
From NeonLib Require Import NeonLib.
From Qlr Require Import Model MemoryFacts SemanticFacts.
Import ListNotations. Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.

Lemma byte_list_firstn : forall n A,
 qlr_byte_list A -> qlr_byte_list(firstn n A).
Proof.
 unfold qlr_byte_list. induction n; intros A H; destruct A; simpl; try constructor; inversion H; auto.
Qed.
Lemma byte_list_skipn : forall n A,
 qlr_byte_list A -> qlr_byte_list(skipn n A).
Proof.
 unfold qlr_byte_list. induction n; intros A H; simpl; auto. destruct A; simpl; try constructor. inversion H; auto.
Qed.
Lemma byte_list_window : forall k n (A:list Z),
 qlr_byte_list A -> qlr_byte_list(win_get k n A).
Proof. intros. unfold win_get,sublist. apply byte_list_skipn,byte_list_firstn. assumption. Qed.

Lemma window_length : forall k n (A:list Z),
 0<=k -> 0<=n -> k+n<=Zlength A -> Zlength(win_get k n A)=n.
Proof.
 intros. unfold win_get. rewrite Zlength_correct,sublist_length by lia.
 rewrite Z2Nat.id by lia. lia.
Qed.

Lemma values_append : forall k n z pm nm o A,
 0<=k -> 0<=n -> k+n<=Zlength A ->
 qlr_values(k+n)z pm nm o A =
 qlr_values k z pm nm o A ++ qlr_values n z pm nm o (win_get k n A).
Proof.
 intros k n z pm nm o A Hk Hn Hl.
 unfold qlr_values. rewrite (firstn_all2 (n:=Z.to_nat n) (win_get k n A)).
 2: { pose proof(window_length k n A Hk Hn Hl). rewrite Zlength_correct in H. lia. }
 change (map (fun x=>qlr_neon_lane x z pm nm o) (sublist 0 (k+n) A) =
 map (fun x=>qlr_neon_lane x z pm nm o) (sublist 0 k A) ++
 map (fun x=>qlr_neon_lane x z pm nm o) (sublist k (k+n) A)).
 rewrite (sublist_split 0 (k+n) k A) by lia. apply map_app.
Qed.

Lemma char_merge : forall p k n L R,
 0<=k -> 0<=n ->
 CharArray.full p k L ** CharArray.full(p+k)n R |--
 CharArray.full p (k+n)(L++R).
Proof.
 intros p k n LL RR Hk Hn. pose proof (CharArray.full_merge_to_full p k (k+n) LL RR ltac:(lia)) as Hm.
 cbn [sizeof_front_end_type] in Hm. rewrite Z.mul_1_r in Hm.
 replace (k+n-k) with n in Hm by lia. exact Hm.
Qed.
Print Assumptions values_append.
Print Assumptions char_merge.

Lemma values_prefix : forall n m z pm nm o A,
 0<=n<=m -> firstn(Z.to_nat n)(qlr_values m z pm nm o A)=qlr_values n z pm nm o A.
Proof.
 intros. unfold qlr_values. rewrite firstn_map,firstn_firstn.
 rewrite Nat.min_l by lia. reflexivity.
Qed.
Lemma values_window : forall k d m z pm nm o A,
 0<=k -> 0<=d -> 0<=m -> d+m<=8 -> k+8<=Zlength A ->
 win_get d m (qlr_values 8 z pm nm o (win_get k 8 A))=
 qlr_values m z pm nm o (win_get(k+d)m A).
Proof.
 intros k d m z pm nm o A Hk Hd Hm Hdm Hl.
 apply(proj2(list_eq_ext _ _ 0)). split.
 - rewrite window_length.
   + rewrite values_length.
     * reflexivity.
     * rewrite window_length by lia. lia.
   + assumption.
   + assumption.
   + rewrite values_length by (rewrite window_length by lia;lia). lia.
 - intros j Hj.
   assert(Hj0:0<=j<m).
   { rewrite window_length in Hj by (try assumption;rewrite values_length by (rewrite window_length by lia;lia);lia). exact Hj. }
   unfold win_get at 1. rewrite Znth_sublist by lia.
   rewrite values_nth by (try lia;rewrite window_length by lia;lia).
   rewrite values_nth by (try lia;rewrite window_length by lia;lia).
   unfold win_get. repeat rewrite Znth_sublist by lia. f_equal. f_equal. lia.
Qed.
Print Assumptions values_window.

Lemma char_extend_values : forall p k m z pm nm o A,
 0<=k -> 0<=m -> k+m<=Zlength A ->
 CharArray.full p k (qlr_values k z pm nm o A) **
 CharArray.full(p+k)m (qlr_values m z pm nm o (win_get k m A)) |--
 CharArray.full p(k+m)(qlr_values(k+m)z pm nm o A).
Proof.
 intros. eapply derivable1_trans.
 - apply char_merge; lia.
 - rewrite <- values_append by lia. apply derivable1_refl.
Qed.
Print Assumptions char_extend_values.

Lemma sublist_full : forall n(A:list Z),Zlength A=n -> sublist 0 n A=A.
Proof.
 intros n A H. subst n. unfold sublist. simpl.
 rewrite Zlength_correct,Nat2Z.id. apply firstn_all.
Qed.
Print Assumptions sublist_full.

Lemma values_suffix : forall k hi m z pm nm o A,
 0<=k -> 0<=m -> k+m<=hi -> hi<=Zlength A ->
 qlr_values m z pm nm o (sublist k hi A)=qlr_values m z pm nm o (win_get k m A).
Proof.
 intros. apply(proj2(list_eq_ext _ _ 0)). split.
 - repeat rewrite values_length by (try rewrite window_length by lia;try rewrite Zlength_correct,sublist_length by lia;lia). reflexivity.
 - intros j Hj. rewrite values_length in Hj by (rewrite Zlength_correct,sublist_length by lia;lia).
   repeat rewrite values_nth by (try rewrite window_length by lia;try rewrite Zlength_correct,sublist_length by lia;lia).
   unfold win_get. repeat rewrite Znth_sublist by lia. reflexivity.
Qed.
Print Assumptions values_suffix.
