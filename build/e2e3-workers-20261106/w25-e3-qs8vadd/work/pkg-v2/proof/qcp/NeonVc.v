(* Tactics and heap lemmas shared by the generated and hand-written proofs of the verification conditions of the NEON unit. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Require Export LaneBase NeonScalar NeonArrays CharRange Land7.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Ltac sep_mono := match goal with |- (_ ** _) |-- (_ ** _) => apply derivable1_sepcon_mono end.

Lemma ca_cat : forall p k n (L1 A : list Z) q,
  0 <= k -> 0 <= n -> q = p + k * sizeof(CHAR) ->
  CharArray.full p k L1 ** CharArray.full q n A |-- CharArray.full p (k + n) (L1 ++ A).
Proof.
  intros. subst q.
  pose proof (CharArray.full_merge_to_full p k (k + n) L1 A ltac:(lia)) as Hm.
  replace (k + n - k) with n in Hm by lia. exact Hm.
Qed.

Lemma orp_l : forall A B C : Assertion, A |-- B -> A |-- B || C.
Proof. intros. eapply derivable1_trans; [exact H | apply derivable1_orp_intros1]. Qed.
Lemma orp_r : forall A B C : Assertion, A |-- C -> A |-- B || C.
Proof. intros. eapply derivable1_trans; [exact H | apply derivable1_orp_intros2]. Qed.

Lemma ca_fin : forall p n m (l1 l2 : list Z), n = m -> l1 = l2 ->
  CharArray.full p n l1 |-- CharArray.full p m l2.
Proof. intros. subst. apply derivable1_refl. Qed.

Ltac ca_chain p k L1 := first
  [ multimatch goal with |- context[CharArray.full ?q ?n ?A] =>
      let H1 := fresh "Hc1" in let H2 := fresh "Hc2" in let H3 := fresh "Hc3" in
      assert (H1 : 0 <= k) by lia; assert (H2 : 0 <= n) by lia;
      assert (H3 : q = p + k * sizeof(CHAR)) by (first [reflexivity | simpl; lia]);
      sep_apply (ca_cat p k n L1 A q H1 H2 H3);
      ca_chain p (k + n) ((L1 ++ A)%list) end
  | idtac ].

Lemma uf_conv : forall p q n m, p = q -> n = m ->
  CharArray.undef_full p n |-- CharArray.undef_full q m.
Proof. intros. subst. apply derivable1_refl. Qed.

Ltac ufin := repeat first [ apply derivable1_refl | (apply uf_conv; [ simpl; lia | simpl; lia ]) | sep_mono ].

Ltac vc_unf :=
  try unfold UndefStructPredint8x8_t; try unfold UndefStructPredint8x16_t; try unfold UndefStructPredint16x8_t;
  try unfold UndefStructPredint16x4_t; try unfold UndefStructPredint32x4_t; try unfold UndefStructPreduint16x4_t;
  try unfold UndefStructPreduint32x2_t.

Ltac uconv := repeat first [ apply store_char_undef_store_char | apply store_short_undef_store_short
  | apply store_int_undef_store_int | apply store_ushort_undef_store_ushort | apply store_uint_undef_store_uint
  | sep_mono ].

Ltac vc_pure := first [ assumption | reflexivity | lia | auto ].

Ltac lia_ne := first [ lia | match goal with
  | H : ?a <> ?b |- _ => apply Z.lt_gt_cases in H; destruct H as [H|H]; lia_ne end ].

Ltac non_arith T := lazymatch T with (_ < _) => fail | (_ <= _) => fail | (_ > _) => fail | (_ >= _) => fail | (_ <> _) => fail | (_ = _) => fail | _ => idtac end.

Ltac vc_clr := repeat (match goal with H : ?T |- _ => non_arith T; clear H end).

Ltac vc_arith := vc_clr; try (simpl in *; rewrite ?Z.shiftr_div_pow2 in * by lia; simpl in *); vc_land;
  try rewrite ?Z.rem_mod_nonneg in * by lia; lia_ne.

Ltac vc_addr := simpl; try rewrite ?Z.add_0_r; repeat rewrite Z.add_assoc; simpl; try rewrite ?Z.add_0_r.
Ltac vc_addr1 := simpl; try rewrite ?Z.add_0_r; repeat (rewrite <- Z.add_assoc; simpl); try rewrite ?Z.add_0_r.
Ltac vc_fin := first [ solve [ vc_addr; cancel; repeat (solve [ vc_arith ]) ] | solve [ vc_addr1; cancel; repeat (solve [ vc_arith ]) ] ].

Ltac vc_resid := first
  [ solve [ cancel ] | solve [ vc_pure ] | solve [ vc_arith ]
  | solve [ vc_unf; csimpl; cancel; try vc_arith ] | solve [ vc_unf; cancel; try vc_arith ] | solve [ vc_unf; uconv ] | solve [ vc_unf; csimpl; ufin ] ].

Ltac vc_exs := first
  [ match goal with |- _ |-- EX _ : Z, _ => idtac end;
    match goal with v : Z |- _ => Exists v; vc_exs end
  | idtac ].

Ltac vc_auto := vc_unf; first
  [ solve [ intros; unfold derivable1, andp, coq_prop; intros; split; lia ]
  | solve [ intros; pre_process; subst; vc_exs; entailer!; try (solve [ vc_fin ]); try vc_resid ]
  | solve [ intros; pre_process; subst; vc_exs; entailer!; csimpl; entailer! ]
  | solve [ intros; pre_process; subst; try csimpl; entailer!;
            first [ solve [ vc_pure ] | solve [ vc_arith ] ] ]
  | solve [ intros; pre_process; subst; try csimpl; repeat (Exists _); entailer!; try cancel; try vc_arith ] ].
