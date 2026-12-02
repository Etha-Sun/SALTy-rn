(* Syntactic spatial matcher for the lowered AVX2 entailments: pairs LHS/RHS array atoms by address, no unification of list terms. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Local Open Scope sac.

Lemma mm_head : forall (a b L R : Assertion), L |-- R -> a |-- b -> L ** a |-- R ** b.
Proof. intros. apply derivable1_sepcon_mono; auto. Qed.

(* bring atom a to the right end of a left-nested chain; T' is the remainder *)
Lemma mm_perm : forall (h T a T' : Assertion), T |-- T' ** a -> T ** h |-- (T' ** h) ** a.
Proof.
  intros h T a T' H.
  eapply derivable1_trans; [ apply derivable1_sepcon_mono; [ exact H | apply derivable1_refl ] | ].
  eapply derivable1_trans; [ exact (proj2 (logic_equiv_sepcon_assoc _ _ _)) | ].
  eapply derivable1_trans; [ apply derivable1_sepcon_mono; [ apply derivable1_refl | apply derivable1_sepcon_comm ] | ].
  exact (proj1 (logic_equiv_sepcon_assoc _ _ _)).
Qed.

Lemma mm_base : forall a : Assertion, a |-- emp ** a.
Proof. intros. eapply derivable1_trans; [ apply derivable1_sepcon_emp_r | apply derivable1_sepcon_comm ]. Qed.

Lemma mm_lastL : forall (T x b : Assertion), T |-- emp -> x |-- b -> T ** x |-- b.
Proof.
  intros. eapply derivable1_trans; [ apply derivable1_sepcon_mono; [ exact H | exact H0 ] | ].
  eapply derivable1_trans; [ apply derivable1_sepcon_comm | apply derivable1_sepcon_emp_l ].
Qed.

Lemma mm_rhs_emp : forall (b L R : Assertion), L |-- R -> emp |-- b -> L |-- R ** b.
Proof.
  intros b L R H1 H2. eapply derivable1_trans; [ apply derivable1_sepcon_emp_r | ].
  apply derivable1_sepcon_mono; [ exact H1 | exact H2 ].
Qed.

Lemma mm_u64 : forall a n n' (l l' : list Z), n = n' -> l = l' -> UInt64Array.full a n l |-- UInt64Array.full a n' l'.
Proof. intros; subst; apply derivable1_refl. Qed.

Lemma mm_uc : forall a a' n n' (l l' : list Z), a = a' -> n = n' -> l = l' -> UCharArray.full a n l |-- UCharArray.full a' n' l'.
Proof. intros; subst; apply derivable1_refl. Qed.

Lemma mm_u64_u : forall a n n' (l : list Z), n = n' -> UInt64Array.full a n l |-- UInt64Array.undef_full a n'.
Proof. intros; subst; apply UInt64Array.full_to_undef_full. Qed.

Lemma mm_u64_uu : forall a n n', n = n' -> UInt64Array.undef_full a n |-- UInt64Array.undef_full a n'.
Proof. intros; subst; apply derivable1_refl. Qed.

Lemma mm_uc_u : forall a a' n n' (l : list Z), a = a' -> n = n' -> UCharArray.full a n l |-- UCharArray.undef_full a' n'.
Proof. intros; subst; apply UCharArray.full_to_undef_full. Qed.

Lemma mm_uc_uu : forall a a' n n', a = a' -> n = n' -> UCharArray.undef_full a n |-- UCharArray.undef_full a' n'.
Proof. intros; subst; apply derivable1_refl. Qed.

Lemma mm_emp_uc : forall a n (l : list Z), n = 0 -> UCharArray.full a n l |-- emp.
Proof.
  intros a n l Hn. subst n.
  apply (add_pure_split (Zlength l = 0) _ _ (UCharArray.full_Zlength a 0 l)).
  apply coq_prop_andp_left. intro H. apply Zlength_nil_inv in H. subst l.
  eapply derivable1_trans; [ apply (proj1 (UCharArray.full_empty a 0)) | ].
  apply coq_prop_andp_left. intros _. apply derivable1_refl.
Qed.

Lemma mm_emp_ucu : forall a n, n = 0 -> UCharArray.undef_full a n |-- emp.
Proof. intros; subst; apply (proj1 (UCharArray.undef_full_empty a)). Qed.

Lemma mm_expand : forall (L R x y b : Assertion), x ** y |-- b -> L |-- (R ** x) ** y -> L |-- R ** b.
Proof.
  intros L R x y b H1 H2. eapply derivable1_trans; [ exact H2 | ].
  eapply derivable1_trans; [ exact (proj2 (logic_equiv_sepcon_assoc R x y)) | ].
  apply derivable1_sepcon_mono; [ apply derivable1_refl | exact H1 ].
Qed.

Lemma zl_sub16 : forall (l : list Z) n, Zlength l = n -> 16 <= n -> Zlength (sublist 16 n l) = n - 16.
Proof. intros. rewrite Zlength_sublist by lia. lia. Qed.

Lemma ms : forall (a : addr) n (l : list Z), Zlength l = n -> 16 <= n ->
  UCharArray.full a 16 (sublist 0 16 l) ** UCharArray.full (a + 16 * sizeof ( UCHAR )) (n - 16) (sublist 16 n l) |-- UCharArray.full a n l.
Proof.
  intros a n l H1 H2.
  eapply derivable1_trans; [ apply UCharArray.full_merge_to_full with (n := 16) (m := n); lia | ].
  rewrite <- sublist_split by lia. rewrite sublist_self by lia. apply derivable1_refl.
Qed.

Lemma mm_nil_uc : forall a n (l : list Z), n = 0 -> l = nil -> emp |-- UCharArray.full a n l.
Proof. intros; subst. eapply derivable1_trans; [ | exact (proj2 (UCharArray.full_empty a 0)) ]. apply coq_prop_andp_right; [ apply derivable1_refl | reflexivity ]. Qed.

Lemma mm_merge : forall (a q n1 n2 : Z) (l1 l2 : list Z), q = a + n1 * sizeof ( UCHAR ) -> 0 <= n1 -> 0 <= n2 ->
  UCharArray.full a n1 l1 ** UCharArray.full q n2 l2 |-- UCharArray.full a (n1 + n2) (l1 ++ l2).
Proof.
  intros a q n1 n2 l1 l2 Hq H1 H2. subst q.
  pose proof (UCharArray.full_merge_to_full a n1 (n1 + n2) l1 l2 ltac:(lia)) as H.
  replace (n1 + n2 - n1) with n2 in H by lia. exact H.
Qed.

Lemma mm_merge2 : forall (T x y b Z : Assertion), x ** y |-- b -> T ** b |-- Z -> (T ** x) ** y |-- Z.
Proof.
  intros T x y b Z H1 H2.
  eapply derivable1_trans; [ exact (proj2 (logic_equiv_sepcon_assoc T x y)) | ].
  eapply derivable1_trans; [ | exact H2 ].
  apply derivable1_sepcon_mono; [ apply derivable1_refl | exact H1 ].
Qed.

Lemma sub_eq : forall (l : list Z) a a' b b', a = a' -> b = b' -> sublist a b l = sublist a' b' l.
Proof. intros; subst; reflexivity. Qed.

Lemma sub_app2 : forall (l : list Z) a b b' c c', b = b' -> c = c' -> 0 <= a <= b -> b <= c -> c <= Zlength l ->
  sublist a b l ++ sublist b' c l = sublist a c' l.
Proof. intros; subst b' c'. symmetry. apply sublist_split; lia. Qed.

Ltac mm_addr A := match A with
  | UInt64Array.full ?a _ _ => constr:(a)
  | UInt64Array.undef_full ?a _ => constr:(a)
  | UCharArray.full ?a _ _ => constr:(a)
  | UCharArray.undef_full ?a _ => constr:(a) end.

Ltac mm_kn k := match k with
  | ?a + ?b => match a with Zpos _ => match b with Zpos _ => let r := eval cbv in k in constr:(r) end end
  | _ => constr:(k)
  end.

Ltac mm_addk1 o k := match o with
  | Z0 => constr:(k)
  | Zpos _ => let r := eval cbv in (o + k) in constr:(r)
  | Zneg _ => let r := eval cbv in (o + k) in constr:(r)
  | ?x + ?c => match c with
      | Zpos _ => let c2 := eval cbv in (c + k) in constr:(x + c2)
      | Zneg _ => let c2 := eval cbv in (c + k) in constr:(x + c2)
      end
  | _ => constr:(o + k)
  end.

Ltac mm_addk o k0 := let k := mm_kn k0 in match k with
  | Zpos _ => mm_addk1 o k
  | Zneg _ => mm_addk1 o k
  | Z0 => mm_addk1 o k
  | _ => constr:(o + k)
  end.

Ltac mm_key a := match a with
  | ?b + ?k * sizeof ( UCHAR ) => let kb := mm_key b in
      match kb with (?bb, ?o) => let o2 := mm_addk o k in constr:((bb, o2)) end
  | _ => constr:((a, 0))
  end.

Ltac mm_find' L kab := match L with
  | ?T ** ?x => let ax := mm_addr x in let kx := mm_key ax in
      match constr:(kx) with kab => constr:(x) | _ => mm_find' T kab end
  | ?x => let ax := mm_addr x in let kx := mm_key ax in match constr:(kx) with kab => constr:(x) end
  end.

Ltac mm_find L ab := let kab := mm_key ab in mm_find' L kab.

Ltac zl := match goal with
  | |- Zlength (sublist 16 ?n ?l) = _ => rewrite (zl_sub16 l n); [ lia | zl | lia ]
  | _ => lia
  end.

Ltac mm_step_table := match goal with
  | |- ?L |-- _ ** UCharArray.full ?a ?n ?l =>
      assert_fails (match L with context [UCharArray.full _ _ l] => idtac end);
      let v := eval cbv in n in
      assert_succeeds (assert (16 <= v) by (vm_compute; congruence));
      eapply mm_expand; [ apply ms; [ zl | lia ] | ]
  end.

Ltac mm_bring a := match goal with
  | |- ?T ** ?x |-- _ =>
      first [ (constr_eq x a; apply derivable1_refl)
            | apply (mm_perm x T a); mm_bring a ]
  | |- _ |-- _ => apply mm_base
  end.

Ltac mm_side := first [ reflexivity | lia | (rewrite sublist_self by lia; reflexivity) | idtac ].

Ltac mm_atom := first
  [ apply mm_u64 | apply mm_u64_u | apply mm_u64_uu
  | apply mm_uc | apply mm_uc_u | apply mm_uc_uu ].

Ltac emp_close := first [ apply derivable1_refl
  | (eapply derivable1_trans; [ apply derivable1_sepcon_mono; [ emp_close | apply derivable1_refl ] | apply derivable1_sepcon_emp_l ]) ].

Ltac mm_nil := first [ reflexivity | (rewrite Zsublist_nil by lia; reflexivity) | (apply Zsublist_nil; lia) | (simpl; reflexivity) | idtac ].

Ltac mm_step_empty := match goal with
  | |- _ |-- _ ** UCharArray.full _ ?n _ =>
      eapply mm_rhs_emp; [ | apply mm_nil_uc; [ lia | mm_nil ] ]
  end.

Ltac mm_step_match := match goal with
  | |- ?L |-- _ ** ?b =>
      let ab := mm_addr b in
      let a := mm_find L ab in
      eapply derivable1_trans; [ mm_bring a | ];
      eapply mm_head; [ | mm_atom; mm_side ]
  end.

Ltac mm_step_last := match goal with
  | |- ?L |-- ?b =>
      match b with _ ** _ => fail 1 | _ => idtac end;
      first [ (mm_atom; mm_side)
            | (let ab := mm_addr b in let a := mm_find L ab in
               eapply derivable1_trans; [ mm_bring a | ];
               eapply mm_lastL; [ emp_close | mm_atom; mm_side ]) ]
  end.

Ltac mm_to_emp := match goal with
  | |- ?L |-- ?R => first [ (constr_eq L R; apply derivable1_refl)
     | (eapply mm_lastL; [ mm_to_emp | first [ (apply mm_emp_uc; lia) | (apply mm_emp_ucu; lia) | apply derivable1_refl ] ]) ] end.

Ltac mm_step_final := match goal with
  | |- ?L |-- UCharArray.full _ ?n _ =>
      match L with _ ** _ => idtac end;
      eapply derivable1_trans; [ | apply mm_nil_uc; [ lia | mm_nil ] ]; mm_to_emp
  end.

Ltac mm_step_close := match goal with |- ?L |-- emp => match L with _ ** _ => solve [ mm_to_emp ] end end.

Ltac syn_refl := match goal with |- ?x = ?y => constr_eq x y; reflexivity end.
Ltac mm_arith := first [ lia | (rewrite ?sizeof_uchar in *; lia) ].
Ltac mm_lside := first [ syn_refl
  | (repeat (rewrite Zsublist_Zsublist by lia);
     first [ syn_refl | (apply sub_eq; mm_arith) | (apply sub_app2; mm_arith) ]) ].
Ltac mm_side_strict := first [ syn_refl | mm_arith | mm_lside ].
Ltac mm_side2 := first [ syn_refl | mm_arith | mm_lside | (rewrite sublist_self by lia; reflexivity) | idtac ].

Ltac mm_step_match_s := match goal with
  | |- ?L |-- _ ** ?b =>
      let ab := mm_addr b in
      let a := mm_find L ab in
      eapply derivable1_trans; [ mm_bring a | ];
      eapply mm_head; [ | mm_atom; mm_side_strict ]
  end.

Ltac mm_step_last_s := match goal with
  | |- ?L |-- ?b =>
      match b with _ ** _ => fail 1 | _ => idtac end;
      let ab := mm_addr b in let a := mm_find L ab in
      eapply derivable1_trans; [ mm_bring a | ];
      eapply mm_lastL; [ mm_to_emp | mm_atom; mm_side_strict ]
  end.

Ltac mm_try_cand x a n1 y :=
  match y with UCharArray.full ?q _ _ =>
    assert_succeeds (assert (q = a + n1 * sizeof ( UCHAR )) by mm_arith);
    eapply derivable1_trans; [ mm_bring x | ];
    eapply derivable1_trans; [ mm_bring y | ];
    eapply mm_merge2; [ eapply mm_merge; [ mm_arith | mm_arith | mm_arith ] | ]
  end.

Ltac mm_merge_cands L x a n1 := match L with
  | ?T ** ?y => first [ mm_try_cand x a n1 y | mm_merge_cands T x a n1 ]
  | ?y => mm_try_cand x a n1 y
  end.

Ltac mm_do_merge L ab :=
  let x := mm_find L ab in
  match x with UCharArray.full ?a ?n1 _ => mm_merge_cands L x a n1 end.

Ltac mm_step_merge := match goal with
  | |- ?L |-- _ ** ?b => let ab := mm_addr b in mm_do_merge L ab
  | |- ?L |-- ?b => match b with _ ** _ => fail 1 | _ => idtac end; let ab := mm_addr b in mm_do_merge L ab
  end.

Ltac mm_step_match2 := match goal with
  | |- ?L |-- _ ** ?b =>
      let ab := mm_addr b in
      let a := mm_find L ab in
      eapply derivable1_trans; [ mm_bring a | ];
      eapply mm_head; [ | mm_atom; mm_side2 ]
  end.

Ltac mm_step_last2 := match goal with
  | |- ?L |-- ?b =>
      match b with _ ** _ => fail 1 | _ => idtac end;
      let ab := mm_addr b in let a := mm_find L ab in
      eapply derivable1_trans; [ mm_bring a | ];
      eapply mm_lastL; [ mm_to_emp | mm_atom; mm_side2 ]
  end.

Ltac mm_step := first [ mm_step_empty | mm_step_table | mm_step_match_s | mm_step_last_s | mm_step_merge | mm_step_match2 | mm_step_last2 | mm_step_final | mm_step_close ].

Ltac mm_loop := repeat mm_step.

Lemma mm_lsplit : forall (T x x1 x2 Z : Assertion), x |-- x1 ** x2 -> (T ** x1) ** x2 |-- Z -> T ** x |-- Z.
Proof.
  intros T x x1 x2 Z H1 H2.
  eapply derivable1_trans; [ apply derivable1_sepcon_mono; [ apply derivable1_refl | exact H1 ] | ].
  eapply derivable1_trans; [ exact (proj1 (logic_equiv_sepcon_assoc T x1 x2)) | exact H2 ].
Qed.

Ltac mm_lsplit_at a n m := eapply derivable1_trans; [ mm_bring a | ];
  eapply mm_lsplit; [ apply (UCharArray.full_split_to_full _ n m); lia | ].

Goal forall (a : Z) (TB : list Z), emp ** UCharArray.full a (256 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16) (sublist 16 (256 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16 - 16) TB) |-- emp.
Proof. intros. mm_loop. Qed.
