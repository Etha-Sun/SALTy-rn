(* Closing tactics for the lane equations of the lowered AVX2 entailments. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From AvxL Require Import AvxModel AvxLists AvxStructModel.
Require Import Logic.LogicGenerator.demo932.Interface.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import SetsClass.SetsClass. Import SetsNotation.
From LutSpec Require Import LutSpec.
From AvxP Require Import LutAvx AvxChain AvxVec AvxRange AvxMatch.
Local Open Scope Z_scope.
Import Snaive_C_Rules64.
Local Open Scope sets.
Local Open Scope sac.
Import ListNotations.

Ltac idx_norm := repeat match goal with |- context[av_ldw _ ?e] => let e' := eval cbv in e in progress change e with e' end.

Ltac lane := repeat (rewrite Zsublist_Zsublist by lia);
  rewrite ?load16_v2, ?bcast_v2, ?xor_v4;
  repeat (rewrite av_ldw_sublist by lia);
  unfold tw, tw_lo; cbn [Z.ltb Z.compare Z.eqb]; cbv iota; idx_norm; reflexivity.

Lemma sub_app' : forall (l : list Z) a b b' c, b = b' -> 0 <= a <= b -> b <= c -> c <= Zlength l ->
  sublist a b l ++ sublist b' c l = sublist a c l.
Proof. intros; subst b'. symmetry. apply sublist_split; lia. Qed.

Ltac chunks_eq := repeat (rewrite Zsublist_Zsublist by lia); repeat (rewrite sub_app' by lia);
  rewrite sublist_self by lia; reflexivity.

Ltac pure_split := repeat (match goal with |- _ |-- ?a && ?b => apply _derivable1_andp_intros end).

Ltac simp_pure := try rewrite Z.sub_diag in *; try rewrite Z.sub_0_r in *;
  first [ lia | reflexivity | (rewrite Zsublist_nil by lia; reflexivity) | (rewrite sublist_self by lia; reflexivity) | (apply Zsublist_nil; lia) ].

Ltac pure_close := first
  [ (apply dump_spatial_left; solve [ lane ])
  | (apply dump_spatial_left; solve [ chunks_eq ])
  | (apply dump_spatial_left; solve [ simp_pure ])
  | apply derivable1_andp_elim2 ].

(* ---- chain equation of the 16-byte block ---- *)
Lemma lenX16 : forall (A : list Z) k N, 0 <= k -> k + 16 <= N -> Zlength A = N ->
  Zlength (sublist 0 16 (sublist k N A)) = 16.
Proof. intros. rewrite Zlength_sublist by (rewrite ?Zlength_sublist by lia; lia). lia. Qed.

Ltac need_atoms C := match C with
  | ?X ** ?Y => need_atoms X; need_atoms Y
  | UCharArray.full _ _ ?l => match l with
      | av_wbytes _ => idtac
      | lut_list _ _ => idtac
      | _ => need_byte l
      end
  | _ => idtac
  end.

Ltac need_all := match goal with |- ?C |-- _ => need_atoms C end.

Ltac conv_eq := try (autorewrite with avxv); with_strategy opaque [av_xor av_pshufb av_sub8 av_subs8 av_ldw av_set1_8] reflexivity.
Strategy opaque [av_xor av_pshufb av_sub8 av_subs8 av_ldw av_set1_8].

Ltac solve_chain16 :=
  match goal with
  | |- ?S ++ av_wbytes ?v = _ =>
    match v with context[av_load16_l (sublist 0 16 (sublist ?k ?N ?A))] =>
    match v with context[tw ?TB _ _] =>
      let E := fresh "E" in
      assert (E : av_wbytes v = lut_list TB (sublist 0 16 (sublist k N A))) by
        (rewrite <- (chunk16 TB (sublist 0 16 (sublist k N A))) by first [ assumption | (apply lenX16; first [ lia | mm_arith | assumption ]) ];
         conv_eq);
      rewrite E; clear E;
      rewrite <- lut_list_app; f_equal; mm_lside
    end end
  end.

Ltac zlen := repeat (rewrite Zlength_sublist by zlen); mm_arith.

Ltac chunks_eq2 := repeat (rewrite Zsublist_Zsublist by mm_arith); repeat (rewrite sub_app' by mm_arith);
  first [ syn_refl | (apply sub_eq; mm_arith) ].

Ltac rwchain chunk v TB L := let E := fresh "E" in
  assert (E : av_wbytes v = lut_list TB L) by
    (rewrite <- (chunk TB L) by first [ assumption | zlen ]; conv_eq);
  rewrite E; clear E.

Ltac solve_chains := repeat match goal with
  | |- context[av_wbytes ?v] => match v with context[tw ?TB _ _] =>
      first [ (match v with context[av_load16_l ?L] => rwchain chunk16 v TB L end)
            | (match v with context[av_load32_l ?L] => rwchain chunk32 v TB L end) ] end
  end.

Ltac solve_chain := solve_chains; repeat (rewrite <- lut_list_app); f_equal; chunks_eq2.

Ltac inst_w := match goal with |- _ |-- “ ?x = _ ” => is_evar x; apply dump_spatial_left; reflexivity end.

Ltac simp_ar := (try (rewrite ?sizeof_uchar in *)); (try (simpl Z.land));
  repeat match goal with H : ?P |- _ =>
    lazymatch P with
    | context [sublist _ _ _] => fail
    | context [Z.land _ _] => progress (try (rewrite ?sizeof_uchar in H); simpl Z.land in H)
    end end.

Lemma b15 : forall b : Z, 0 < b -> b < 16 -> b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7 \/ b = 8 \/ b = 9 \/ b = 10 \/ b = 11 \/ b = 12 \/ b = 13 \/ b = 14 \/ b = 15.
Proof. intros; lia. Qed.

Ltac bnum := match goal with H1 : 0 < ?b, H2 : ?b < 16 |- _ => is_var b;
    destruct (b15 b H1 H2) as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]; subst b end;
  simp_ar;
  first [ (exfalso; lia) | lia | conv_eq ].

Ltac land_close := match goal with |- context [Z.land _ _] => idtac | |- _ |-- “ _ ” => idtac end; timeout 120 (first [ (apply dump_spatial_left; solve [ bnum ]) | solve [ bnum ] ]).

Ltac norm_k := repeat match goal with
  | H : ?x = ?e |- _ => is_var x; assert_fails (is_var e); subst x
  end.

Lemma lut_sub : forall TB a b (L : list Z), sublist a b (lut_list TB L) = lut_list TB (sublist a b L).
Proof. intros. unfold sublist, lut_list. rewrite firstn_map, skipn_map. reflexivity. Qed.

Lemma tail_pref : forall TB (A : list Z) k N r, Zlength TB = 256 -> Forall byte TB ->
  Forall byte (sublist 0 16 (sublist k N A)) -> Zlength A = N -> 0 <= k -> k + 16 <= N -> 0 <= r -> r <= 16 ->
  sublist 0 r (av_w2 (W16 TB (xin A k N 0)) (W16 TB (xin A k N 1))) = lut_list TB (sublist k (k + r) A).
Proof.
  intros TB A k N r HTL HT HL HA Hk HkN Hr0 Hr1.
  assert (E : av_w2 (W16 TB (xin A k N 0)) (W16 TB (xin A k N 1)) = lut_list TB (sublist 0 16 (sublist k N A))).
  { rewrite <- (chunk16 TB (sublist 0 16 (sublist k N A))) by first [ assumption | (apply lenX16; lia) ].
    reflexivity. }
  rewrite E, lut_sub, Zsublist_Zsublist00 by lia.
  rewrite Zsublist_Zsublist by lia.
  replace (0 + k) with k by lia. replace (r + k) with (k + r) by lia. reflexivity.
Qed.

Lemma sub_cat : forall (l : list Z) a b b' c, b = b' -> 0 <= a <= b -> b <= c <= Zlength l ->
  sublist a b l ++ sublist b' c l = sublist a c l.
Proof. intros; subst b'. symmetry. apply sublist_split; lia. Qed.

Lemma sub_cat2 : forall (l r : list Z) a b b' c, b = b' -> 0 <= a <= b -> b <= c <= Zlength l ->
  sublist a b l ++ (sublist b' c l ++ r) = sublist a c l ++ r.
Proof. intros. rewrite app_assoc, sub_cat by assumption. reflexivity. Qed.

Ltac rm_nil := repeat match goal with |- context [sublist ?a ?b ?l] =>
  assert_succeeds (assert (b <= a) by lia); rewrite (Zsublist_nil l a b ltac:(lia)) end.

Ltac cat_norm :=
  match goal with |- @eq (list Z) _ _ => idtac end;
  repeat rewrite ?Z.sub_diag, ?Z.sub_0_r;
  repeat (rewrite Zsublist_Zsublist by lia);
  repeat rewrite ?Z.add_0_l, ?Z.sub_add;
  rm_nil; repeat rewrite ?app_nil_r, ?app_nil_l;
  repeat rewrite <- app_assoc;
  repeat first [ rewrite sub_cat2 by lia | rewrite sub_cat by lia ];
  first [ reflexivity | (apply sublist_self; lia) | (symmetry; apply sublist_self; lia) ].

Ltac syn_hyp := match goal with H : ?T |- ?G => constr_eq T G; exact H end.

Ltac tail_close := match goal with
  | |- context [sublist 0 ?r (av_w2 (W16 ?TB (xin ?A ?k ?N 0)) (W16 _ (xin _ _ _ 1)))] =>
      rewrite (tail_pref TB A k N r) by (first [ syn_hyp | lia ]);
      rewrite <- lut_list_app; f_equal; apply sub_app2; lia
  end.

(* ---- tail-stage lane goals: case split on the remaining batch, then evaluate the tv stages ---- *)
Lemma word_xin : forall A k N h, Zlength A = N -> 0 <= k -> k + 16 <= N -> 0 <= h <= 1 ->
  Forall byte (sublist 0 16 (sublist k N A)) -> word (xin A k N h).
Proof.
  intros A k N h HA Hk HN Hh HF. unfold xin. apply word_ldw; [ assumption | lia | ].
  rewrite Zlength_sublist by (rewrite Zlength_sublist by lia; lia). lia.
Qed.

Lemma uln8b : forall x, 0 <= x < 256 -> unsigned_last_nbits x 8 = x.
Proof. intros. unfold unsigned_last_nbits. change (2 ^ 8) with 256. apply Z.mod_small. lia. Qed.

Lemma Znth0_v2 : forall a b, Znth 0 (av_v2 a b) 0 = a. Proof. reflexivity. Qed.
Lemma Znth1_v2 : forall a b, Znth 1 (av_v2 a b) 0 = b. Proof. reflexivity. Qed.

Ltac closedz a := let v := eval vm_compute in a in match v with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end.
Ltac eval_bools := repeat match goal with
  | |- context [(?a =? ?b)] => closedz a; closedz b; let v := eval vm_compute in (a =? b) in change (a =? b) with v
  | |- context [(?a <=? ?b)] => closedz a; closedz b; let v := eval vm_compute in (a <=? b) in change (a <=? b) with v
  end.

Ltac drop_big := repeat match goal with H : ?P |- _ => lazymatch P with context [Forall _ _] => clear H end end.

Ltac tail_fin_split :=
  match goal with |- context [W16 ?TB (xin ?A ?k ?N 0)] =>
    let HW0 := fresh "HW0" in let HW1 := fresh "HW1" in
    assert (HW0 : word (W16 TB (xin A k N 0))) by (apply W16_word; apply word_xin; first [ assumption | lia ]);
    assert (HW1 : word (W16 TB (xin A k N 1))) by (apply W16_word; apply word_xin; first [ assumption | lia ]);
    drop_big;
    generalize dependent (W16 TB (xin A k N 1)); generalize dependent (W16 TB (xin A k N 0));
    intros ?Y0 HW0 ?Y1 HW1
  end.

Ltac wtac2 := repeat first [ assumption | apply word_srli64_32 | apply word_srli32_16 ].

Ltac tail_fin_eval :=
  eval_bools; cbv beta iota zeta delta [tv tvp tv1 tv2 tv3]; eval_bools; cbv iota beta zeta; cbn [fst snd];
  try (unfold av_storel_l, av_srli32_l, av_srli64_l, av_unpackhi_l);
  rewrite ?Znth0_v2, ?Znth1_v2;
  try (unfold av_v2; cbn [map]);
  rewrite ?av_w2_app;
  repeat first [ rewrite ext8_0 | rewrite F2 by wtac2 | rewrite F1 by wtac2 | rewrite F1w by (first [ assumption | lia ]) ];
  cbv beta iota.

Ltac tail_fin :=
  match goal with |- context [tv _ _ _ _ _] => idtac end;
  tail_fin_split;
  match goal with H1 : 0 < ?b, H2 : ?b < 16 |- _ => is_var b;
    destruct (b15 b H1 H2) as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]; subst b end;
  simp_ar;
  first [ (exfalso; lia) | (tail_fin_eval; reflexivity) ].

Ltac fin_last := unfold av_bytes; rewrite uln8b;
  [ (cbn; reflexivity) | (cbn; match goal with |- context [wb ?w ?i] => pose proof (wb_range w i) as Hr; unfold byte in Hr; lia end) ].

Ltac tail_fin_last :=
  match goal with |- context [tv _ _ _ _ _] => idtac end;
  tail_fin_split;
  match goal with H1 : 0 < ?b, H2 : ?b < 16 |- _ => is_var b;
    destruct (b15 b H1 H2) as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]; subst b end;
  simp_ar;
  first [ (exfalso; lia) | (tail_fin_eval; fin_last) ].

Lemma uc_undef_emp : forall p n, n = 0 -> UCharArray.undef_full p n |-- emp.
Proof. intros p n H. subst. apply (proj1 (UCharArray.undef_full_empty p)). Qed.

Ltac undef0 := match goal with |- UCharArray.undef_full _ _ |-- emp => apply uc_undef_emp; bnum end.
