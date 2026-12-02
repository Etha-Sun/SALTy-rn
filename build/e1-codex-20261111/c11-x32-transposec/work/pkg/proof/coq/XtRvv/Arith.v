(* Generic proof-search tactics for the verification conditions of the x32-transposec units (both ISAs). *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Require Import XtRvv.NeonModel XtRvv.HelperFacts XtRvv.Bits.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

(* Euclidean-division facts for every  a / k  and  a mod k  (k = 2, 4, 2^64) occurring in the goal or hypotheses, so that plain
   lia suffices (Z.to_euclidean_division_equations on the whole context is far too slow) *)
Ltac vc_ediv a k :=
  pose proof (Z.div_mod a k ltac:(lia)); pose proof (Z.mod_pos_bound a k ltac:(lia)).

(* syntactic membership (a plain `context [a]` test would also match a inside a larger term such as  a mod 4) *)
Ltac vc_inl a l :=
  lazymatch l with
  | nil => constr:(false)
  | a :: _ => constr:(true)
  | _ :: ?r => vc_inl a r
  end.
Ltac vc_notin a l := let b := vc_inl a l in lazymatch b with true => fail | _ => idtac end.

Ltac vc_collect_k k l kont :=
  first
  [ multimatch goal with
    | |- context [?a / k] => vc_notin a l; vc_collect_k k constr:(a :: l) kont
    | H : context [?a / k] |- _ => vc_notin a l; vc_collect_k k constr:(a :: l) kont
    | |- context [?a mod k] => vc_notin a l; vc_collect_k k constr:(a :: l) kont
    | H : context [?a mod k] |- _ => vc_notin a l; vc_collect_k k constr:(a :: l) kont
    end
  | kont l ].

Ltac vc_ediv_all k l :=
  lazymatch l with
  | nil => idtac
  | ?a :: ?r => try (vc_ediv a k); vc_ediv_all k r
  end.

Ltac vc_euclid :=
  once (vc_collect_k 2 (@nil Z) ltac:(fun l => vc_ediv_all 2 l));
  once (vc_collect_k 4 (@nil Z) ltac:(fun l => vc_ediv_all 4 l));
  once (vc_collect_k 18446744073709551616 (@nil Z) ltac:(fun l => vc_ediv_all 18446744073709551616 l)).


(* a plain lia that fails on a large context can run for minutes: always add the division / product facts first (cheap) *)
Ltac zl := first [ lia | (vc_euclid; lia) ].

Lemma xt_strideok_iff : forall w h s, xt_strideok w h s = 1 -> w = 1 \/ 4 * h <= s.
Proof.
  intros w h s H. unfold xt_strideok in H.
  destruct (Z.eqb_spec w 1); [left; assumption |].
  destruct (Z.leb_spec (4 * h) s); [right; assumption | simpl in H; discriminate].
Qed.

Lemma xt_strideok_intro : forall w h s, (w = 1 \/ 4 * h <= s) -> xt_strideok w h s = 1.
Proof.
  intros w h s [H | H]; unfold xt_strideok.
  - rewrite (proj2 (Z.eqb_eq w 1) H). reflexivity.
  - rewrite (proj2 (Z.leb_le (4 * h) s) H). rewrite Bool.orb_true_r. reflexivity.
Qed.

Lemma xt_ok_cases : forall c rem os, (c < rem /\ xt_ok c rem os = c * os) \/ (rem <= c /\ xt_ok c rem os = 0).
Proof.
  intros. unfold xt_ok. destruct (Z.ltb_spec c rem); [left | right]; split; auto; lia.
Qed.

(* nonlinear equality  a * b = 0  with 0 < a  gives  b = 0 *)
Ltac vc_mul0 :=
  repeat match goal with
  | H : ?a * ?b = 0 |- _ =>
      apply Z.mul_eq_0 in H; destruct H as [H | H]; [ exfalso; zl | ]
  end.

(* Z.quot / Z.rem on non-negative operands are Z.div / Z.modulo *)
Ltac vc_quot :=
  repeat match goal with
  | |- context [?a ÷ ?b] => rewrite (Z.quot_div_nonneg a b) by zl
  | H : context [?a ÷ ?b] |- _ => rewrite (Z.quot_div_nonneg a b) in H by zl
  | |- context [?a % ?b] => rewrite (Z.rem_mod_nonneg a b) by zl
  | H : context [?a % ?b] |- _ => rewrite (Z.rem_mod_nonneg a b) in H by zl
  end.

Ltac vc_strideok :=
  repeat match goal with
  | H : xt_strideok ?w ?h ?s = 1 |- _ => apply xt_strideok_iff in H
  end.

Ltac vc_ul := unfold unsigned_last_nbits in *; change (2 ^ 64) with 18446744073709551616 in *.

(* drop the equalities  x = e  whose left-hand variable does not occur in the goal *)
Ltac vc_clear_eqs :=
  repeat match goal with
  | H : ?x = _ |- _ =>
      is_var x;
      lazymatch goal with |- context [x] => fail | _ => idtac end;
      assert_fails (match goal with
                    | H2 : ?T |- _ => tryif constr_eq H2 H then fail else (lazymatch T with context [x] => idtac end)
                    end);
      clear H
  end.

Ltac vc_sz := try (rewrite ?sizeof_uint, ?sizeof_float, ?sizeof_uchar, ?sizeof_int in * ).

Lemma xt_doz_cases : forall a b, (b < a /\ xt_doz a b = a - b) \/ (a <= b /\ xt_doz a b = 0).
Proof. intros. unfold xt_doz. destruct (Z.ltb_spec b a); [left | right]; split; auto; lia. Qed.

(* the helper functions of the units: doz *)
Ltac vc_doz :=
  repeat match goal with
  | H : context [xt_doz ?a ?b] |- _ =>
      let E := fresh "Hdoz" in
      destruct (xt_doz_cases a b) as [[? E] | [? E]]; rewrite E in *; clear E
  | |- context [xt_doz ?a ?b] =>
      let E := fresh "Hdoz" in
      destruct (xt_doz_cases a b) as [[? E] | [? E]]; rewrite E in *; clear E
  end.

Lemma xt_div4_sub4 : forall x, (x - 4 + 3) / 4 = (x + 3) / 4 - 1.
Proof. intros. replace (x - 4 + 3) with ((x + 3) + (-1) * 4) by lia. rewrite Z.div_add by lia. lia. Qed.

(* substitute the small definitions  x = e  (no pointer arithmetic inside e) *)
Ltac vc_subst_small :=
  repeat match goal with
  | H : ?x = ?e |- _ =>
      is_var x;
      assert_fails (match e with context [unsigned_last_nbits _ _] => idtac end);
      assert_fails (match e with context [xt_ok _ _ _] => idtac end);
      subst x
  end.

Ltac vc_prep := vc_sz; vc_strideok; vc_clear_eqs; vc_subst_small; vc_doz; vc_quot; try (unfold xt_rd in *); vc_mul0; vc_ul; try (rewrite ?xt_div4_sub4 in *).

(* xt_ok c rem os: split on whether c < rem *)
Ltac vc_ok :=
  repeat match goal with
  | |- context [xt_ok ?c ?r ?o] =>
      let H := fresh "Hok" in
      destruct (xt_ok_cases c r o) as [[? H] | [? H]]; rewrite H in *; clear H
  | H0 : context [xt_ok ?c ?r ?o] |- _ =>
      let H := fresh "Hok" in
      destruct (xt_ok_cases c r o) as [[? H] | [? H]]; rewrite H in *; clear H
  end.

(* split only on the xt_ok instances of the goal (the same instance in the hypotheses is rewritten along);
   splitting on every instance of the hypotheses multiplies the branches (2^#pointers) for nothing *)
Ltac vc_ok_goal :=
  repeat match goal with
  | |- context [xt_ok ?c ?r ?o] =>
      let H := fresh "Hok" in
      destruct (xt_ok_cases c r o) as [[? H] | [? H]]; rewrite H in *; clear H
  end.

(* products with a fixed non-negative factor s (a stride): for every multiplier a occurring as a*s in the goal or the
   hypotheses add  0 <= a -> 0 <= a*s  and  a <= B -> a*s <= B*s  (B = the bound that occurs in xt_nin / xt_nout),
   so that lia can treat a*s as an atom *)
Ltac vc_collect s l k :=
  first
  [ multimatch goal with
    | |- context [?a * s] => vc_notin a l; vc_collect s constr:(a :: l) k
    | H : context [?a * s] |- _ => vc_notin a l; vc_collect s constr:(a :: l) k
    end
  | k l ].

Ltac vc_mono_k a s B k :=
  try (let H := fresh "Hle" in assert (H : a <= B - k) by lia; pose proof (Z.mul_le_mono_nonneg_r a (B - k) s ltac:(lia) H)).

Ltac vc_mono_all s B l :=
  lazymatch l with
  | nil => idtac
  | ?a :: ?r =>
      try (let H := fresh "Hnn" in assert (H : 0 <= a) by lia; pose proof (Z.mul_nonneg_nonneg a s H ltac:(lia)));
      vc_mono_k a s B 0; vc_mono_k a s B 1; vc_mono_k a s B 2; vc_mono_k a s B 3;
      vc_mono_all s B r
  end.

Ltac vc_mono s B := once (vc_collect s (@nil Z) ltac:(fun l => vc_mono_all s B l)).


(* monotonicity of division by 4 (lia cannot do this integer rounding argument): for every pair a / 4, b / 4 of the
   goal or hypotheses with a <= b provable by lia, add a / 4 <= b / 4 *)
Ltac vc_collect_div l k :=
  first
  [ multimatch goal with
    | |- context [?a / 4] => vc_notin a l; vc_collect_div constr:(a :: l) k
    | H : context [?a / 4] |- _ => vc_notin a l; vc_collect_div constr:(a :: l) k
    end
  | k l ].

Ltac vc_div_pairs a r :=
  lazymatch r with
  | nil => idtac
  | ?b :: ?r' =>
      try (let H := fresh "Hdiv" in assert (H : a <= b) by lia; pose proof (Z.div_le_mono a b 4 ltac:(lia) H));
      try (let H := fresh "Hdiv" in assert (H : b <= a) by lia; pose proof (Z.div_le_mono b a 4 ltac:(lia) H));
      vc_div_pairs a r'
  end.

Ltac vc_div_all l :=
  lazymatch l with
  | nil => idtac
  | ?a :: ?r =>
      try (let H := fresh "Hdiv" in assert (H : 4 <= a) by lia; pose proof (Z.div_le_lower_bound a 4 1 ltac:(lia) ltac:(lia)));
      vc_div_pairs a r; vc_div_all r
  end.

Ltac vc_div := once (vc_collect_div (@nil Z) ltac:(fun l => vc_div_all l)).

(* x mod 2^64 = x whenever the bounds can be shown (pointer values inside an allocation never wrap) *)
(* two quotients a / 4, b / 4 that differ by a constant (provable): replace the first by the second, so that products
   with a stride (X * OS) are expressed over a single atom *)
Ltac vc_subst_pair a b :=
  first
  [ (let E := fresh "Hsub" in assert (E : a / 4 = b / 4) by lia; rewrite E in *; clear E)
  | (let E := fresh "Hsub" in assert (E : a / 4 = b / 4 - 1) by lia; rewrite E in *; clear E)
  | (let E := fresh "Hsub" in assert (E : a / 4 = b / 4 + 1) by lia; rewrite E in *; clear E)
  | idtac ].

Ltac vc_subst_pairs a r :=
  lazymatch r with
  | nil => idtac
  | ?b :: ?r' => vc_subst_pair a b; vc_subst_pairs a r'
  end.

Ltac vc_subst_all l :=
  lazymatch l with
  | nil => idtac
  | ?a :: ?r => vc_subst_pairs a r; vc_subst_all r
  end.

(* a quotient a / 4 that is provably a small constant *)
Ltac vc_cdiv_one a :=
  first
  [ (let E := fresh "Hcd" in assert (E : a / 4 = 0) by lia; rewrite E in *; clear E)
  | (let E := fresh "Hcd" in assert (E : a / 4 = 1) by lia; rewrite E in *; clear E)
  | idtac ].
Ltac vc_cdiv_all l :=
  lazymatch l with
  | nil => idtac
  | ?a :: ?r => try (vc_cdiv_one a); vc_cdiv_all r
  end.
Ltac vc_cdiv := once (vc_collect_div (@nil Z) ltac:(fun l => vc_cdiv_all l)).

Ltac vc_dsubst := once (vc_collect_div (@nil Z) ltac:(fun l => vc_subst_all l)).

Ltac vc_modsmall :=
  repeat match goal with
  | H : ?x = ?e mod 18446744073709551616 |- _ =>
      first [ rewrite (Z.mod_small e) in H by (split; lia); revert H | revert H ]
  end;
  intros;
  try (match goal with |- context [?e mod 18446744073709551616] => rewrite (Z.mod_small e) by (split; lia) end).

(* goals that are linear identities by themselves (BH - 0 = BH, ...): lia without any hypothesis fails fast, which a lia in the
   full context does not *)
Ltac vc_lia0 :=
  solve [ repeat match goal with H : ?T |- _ => lazymatch type of T with Prop => clear H end end; lia ].
(* ... or from the small facts only (strideok disjunctions, bounds): without the pointer / list hypotheses a failing lia is quick *)
Ltac vc_lia1 :=
  solve [ repeat match goal with
                 | H : context [unsigned_last_nbits _ _] |- _ => clear H
                 | H : context [xt_ok _ _ _] |- _ => clear H
                 | H : context [Zlength _] |- _ => clear H
                 | H : context [xt_mpart _ _ _ _ _ _ _ _] |- _ => clear H
                 end; lia ].
Ltac vc_lia s1 s2 b1 b2 := first [ vc_lia0 | vc_lia1 | (vc_euclid; vc_div; vc_mono s1 b1; vc_mono s2 b2; vc_modsmall; lia) ].

(* list facts carry no arithmetic content for the pure goals: drop them so that the product/division collection stays small *)
Ltac vc_dedup :=
  repeat match goal with
  | H1 : ?t, H2 : ?t |- _ => lazymatch type of t with Prop => clear H2 end
  end.

Ltac vc_drop_lists :=
  vc_dedup;
  repeat match goal with
  | H : context [Zlength _] |- _ => lazymatch goal with |- context [Zlength _] => fail | _ => clear H end
  | H : context [xt_mpart _ _ _ _ _ _ _ _] |- _ => lazymatch goal with |- context [xt_mpart _ _ _ _ _ _ _ _] => fail | _ => clear H end
  end.

(* the geometry of the last tile column: from  bw * (BW - bw - 4 k) = 0  (already split by vc_mul0) multiply  BW - bw - 4 k = 0
   by the stride s, and for every case  c < bw  (c = 1,2,3) from vc_ok add  0 <= (bw - c - 1) * s.  Together with the stride bound
   (BW - 1) * s  of xt_nout these bound every output pointer 4 k s + c s <= (BW - 1) s *)
Ltac vc_geom s :=
  repeat match goal with
  | H : ?B - ?bw - 4 * ?k = 0 |- _ =>
      let E := fresh "Hgeom" in
      pose proof (f_equal (fun x => x * s) H) as E; cbv beta in E; revert H
  | H : 0 < ?bw |- _ => let E := fresh "Hgm" in pose proof (Z.mul_nonneg_nonneg (bw - 1) s ltac:(lia) ltac:(lia)) as E; revert H
  | H : 1 < ?bw |- _ => let E := fresh "Hgm" in pose proof (Z.mul_nonneg_nonneg (bw - 2) s ltac:(lia) ltac:(lia)) as E; revert H
  | H : 2 < ?bw |- _ => let E := fresh "Hgm" in pose proof (Z.mul_nonneg_nonneg (bw - 3) s ltac:(lia) ltac:(lia)) as E; revert H
  | H : 3 < ?bw |- _ => let E := fresh "Hgm" in pose proof (Z.mul_nonneg_nonneg (bw - 4) s ltac:(lia) ltac:(lia)) as E; revert H
  end; intros.

(* the remaining width of the last column group:  BW - 4 k = bw  (from  bw * (BW - bw - 4 k) = 0, bw > 0), so that  xt_ok c (BW - 4 k) os
   and  xt_ok c bw os  are the same term *)
Ltac vc_rbw :=
  repeat match goal with
  | H : ?B - ?bw - 4 * ?k = 0 |- context [?B - 4 * ?k] =>
      let E := fresh "Hrbw" in
      assert (E : B - 4 * k = bw) by lia; rewrite E in *; clear E
  end.

(* ... and on the xt_ok instances of the definitions (x = ... xt_ok ...) of the variables x that occur in the goal *)
Ltac vc_ok_rel :=
  repeat match goal with
  | H : ?x = ?e |- _ =>
      lazymatch e with
      | context [xt_ok ?c ?r ?o] =>
          lazymatch goal with
          | |- context [x] =>
              let H' := fresh "Hok" in
              destruct (xt_ok_cases c r o) as [[? H'] | [? H']]; rewrite H' in *; clear H'
          end
      end
  end.

Ltac vc_pure_g s1 s2 b1 b2 := vc_drop_lists; vc_prep; vc_rbw; vc_ok_goal; vc_ok_rel; try (unfold xt_nin, xt_nout in *); vc_geom s2; vc_lia s1 s2 b1 b2.
Ltac vc_pure s1 s2 b1 b2 := first [ vc_pure_g s1 s2 b1 b2 | (vc_drop_lists; vc_prep; vc_ok; try (unfold xt_nin, xt_nout in *); vc_geom s2; vc_lia s1 s2 b1 b2) ].

Ltac vc_aux hp s1 s2 b1 b2 :=
  entailer!;
  first [ solve [ hp ] | vc_pure s1 s2 b1 b2 ].

(* helper functions (doz / is_po2 / round_down_po2) and the trivial range facts *)
Ltac vc_auto :=
  first
  [ solve [ intros; unfold derivable1, andp, coq_prop; intros; repeat split; lia ]
  | solve [ intros; pre_process; subst; entailer!; try lia ] ].

(* one pure goal of an entailment: bit identities, plain arithmetic; list equations are left to the family tactic *)
Ltac vc_bit_goal :=
  match goal with
  | |- Z.land ?x 1 = _ => rewrite (xt_land1 x) by zl; vc_quot; zl
  | |- Z.land ?x 2 = _ => rewrite (xt_land2 x) by zl; vc_quot; zl
  end.

Ltac vc_goal s1 s2 b1 b2 :=
  first [ reflexivity | vc_bit_goal | vc_pure s1 s2 b1 b2 ].

(* infeasible path: drop the heavy pointer / list hypotheses and look for a contradiction among the small ones *)
Ltac vc_slim :=
  repeat match goal with
  | H : context [unsigned_last_nbits _ _] |- _ => clear H
  | H : context [xt_ok _ _ _] |- _ => clear H
  | H : context [Zlength _] |- _ => clear H
  | H : context [xt_doz _ _] |- _ => clear H
  | H : context [xt_mpart _ _ _ _ _ _ _ _] |- _ => clear H
  | H : context [_ * ?b = 0] |- _ => clear H
  end.

Ltac vc_infeasible := exfalso; vc_slim; vc_strideok; vc_sz; vc_quot; zl.

(* modular normal form of pointer arithmetic: unsigned_last_nbits x 64 = x mod 2^64 *)
Lemma ul64_add_l : forall a b, unsigned_last_nbits (unsigned_last_nbits a 64 + b) 64 = unsigned_last_nbits (a + b) 64.
Proof. intros. unfold unsigned_last_nbits. apply Z.add_mod_idemp_l. vm_compute. discriminate. Qed.
Lemma ul64_add_r : forall a b, unsigned_last_nbits (a + unsigned_last_nbits b 64) 64 = unsigned_last_nbits (a + b) 64.
Proof. intros. unfold unsigned_last_nbits. apply Z.add_mod_idemp_r. vm_compute. discriminate. Qed.
Lemma ul64_sub_l : forall a b, unsigned_last_nbits (unsigned_last_nbits a 64 - b) 64 = unsigned_last_nbits (a - b) 64.
Proof. intros. unfold unsigned_last_nbits. apply Zminus_mod_idemp_l. Qed.
Lemma ul64_sub_r : forall a b, unsigned_last_nbits (a - unsigned_last_nbits b 64) 64 = unsigned_last_nbits (a - b) 64.
Proof. intros. unfold unsigned_last_nbits. apply Zminus_mod_idemp_r. Qed.
Lemma ul64_idem : forall a, unsigned_last_nbits (unsigned_last_nbits a 64) 64 = unsigned_last_nbits a 64.
Proof. intros. unfold unsigned_last_nbits. apply Z.mod_mod. vm_compute. discriminate. Qed.

Lemma ul64_add3_a : forall a b c, unsigned_last_nbits (unsigned_last_nbits a 64 + b + c) 64 = unsigned_last_nbits (a + b + c) 64.
Proof. intros. unfold unsigned_last_nbits. rewrite <- Z.add_assoc, <- (Z.add_assoc a). rewrite Zplus_mod_idemp_l. reflexivity. Qed.
Lemma ul64_add3_b : forall a b c, unsigned_last_nbits (a + unsigned_last_nbits b 64 + c) 64 = unsigned_last_nbits (a + b + c) 64.
Proof. intros. unfold unsigned_last_nbits. rewrite (Zplus_mod (a + b mod 2 ^ 64) c), (Zplus_mod (a + b) c).
  rewrite (Zplus_mod a (b mod 2 ^ 64)), (Zplus_mod a b), Z.mod_mod by (vm_compute; discriminate). reflexivity. Qed.
Lemma ul64_add3_c : forall a b c, unsigned_last_nbits (a + b + unsigned_last_nbits c 64) 64 = unsigned_last_nbits (a + b + c) 64.
Proof. intros. apply ul64_add_r. Qed.

Ltac vc_ulnorm := try (rewrite_strat (repeat (bottomup (choice ul64_add_l (choice ul64_add_r (choice ul64_sub_l (choice ul64_sub_r ul64_idem))))))); repeat (rewrite ?ul64_add3_a, ?ul64_add3_b, ?ul64_add3_c, ?ul64_add_l, ?ul64_add_r, ?ul64_sub_l, ?ul64_sub_r, ?ul64_idem).

(* a pointer equation: substitute the variable definitions, normalise the modular arithmetic, compare the arguments *)
Ltac vc_subst_vars :=
  repeat match goal with
  | H : ?x = ?e |- _ => is_var x; subst x
  end.



Ltac vc_modnorm :=
  repeat first [ rewrite Z.mod_mod by lia | rewrite Zplus_mod_idemp_l | rewrite Zplus_mod_idemp_r
               | rewrite Zminus_mod_idemp_l | rewrite Zminus_mod_idemp_r ].

Ltac vc_pt_with okt s1 s2 b1 b2 :=
  match goal with
  | |- _ = unsigned_last_nbits _ 64 => idtac
  | |- unsigned_last_nbits _ 64 = _ => idtac
  end;
  vc_subst_vars; vc_doz; vc_sz; vc_quot; try (unfold xt_rd in *); vc_mul0; try (change ((0 + 3) / 4) with 0 in *); okt; vc_ulnorm;
  unfold unsigned_last_nbits in *; change (2 ^ 64) with 18446744073709551616 in *;
  try (rewrite ?xt_div4_sub4 in *); vc_modnorm;
  first [ (exfalso; lia)
        | (f_equal; ring_simplify; reflexivity)
        | (vc_euclid; vc_cdiv; f_equal; ring_simplify; reflexivity)
        | (f_equal; ring_simplify; lia)
        | (f_equal; lia)
        | (match goal with |- context [?B mod 4] =>
             match goal with H : ?bh mod 4 = B mod 4 |- _ =>
               let E := fresh "Ebh" in
               assert (E : B mod 4 = bh) by (vc_euclid; lia); rewrite E; f_equal; ring_simplify; reflexivity
             end
           end)
        | (Z.to_euclidean_division_equations; lia)
        | (vc_dsubst; Z.to_euclidean_division_equations; lia)
        | (vc_mono s1 b1; vc_mono s2 b2; Z.to_euclidean_division_equations; lia)
        | (vc_dsubst; vc_mono s1 b1; vc_mono s2 b2; Z.to_euclidean_division_equations; lia) ].

(* first with the case splits restricted to the goal (and the definitions of its variables), then the full splitting *)
Ltac vc_pt s1 s2 b1 b2 :=
  first [ vc_pt_with ltac:(vc_ok_goal; vc_ok_rel) s1 s2 b1 b2 | vc_pt_with ltac:(vc_ok) s1 s2 b1 b2 ].

(* a product that is zero because one factor is (loop-invariant  block_width * (...) = 0 ) *)
Ltac vc_zmul s1 s2 b1 b2 :=
  match goal with
  | |- _ * _ = 0 => vc_subst_small; vc_doz; (apply Z.mul_eq_0; first [ (left; vc_pure s1 s2 b1 b2) | (right; vc_pure s1 s2 b1 b2) ])
  end.
