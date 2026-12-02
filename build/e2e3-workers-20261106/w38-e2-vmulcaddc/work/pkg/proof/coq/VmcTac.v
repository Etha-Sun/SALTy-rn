(* VmcTac: tactics for the generated verification conditions (no automatic whole-goal solving attempt). *)
From Coq Require Import ZArith List Lia Bool String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

(* pre_process of QCP without its final (very slow on big contexts) whole-goal entailer attempt *)
Ltac vpre :=
  (try Unfold);
  (match goal with | |- _ \/ _ => left | _ => idtac end);
  intros; poly_store_unfold;
  Rename pre_process_pure.

(* remove hypotheses that are syntactic duplicates of an earlier one *)
Ltac vdedup := repeat match goal with H1 : ?T, H2 : ?T |- _ => assert_fails (constr_eq H1 H2); clear H2 end.

(* split the right-hand side into atoms: one goal per conjunct (pure facts and the spatial remainder) *)
Lemma vm_andp_intro : forall P A B : expr, P |-- A -> P |-- B -> P |-- A && B.
Proof. intros P A B H1 H2. exact (_derivable1_andp_intros P A B H1 H2). Qed.
Ltac vsplit := repeat match goal with | |- _ |-- ?A && ?B => apply _derivable1_andp_intros end.
Ltac vpure := dump_pre_spatial; first [assumption | lia].

From VektoRvv Require Import RvvModel.
From Vmc Require Import VmcSpec VmcLists.

(* vsetvl with an AVL not above VLMAX returns the AVL (first section of the RVV 1.0 relation) *)
Lemma vsl_small : forall N vf a, vsl_ok N vf -> 0 < a -> a <= N -> vsl_app vf a = a.
Proof.
  intros N vf a H Ha HaN. pose proof (H a Ha) as H1. unfold vsetvl_rel in H1. unfold vsl_app. lia.
Qed.

Ltac vz := cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.

(* replace  r = vsl_app vf a  by  r = a  whenever a is at most VLMAX (side conditions by lia) *)
Ltac vvsl :=
  repeat match goal with
  | H : ?r = vsl_app ?vf ?a, V : vsl_ok ?N ?vf |- _ =>
      let E := fresh "Evsl" in
      assert (E : vsl_app vf a = a) by (apply (vsl_small N vf a V); lia);
      rewrite E in H; clear E
  end.

(* arithmetic of the pure goals *)
Ltac vquot :=
  repeat match goal with
  | H : context [Z.quot ?a ?b] |- _ => rewrite (Z.quot_div_nonneg a b) in H by lia
  | |- context [Z.quot ?a ?b] => rewrite (Z.quot_div_nonneg a b) by lia
  end.
Ltac vlia := vz; vvsl; vquot; subst; try lia.
Ltac vpure2 := dump_pre_spatial; vz; first [assumption | lia | (vvsl; vquot; subst; lia)].

(* csimpl without the slow const_array_simpl *)
Ltac vcs := repeat progress (rewrite ?eval_addr at 1; rewrite ?addr_of_array_subst at 1; rewrite ?addr_of_array_subst' at 1; rewrite ?addr_of_arrow_field at 1).

(* Z.rem to Z.modulo (arguments are non-negative in all generated goals) *)
Ltac vrem :=
  repeat match goal with
  | |- context [Z.rem ?a ?b] => rewrite (Z.rem_mod_nonneg a b) by (subst; lia)
  | H : context [Z.rem ?a ?b] |- _ => rewrite (Z.rem_mod_nonneg a b) in H by (subst; lia)
  end.
(* Euclidean equations for division by literals, with the trivial implications removed (they make lia split cases) *)
Ltac vcl :=
  repeat match goal with
  | H : (?c <> 0)%Z -> _ |- _ => specialize (H ltac:(discriminate))
  | H : (0 < ?c)%Z -> _ |- _ => specialize (H ltac:(reflexivity))
  | H : (?c < 0)%Z -> _ |- _ => clear H
  | H : (?c = 0)%Z -> _ |- _ => clear H
  end.
Ltac vD := Z.div_mod_to_equations; vcl.
(* lia does not see through div/mod without the Euclidean equations *)
Ltac vshr := (repeat (rewrite (Z.shiftr_div_pow2 _ 2) by lia)); (try (replace (2 ^ 2)%Z with 4%Z in * by reflexivity)).
Ltac vvsl2 :=
  repeat match goal with
  | V : vsl_ok ?N ?vf |- context [vsl_app ?vf ?a] =>
      let E := fresh "Evsl" in
      assert (E : vsl_app vf a = a) by (apply (vsl_small N vf a V); vD; lia);
      rewrite E
  end.
(* 64-bit wrap-around casts of addresses that provably do not wrap *)
Ltac vu64 := (try (replace (2 ^ 64)%Z with 18446744073709551616%Z in * by reflexivity)).
Ltac vuln0 tac :=
  repeat match goal with
  | |- context [unsigned_last_nbits ?x 64] =>
      rewrite (unsigned_last_nbits_eq x 64) by (vu64; split; tac)
  end.
Ltac vshrh :=
  repeat match goal with
  | H : context [Z.shiftr ?a 2] |- _ => rewrite (Z.shiftr_div_pow2 a 2) in H by lia
  end;
  (try (replace (2 ^ 2)%Z with 4%Z in * by reflexivity)).
Ltac vvsl3 :=
  repeat match goal with
  | H : ?r = vsl_app ?vf ?a, V : vsl_ok ?N ?vf |- _ =>
      let E := fresh "Evsl" in
      assert (E : vsl_app vf a = a) by (apply (vsl_small N vf a V); vD; lia);
      rewrite E in H; clear E
  end.
(* definitions p = (rows - rows')/2, jd = (c - c')/4 are redundant (the equations rows - rows' = 2p, c = ch - 4jd carry the same information) *)
Ltac vclq := repeat match goal with H : (?x = Z.quot _ _) |- _ => clear H end.
Ltac vpure3 := dump_pre_spatial; vz; vclq; (try vshrh); (try vvsl3); (try vshr); (try vvsl2); vquot; vrem; (try subst); vD; lia.
(* products that lia cannot see: row index times stride (R = rows ghost, I/O = strides) *)
Ltac vnl R I O :=
  (try (let E0 := fresh "NLz" in assert (E0 : (0 <= I * (R - 1))%Z) by (apply Z.mul_nonneg_nonneg; lia)));
  (try (let E0 := fresh "NLy" in assert (E0 : (0 <= O * (R - 1))%Z) by (apply Z.mul_nonneg_nonneg; lia)));
  repeat match goal with
  | H : (2 * ?p < R)%Z |- _ =>
      assert_fails (assert ((0 <= I * (R - 1 - 2 * p))%Z) by assumption);
      let E1 := fresh "NLi" in let E2 := fresh "NLo" in
      assert (E1 : (0 <= I * (R - 1 - 2 * p))%Z) by (apply Z.mul_nonneg_nonneg; lia);
      assert (E2 : (0 <= O * (R - 1 - 2 * p))%Z) by (apply Z.mul_nonneg_nonneg; lia);
      (try (let E3 := fresh "NLp" in assert (E3 : (0 <= I * p)%Z) by (apply Z.mul_nonneg_nonneg; lia)));
      (try (let E4 := fresh "NLq" in assert (E4 : (0 <= O * p)%Z) by (apply Z.mul_nonneg_nonneg; lia)));
      (try (let E5 := fresh "NLr" in assert (E5 : (0 <= I * (R - 2 - 2 * p))%Z) by (apply Z.mul_nonneg_nonneg; lia)));
      (try (let E6 := fresh "NLs" in assert (E6 : (0 <= O * (R - 2 - 2 * p))%Z) by (apply Z.mul_nonneg_nonneg; lia)))
  end.
Lemma vm_alias_cases : forall r, (r < 2 /\ vm_alias r = 1) \/ (2 <= r /\ vm_alias r = 0).
Proof. intro r. unfold vm_alias. destruct (r <? 2) eqn:E; [left; apply Z.ltb_lt in E | right; apply Z.ltb_ge in E]; lia. Qed.
(* case split on the row-alias flag a = vm_alias r *)
Ltac valias :=
  repeat match goal with
  | H : ?a = vm_alias ?r |- _ =>
      let Hc := fresh "Hal" in
      pose proof (vm_alias_cases r) as Hc; rewrite <- H in Hc; clear H; destruct Hc as [[? ?]|[? ?]]
  end.
Ltac vpure4 R I O := dump_pre_spatial; vz; vclq; (try vshrh); (try vvsl3); (try vshr); (try vvsl2); (try subst); vnl R I O; vquot; vrem; vD; lia.
Ltac vpure5 R I O := dump_pre_spatial; vz; vclq; (try vshrh); (try vvsl3); (try vshr); (try vvsl2); valias; (try subst); vnl R I O; vquot; vrem; vD; lia.
Ltac vfu := repeat match goal with |- context [UIntArray.undef_full ?x ?n] => sep_apply (UIntArray.full_to_undef_full x n) end.
Ltac vst := dump_pre_spatial; (try subst); assumption.
Ltac vstinit := dump_pre_spatial; unfold vm_st, vm_mem2; apply eq_sym; apply g_mem_init_pos; lia.
Ltac vsolve0 R I O :=
  vsplit; first [ solve [vpure] | solve [vpure2] | solve [vst] | solve [vstinit] | solve [dump_pre_spatial; unfold vm_st; reflexivity] | solve [vpure3] | solve [vpure4 R I O] | solve [vpure5 R I O]
                | solve [cancel; vcs; cancel] | solve [vfu; cancel; vcs; cancel] | solve [cancel; vcs; cancel; first [solve [apply derivable1_refl] | solve [entailer!]]] | solve [vfu; cancel; vcs; cancel; first [solve [apply derivable1_refl] | solve [entailer!]]] | (cancel; vcs; cancel) ].

Ltac vprem0 R I O := vz; vclq; vu64; (try vshrh); (try vvsl3); valias; (try subst); vnl R I O; vquot; vrem; vD; lia.

Lemma vdivs_eq : forall a b q, 0 < b -> a = q * b -> vdivs a b = q.
Proof. intros a b q Hb H. unfold vdivs. subst a. apply Z.div_mul. lia. Qed.
(* vm_pos (vm_doz ..): split the comparisons *)
Ltac vpd :=
  unfold vm_pos, vm_doz in *;
  repeat match goal with
  | |- context [Z.ltb ?a ?b] => let E := fresh "Eb" in destruct (Z.ltb a b) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]
  end.


Lemma vdivs_two : forall x o, 0 < o -> 0 <= x -> Z.rem x (2 * o) = 0 -> vdivs x o = 2 * vdivs x (2 * o).
Proof.
  intros x o Ho Hx Hr. unfold vdivs.
  rewrite Z.rem_mod_nonneg in Hr by lia.
  pose proof (Z.div_mod x (2 * o) ltac:(lia)) as D.
  assert (E : x = (2 * (x / (2 * o))) * o) by lia.
  rewrite E at 1. rewrite Z.div_mul by lia. lia.
Qed.

(* case split on the comparisons that vm_pos / vm_doz leave in hypotheses *)
Ltac vpdh :=
  repeat match goal with
  | H : context [Z.ltb ?a ?b] |- _ =>
      let E := fresh "Ee" in
      destruct (Z.ltb a b) eqn:E;
      [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]
  end.

Lemma vdivs_exact : forall a b, 0 < b -> 0 <= a -> Z.rem a b = 0 -> a = vdivs a b * b.
Proof.
  intros a b Hb Ha Hr. unfold vdivs.
  rewrite Z.rem_mod_nonneg in Hr by lia.
  pose proof (Z.div_mod a b ltac:(lia)) as D. lia.
Qed.

(* heavy pure solver for the outer-loop arithmetic: aliases, shifts, vsetvl, vm_pos/vm_doz case splits, div/mod by literals *)
Ltac vpure6 R I O :=
  dump_pre_spatial; vz; vclq; vu64; (try vshrh); (try vvsl3); (try vvsl2); valias; (try subst); vnl R I O;
  vpd; vpdh; vquot; vrem; vD; lia.
Ltac vsolve1 R I O := vsplit; (try solve [vpure6 R I O]); vsolve0 R I O.
(* one solver per goal kind: pure goals never run the (slow when failing) spatial alternatives and vice versa *)
Ltac vsolve3 R I O :=
  vsplit;
  lazymatch goal with
  | |- _ |-- “ _ ” =>
      first [ solve [dump_pre_spatial; assumption] | solve [vst] | solve [vstinit] | solve [dump_pre_spatial; unfold vm_st; reflexivity]
            | solve [dump_pre_spatial; apply Z.rem_mul; lia] | solve [vpure6 R I O] ]
  | _ =>
      first [ solve [cancel; vcs; cancel] | solve [vfu; cancel; vcs; cancel]
            | solve [cancel; vcs; cancel; first [solve [apply derivable1_refl] | solve [entailer!]]]
            | solve [vfu; cancel; vcs; cancel; first [solve [apply derivable1_refl] | solve [entailer!]]] ]
  end.

(* debugging variant: report the unsolved pure goals instead of failing *)
Ltac vsolve3d R I O :=
  vsplit;
  lazymatch goal with
  | |- _ |-- “ ?P ” =>
      first [ solve [dump_pre_spatial; assumption] | solve [vst] | solve [vstinit] | solve [dump_pre_spatial; unfold vm_st; reflexivity]
            | solve [dump_pre_spatial; apply Z.rem_mul; lia] | solve [vpure6 R I O] | idtac "UNSOLVED" P ]
  | _ =>
      first [ solve [cancel; vcs; cancel] | solve [vfu; cancel; vcs; cancel]
            | solve [cancel; vcs; cancel; first [solve [apply derivable1_refl] | solve [entailer!]]]
            | solve [vfu; cancel; vcs; cancel; first [solve [apply derivable1_refl] | solve [entailer!]]] | idtac "UNSOLVED-SPATIAL" ]
  end.
