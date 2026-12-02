(* Reflective helpers for the entailment/return verification conditions of the NEON unit: merging the output-array chunks into one
   CharArray.full, choosing the loop-invariant witnesses from that merge, and discharging nl_pref by the pref_* block lemmas. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From SimpleC.SL Require Export Mem SeparationLogic.
Require Export NeonModel NeonRefl NeonVc.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Lemma ca_emp : forall p, emp |-- CharArray.full p 0 nil.
Proof.
  intros p. rewrite (CharArray.full_empty p 0).
  apply _derivable1_andp_intros; [ apply dump_pure; reflexivity | apply derivable1_refl ].
Qed.

Lemma ca_nil_intro : forall p (X : Assertion), X |-- CharArray.full p 0 nil ** X.
Proof.
  intros p X. eapply derivable1_trans; [ | apply derivable1_sepcon_mono; [ apply ca_emp | apply derivable1_refl ] ].
  rewrite (logic_equiv_sepcon_comm emp X). rewrite logic_equiv_sepcon_emp. apply derivable1_refl.
Qed.

Lemma ca_step : forall (a b m rest : Assertion), a ** b |-- m -> (a ** b) ** rest |-- m ** rest.
Proof. intros. apply derivable1_sepcon_mono; [ exact H | apply derivable1_refl ]. Qed.

Fixpoint rm_nth {X : Type} (n : nat) (l : list X) : list X :=
  match l with nil => nil | x :: r => match n with O => r | S m => x :: rm_nth m r end end.

Fixpoint scl (l : list Assertion) : Assertion :=
  match l with nil => emp | x :: nil => x | x :: r => x ** scl r end.

Definition rm2 (i j : nat) (l : list Assertion) : list Assertion :=
  rm_nth (Nat.min i j) (rm_nth (Nat.max i j) l).

Lemma Znth_idx : forall (i j : Z) (l : list Z) d, i = j -> Znth i l d = Znth j l d.
Proof. intros. subst. reflexivity. Qed.

Lemma nlane_cong : forall azp bzp am bm sh ozp omin omax a a' b b',
  a = a' -> b = b' -> nlane azp bzp am bm sh ozp omin omax a b = nlane azp bzp am bm sh ozp omin omax a' b'.
Proof. intros. subst. reflexivity. Qed.

Ltac nlk_eq := first [ reflexivity | solve [ apply nlane_cong; apply Znth_idx; lia ] ].

Ltac rpref :=
  first
  [ assumption
  | apply nl_pref_nil
  | ( apply pref_l16; [ rpref | nlk_eq .. ] )
  | ( apply pref_l8; [ rpref | nlk_eq .. ] )
  | ( apply pref_b4; [ lia | lia | rpref | nlk_eq .. ] )
  | ( apply pref_b2; [ lia | lia | rpref | nlk_eq .. ] )
  | ( apply pref_l1; [ rpref | nlk_eq .. ] ) ].

(* one merging step: the head leaf (CharArray.full p k L1) and the leaf starting right behind it become one leaf *)
Ltac rstep p k L1 :=
  lazymatch goal with
  | |- ?L |-- ?R =>
    let lv := leaves L (@nil Assertion) in
    let hd := constr:(CharArray.full p k L1) in
    first
    [ multimatch L with
      | context [CharArray.full ?q ?n ?A] =>
          let nx := constr:(CharArray.full q n A) in
          assert (0 <= k) by lia; assert (0 <= n) by lia;
          assert (q = p + k * sizeof(CHAR)) by (first [ assumption | reflexivity | solve [ simpl in *; lia ] ]);
          let i1 := idx hd lv O in
          let i2 := idx nx lv O in
          let rest := eval cbv [rm2 rm_nth Nat.min Nat.max] in (rm2 i1 i2 lv) in
          let restA := eval cbv [scl] in (scl rest) in
          let mrg := constr:(CharArray.full p (k + n) (app L1 A)) in
          apply (derivable1_trans L (mrg ** restA) R);
          [ apply (derivable1_trans L ((hd ** nx) ** restA) (mrg ** restA));
            [ rcancel
            | apply ca_step; apply (ca_cat p k n L1 A q ltac:(assumption) ltac:(assumption) ltac:(assumption)) ]
          | rstep p (k + n) (app L1 A) ]
      end
    | idtac ]
  end.

Ltac rchain0 p :=
  lazymatch goal with
  | |- ?L |-- ?R =>
    first
    [ multimatch L with context [CharArray.full p ?k0 ?L0] => rstep p k0 L0 end
    | ( apply (derivable1_trans L (CharArray.full p 0 nil ** L) R); [ apply ca_nil_intro | rstep p 0 (@nil Z) ] ) ]
  end.

(* the merged output chunk of a return/entailment VC is rewritten to the nl_vadd of the whole prefix *)
Ltac rnlfix :=
  lazymatch goal with
  | |- context [CharArray.full ?p ?n (nl_vadd _ _ _ _ _ _ _ _ _ _)] =>
    match goal with
    | H : nl_pref ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?A ?B ?k ?L |- _ =>
        let He := fresh "Heq" in
        pose proof (nl_pref_eq a1 a2 a3 a4 a5 a6 a7 a8 A B k L H ltac:(lia) ltac:(lia) ltac:(lia)) as He;
        let Hk := fresh "Hk" in
        assert (Hk : k = n) by lia;
        subst L; subst n
    end
  end.

(* a zero-length undef_full on the right is an emp *)
Lemma uf0 : forall p, emp |-- CharArray.undef_full p 0.
Proof. intros p. rewrite (CharArray.undef_full_empty p). apply derivable1_refl. Qed.

Lemma uf0_intro : forall p (X : Assertion), X |-- CharArray.undef_full p 0 ** X.
Proof.
  intros p X. eapply derivable1_trans; [ | apply derivable1_sepcon_mono; [ apply uf0 | apply derivable1_refl ] ].
  rewrite (logic_equiv_sepcon_comm emp X). rewrite logic_equiv_sepcon_emp. apply derivable1_refl.
Qed.

Ltac rzero1 := lazymatch goal with |- ?L |-- ?R =>
   match R with context [CharArray.undef_full ?q 0] =>
     lazymatch L with context [CharArray.undef_full q 0] => fail | _ => apply (derivable1_trans L (CharArray.undef_full q 0 ** L) R); [ apply uf0_intro | ] end end end.
