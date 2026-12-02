(* Range fact of the C array predicates: every element of a UCharArray is a byte. QCP's array predicates do not export it. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.
From AvxP Require Import AvxChain.

Lemma uchar_rec_range : forall (l : list Z) x lo hi,
  store_array_rec StoreUCharAsElement.storeA x lo hi l |-- “ Forall byte l ”.
Proof.
  induction l; intros; simpl store_array_rec.
  - entailer!; try constructor.
  - unfold StoreUCharAsElement.storeA at 1.
    prop_apply store_uchar_range. prop_apply (IHl x (lo + 1) hi).
    entailer!. constructor; [ unfold byte; unfold Byte.max_unsigned in *; simpl in *; lia | assumption ].
Qed.

Lemma uchar_full_range : forall x n (l : list Z), UCharArray.full x n l |-- “ Forall byte l ”.
Proof. intros. unfold UCharArray.full, UCharArray.full. unfold store_array. apply uchar_rec_range. Qed.

Lemma uchar_full_facts : forall x n (l : list Z), UCharArray.full x n l |-- “ Forall byte l /\ Zlength l = n ”.
Proof.
  intros. eapply derivable1_trans.
  - apply _derivable1_andp_intros; [ apply uchar_full_range | apply UCharArray.full_Zlength ].
  - unfold derivable1, andp, coq_prop. intros. tauto.
Qed.

Lemma lhs_fact : forall (R : Prop) C F, C |-- “ R ” -> (R -> C |-- F) -> C |-- F.
Proof.
  intros R C F H1 H2. apply (add_pure_split R C F H1).
  apply coq_prop_andp_left. exact H2.
Qed.

Lemma fact_L1 : forall (C x : Assertion) (R : Prop), x |-- “ R ” -> C ** x |-- “ R ”.
Proof.
  intros C x R H.
  eapply derivable1_trans; [ apply derivable1_sepcon_mono; [ apply derivable1_refl | exact H ] | ].
  eapply derivable1_trans; [ apply (proj1 (sepcon_prop_equiv _ R)) | ].
  apply derivable1_andp_elim1.
Qed.

Lemma fact_L2 : forall (C x : Assertion) (R : Prop), C |-- “ R ” -> C ** x |-- “ R ”.
Proof.
  intros C x R H.
  eapply derivable1_trans; [ apply derivable1_sepcon_mono; [ exact H | apply derivable1_refl ] | ].
  eapply derivable1_trans; [ apply derivable1_sepcon_comm | ].
  eapply derivable1_trans; [ apply (proj1 (sepcon_prop_equiv _ R)) | ].
  apply derivable1_andp_elim1.
Qed.

(* the first atom UCharArray.full _ _ l found in the (left-nested) LHS chain gives Forall byte l *)
Ltac find_range := match goal with
  | |- _ ** ?x |-- “ _ ” => first [ (apply fact_L1; apply uchar_full_range) | (apply fact_L2; find_range) ]
  | |- ?x |-- “ _ ” => apply uchar_full_range
  end.

Ltac need_byte l := match goal with |- ?C |-- ?F =>
  apply (lhs_fact (Forall byte l) C F); [ find_range | intro ] end.

Ltac find_len := match goal with
  | |- _ ** ?x |-- “ _ ” => first [ (apply fact_L1; apply UCharArray.full_Zlength) | (apply fact_L2; find_len) ]
  | |- ?x |-- “ _ ” => apply UCharArray.full_Zlength
  end.
