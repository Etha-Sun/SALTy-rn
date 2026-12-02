(* Heap lemmas and tactics shared by the hand-written entailment and return proofs of both units. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
From VcvtLanes Require Import LaneBase Land7.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Lemma fa_cat : forall p k n (L1 A : list fp32) q,
  0 <= k -> 0 <= n -> q = p + k * sizeof(FLOAT) ->
  FloatArray.full p k L1 ** FloatArray.full q n A |-- FloatArray.full p (k + n) (L1 ++ A).
Proof.
  intros. subst q.
  pose proof (FloatArray.full_merge_to_full p k (k + n) L1 A ltac:(lia)) as Hm.
  replace (k + n - k) with n in Hm by lia. exact Hm.
Qed.

Lemma orp_l : forall A B C : Assertion, A |-- B -> A |-- B || C.
Proof. intros. eapply derivable1_trans; [exact H | apply derivable1_orp_intros1]. Qed.
Lemma orp_r : forall A B C : Assertion, A |-- C -> A |-- B || C.
Proof. intros. eapply derivable1_trans; [exact H | apply derivable1_orp_intros2]. Qed.

Ltac fa_merge p k n L := multimatch goal with
  | |- context[FloatArray.full ?q n ?A] =>
      sep_apply (fa_cat p k n L A q ltac:(lia) ltac:(lia) ltac:(first [reflexivity | simpl; lia]))
  end.

Ltac ua_conv := match goal with |- FloatArray.undef_full ?p ?n |-- FloatArray.undef_full ?q ?m =>
   replace q with p by (simpl; lia); replace m with n by (simpl; lia); apply derivable1_refl end.

Lemma fa_fin : forall p n m (l1 l2 : list fp32), n = m -> l1 = l2 ->
  FloatArray.full p n l1 |-- FloatArray.full p m l2.
Proof. intros. subst. apply derivable1_refl. Qed.

Ltac fa_chain p k L1 := first
  [ multimatch goal with |- context[FloatArray.full ?q ?n ?A] =>
      let H1 := fresh "Hc1" in let H2 := fresh "Hc2" in let H3 := fresh "Hc3" in
      assert (H1 : 0 <= k) by lia; assert (H2 : 0 <= n) by lia;
      assert (H3 : q = p + k * sizeof(FLOAT)) by (first [reflexivity | simpl; lia]);
      sep_apply (fa_cat p k n L1 A q H1 H2 H3);
      fa_chain p (k + n) ((L1 ++ A)%list) end
  | idtac ].

Ltac sz_tac := simpl in *; vc_land; lia.
