(* Prefix lemmas and tactics used by the hand-written entailment and return proofs of the NEON unit. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
From VcvtLanes Require Import LaneBase LaneLists NeonLanes NeonModel VcHeap.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Lemma n_lane_idx : forall zp sc X i j a,
  n_mul_ok (n_cvt_s32_f32 (n_addw16 (- zp) (Znth i X 0))) sc a -> i = j ->
  n_lane_ok zp sc (Znth j X 0) a.
Proof. intros. subst. exact H. Qed.

Lemma n_sel2_0 : forall a b, n_sel2 0 a b = a.
Proof. reflexivity. Qed.
Lemma n_sel2_1 : forall a b, n_sel2 1 a b = b.
Proof. reflexivity. Qed.

Ltac n_lane_eq := first
  [ (eapply n_lane_idx; [ eassumption | first [ lia | (simpl in *; lia) ] ])
  | (rewrite ?n_sel2_0, ?n_sel2_1; eapply n_lane_idx; [ eassumption | first [ lia | (simpl in *; lia) ] ]) ].

Ltac n_pref := first
  [ assumption
  | (apply cvt_pref_n_l4; [ n_pref | n_lane_eq | n_lane_eq | n_lane_eq | n_lane_eq ])
  | (apply cvt_pref_n_l2; [ n_pref | n_lane_eq | n_lane_eq ])
  | (apply cvt_pref_n_l1; [ n_pref | n_lane_eq ]) ].

Ltac fa_fin_n p bp zp0 sc0 X0 := multimatch goal with |- context[FloatArray.full p ?n ?l] =>
    let HN := fresh "HN" in let HP := fresh "HP" in let HR := fresh "HR" in
    assert (HN : n = bp) by sz_tac;
    assert (HP : cvt_pref_n zp0 sc0 X0 n l) by n_pref;
    assert (HR : cvt_neon_rel zp0 sc0 (sublist 0 bp X0) l)
      by (rewrite <- HN; eapply cvt_pref_n_rel; [exact HP | lia | lia]);
    rewrite HN in *;
    Exists l
  end.

Ltac ret_tac_n p bp zp0 sc0 X0 := left; intros; pre_process; subst;
  match goal with H : cvt_pref_n zp0 sc0 X0 ?k0 ?L0 |- _ => fa_chain p k0 L0 end;
  fa_fin_n p bp zp0 sc0 X0; entailer!.

Ltac loop_exists p := multimatch goal with |- context[FloatArray.full p ?n ?A] => Exists A n end.
