(* Prefix lemmas used by the hand-written entailment and return proofs of the AVX2 unit. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
From VcvtLanes Require Import LaneBase LaneLists AvxLanes X86Model VcHeap.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Lemma pref8 : forall zp sc X k L1 i R,
  avx_mul_ok (avx_cvtepi32_ps_list (avx_sub_epi32_list
       (avx_cvtepi8_epi32_list (avx_loadl_epi64_list X i)) (avx_set1_epi32_list zp))) (avx_set1_list sc) R ->
  i = k -> cvt_pref_a zp sc X k L1 ->
  cvt_pref_a zp sc X (k + 8) (L1 ++ avx_storeu256_list R).
Proof.
  intros zp sc X k L1 i R HR Hi H. subst i. apply cvt_pref_a_s8; [exact H |]. intros j Hj.
  eapply Znth_vec8_ok; [exact HR | lia | lia].
Qed.

Ltac lane_one :=
  repeat first [ rewrite Znth_avx_movehl by lia | rewrite Znth_avx_cast256_128 by lia
               | rewrite Znth_avx_extractf128_hi by lia ];
  simpl;
  eapply Znth_vec8_ok; [ eassumption | lia | lia ].

Ltac lane_tac := intros j Hj;
  assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 3) as Hd by lia;
  destruct Hd as [-> | [-> | [-> | ->]]]; first [ (exfalso; lia) | lane_one ].

Ltac pref_chain := first
  [ assumption
  | (apply cvt_pref_a_s4; [pref_chain | lane_tac])
  | (apply cvt_pref_a_s2; [pref_chain | lane_tac])
  | (apply cvt_pref_a_s1; [pref_chain | lane_tac])
  | (eapply pref8; [ eassumption | lia | pref_chain ]) ].

(* final conversion of the merged output array into the relational postcondition *)
Ltac fa_fin_a p bp zp0 sc0 X0 := multimatch goal with |- context[FloatArray.full p ?n ?l] =>
    let HN := fresh "HN" in let HP := fresh "HP" in let HR := fresh "HR" in
    assert (HN : n = bp) by sz_tac;
    assert (HP : cvt_pref_a zp0 sc0 X0 n l) by pref_chain;
    assert (HR : cvt_avx_rel zp0 sc0 (sublist 0 bp X0) l)
      by (rewrite <- HN; eapply cvt_pref_a_rel; [exact HP | lia | lia]);
    rewrite HN in *;
    Exists l
  end.

Ltac ret_tac p bp zp0 sc0 X0 := left; intros; pre_process; subst;
  match goal with H : cvt_pref_a zp0 sc0 X0 ?k0 ?L0 |- _ => fa_chain p k0 L0 end;
  fa_fin_a p bp zp0 sc0 X0; entailer!.

Ltac loop_exists p := multimatch goal with |- context[FloatArray.full p ?n ?A] => Exists A n end.
