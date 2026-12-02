(* Tail (return) lemmas for the x86 AVX vsigmoid kernel proofs: merging the 4/2/1-lane chunked stores of the tail and
   closing the final array equality. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Require Import Logic.LogicGenerator.demo932.Interface.
From SigLanes Require Import LaneBase AvxLanes AvxLists SigmoidLanes SigmSpec AvxChain Chain AvxLoop.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Lemma mergeL : forall p q n m (L1 L2 : list fp32), q = p + n * 4 -> 0 <= n -> 0 <= m ->
  FloatArray.full p n L1 ** FloatArray.full q m L2 |-- FloatArray.full p (n + m) (L1 ++ L2).
Proof.
  intros p q n m L1 L2 Hq Hn Hm. subst q.
  pose proof (FloatArray.full_merge_to_full p n (n + m) L1 L2 ltac:(lia)) as H.
  replace (n + m - n) with m in H by lia. exact H.
Qed.

Ltac tw_unf E := unfold avx_tail_written in E; cbv zeta iota beta in E; rewrite ?app_nil_l, ?app_nil_r in E.

Lemma tr1 : forall out VF, Zlength VF = 8 ->
  FloatArray.full out 1 (avx_store_ss_list (avx_cast256_128_list VF)) |-- FloatArray.full out 1 (agen 1 (fun j => of32 (Znth j VF 0))).
Proof.
  intros out VF H.
  assert (E : avx_tail_written VF false false true = agen 1 (fun j => of32 (Znth j VF 0))) by exact (avx_tail_written_correct VF 1 H ltac:(lia)).
  tw_unf E. rewrite <- E. entailer!.
Qed.

Lemma tr2 : forall out VF, Zlength VF = 8 ->
  FloatArray.full out 2 (avx_storel_pi_list (avx_cast256_128_list VF)) |-- FloatArray.full out 2 (agen 2 (fun j => of32 (Znth j VF 0))).
Proof.
  intros out VF H.
  assert (E : avx_tail_written VF false true false = agen 2 (fun j => of32 (Znth j VF 0))) by exact (avx_tail_written_correct VF 2 H ltac:(lia)).
  tw_unf E. rewrite <- E. entailer!.
Qed.

Lemma tr3 : forall out VF, Zlength VF = 8 ->
  FloatArray.full (out + 2 * 4) 1 (avx_store_ss_list (avx_movehl_list (avx_cast256_128_list VF) (avx_cast256_128_list VF))) **
  FloatArray.full out 2 (avx_storel_pi_list (avx_cast256_128_list VF)) |-- FloatArray.full out 3 (agen 3 (fun j => of32 (Znth j VF 0))).
Proof.
  intros out VF H.
  assert (E : avx_tail_written VF false true true = agen 3 (fun j => of32 (Znth j VF 0))) by exact (avx_tail_written_correct VF 3 H ltac:(lia)).
  tw_unf E. rewrite <- E.
  sep_apply (mergeL out (out + 2 * 4) 2 1 (avx_storel_pi_list (avx_cast256_128_list VF))
    (avx_store_ss_list (avx_movehl_list (avx_cast256_128_list VF) (avx_cast256_128_list VF))) ltac:(lia) ltac:(lia) ltac:(lia)).
  entailer!.
Qed.

Lemma tr4 : forall out VF, Zlength VF = 8 ->
  FloatArray.full out 4 (avx_storeu128_list (avx_cast256_128_list VF)) |-- FloatArray.full out 4 (agen 4 (fun j => of32 (Znth j VF 0))).
Proof.
  intros out VF H.
  assert (E : avx_tail_written VF true false false = agen 4 (fun j => of32 (Znth j VF 0))) by exact (avx_tail_written_correct VF 4 H ltac:(lia)).
  tw_unf E. rewrite <- E. entailer!.
Qed.

Lemma tr5 : forall out VF, Zlength VF = 8 ->
  FloatArray.full (out + 4 * 4) 1 (avx_store_ss_list (avx_extractf128_hi_list VF)) **
  FloatArray.full out 4 (avx_storeu128_list (avx_cast256_128_list VF)) |-- FloatArray.full out 5 (agen 5 (fun j => of32 (Znth j VF 0))).
Proof.
  intros out VF H.
  assert (E : avx_tail_written VF true false true = agen 5 (fun j => of32 (Znth j VF 0))) by exact (avx_tail_written_correct VF 5 H ltac:(lia)).
  tw_unf E. rewrite <- E.
  sep_apply (mergeL out (out + 4 * 4) 4 1 (avx_storeu128_list (avx_cast256_128_list VF))
    (avx_store_ss_list (avx_extractf128_hi_list VF)) ltac:(lia) ltac:(lia) ltac:(lia)).
  entailer!.
Qed.

Lemma tr6 : forall out VF, Zlength VF = 8 ->
  FloatArray.full (out + 4 * 4) 2 (avx_storel_pi_list (avx_extractf128_hi_list VF)) **
  FloatArray.full out 4 (avx_storeu128_list (avx_cast256_128_list VF)) |-- FloatArray.full out 6 (agen 6 (fun j => of32 (Znth j VF 0))).
Proof.
  intros out VF H.
  assert (E : avx_tail_written VF true true false = agen 6 (fun j => of32 (Znth j VF 0))) by exact (avx_tail_written_correct VF 6 H ltac:(lia)).
  tw_unf E. rewrite <- E.
  sep_apply (mergeL out (out + 4 * 4) 4 2 (avx_storeu128_list (avx_cast256_128_list VF))
    (avx_storel_pi_list (avx_extractf128_hi_list VF)) ltac:(lia) ltac:(lia) ltac:(lia)).
  entailer!.
Qed.

Lemma tr7 : forall out VF, Zlength VF = 8 ->
  FloatArray.full (out + (4 + 2) * 4) 1 (avx_store_ss_list (avx_movehl_list (avx_extractf128_hi_list VF) (avx_extractf128_hi_list VF))) **
  FloatArray.full (out + 4 * 4) 2 (avx_storel_pi_list (avx_extractf128_hi_list VF)) **
  FloatArray.full out 4 (avx_storeu128_list (avx_cast256_128_list VF)) |-- FloatArray.full out 7 (agen 7 (fun j => of32 (Znth j VF 0))).
Proof.
  intros out VF H.
  assert (E : avx_tail_written VF true true true = agen 7 (fun j => of32 (Znth j VF 0))) by exact (avx_tail_written_correct VF 7 H ltac:(lia)).
  tw_unf E. rewrite <- E.
  sep_apply (mergeL out (out + 4 * 4) 4 2 (avx_storeu128_list (avx_cast256_128_list VF))
    (avx_storel_pi_list (avx_extractf128_hi_list VF)) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (mergeL out (out + (4 + 2) * 4) (4 + 2) 1 (avx_storeu128_list (avx_cast256_128_list VF) ++ avx_storel_pi_list (avx_extractf128_hi_list VF))
    (avx_store_ss_list (avx_movehl_list (avx_extractf128_hi_list VF) (avx_extractf128_hi_list VF))) ltac:(lia) ltac:(lia) ltac:(lia)).
  replace (4 + 2 + 1) with 7 by lia.
  entailer!.
Qed.

Lemma ret_core : forall (A : list fp32) N k r ip op inp out (V : list Z),
  Zlength A = N -> 0 <= k -> 0 <= r -> N = k + r -> inp = ip + k * 4 -> out = op + k * 4 ->
  (forall j, 0 <= j < r -> of32 (Znth j V 0) = avx_lane (Znth (j + k) A (of32 0))) ->
  FloatArray.full out r (agen r (fun j => of32 (Znth j V 0))) ** FloatArray.full inp r (sublist k N A) **
  FloatArray.full ip k (sublist 0 k A) ** FloatArray.full op k (sigm_avx (sublist 0 k A))
  |-- FloatArray.full ip N A ** FloatArray.full op N (sigm_avx A).
Proof.
  intros A N k r ip op inp out V HA Hk Hr HN Hinp Hout Hl. subst inp out.
  pose proof (mergeF A ip k r Hk Hr ltac:(lia)) as M1.
  pose proof (avx_chain_pure A k r (k + r) V Hk Hr eq_refl ltac:(lia) Hl) as P.
  assert (SA : sublist 0 (k + r) A = A) by (apply sublist_self; lia).
  rewrite SA in P, M1.
  replace (sublist k N A) with (sublist k (k + r) A) by (f_equal; lia).
  assert (M2 : FloatArray.full op k (sigm_avx (sublist 0 k A)) ** FloatArray.full (op + k * 4) r (agen r (fun j => of32 (Znth j V 0)))
               |-- FloatArray.full op (k + r) (sigm_avx A)).
  { pose proof (mergeL op (op + k * 4) k r (sigm_avx (sublist 0 k A)) (agen r (fun j => of32 (Znth j V 0))) ltac:(lia) Hk Hr) as H.
    rewrite P in H. exact H. }
  rewrite HN. sep_apply M1. sep_apply M2. entailer!.
Qed.

Lemma ret_lane : forall (A : list fp32) N k r T m, Zlength A = N -> 0 <= k -> 0 <= r -> r <= 8 -> N = k + r -> m = r ->
  forall j, 0 <= j < r ->
  of32 (Znth j (avx_chain T (avx_maskload_list (avx_prefix_mask_list m) (sublist k N A))) 0) = avx_lane (Znth (j + k) A (of32 0)).
Proof.
  intros A N k r T m HA Hk Hr Hr8 HN Hm j Hj. subst m.
  rewrite Znth_avx_chain by lia. rewrite of32_bits32.
  rewrite Znth_avx_maskload by lia. rewrite Znth_avx_prefix_mask by lia.
  assert (Hjr : (j <? r) = true) by (apply Z.ltb_lt; lia). rewrite Hjr.
  unfold avx_maskload_lane. replace (Z.testbit 4294967295 31) with true by reflexivity.
  rewrite of32_bits32. rewrite Znth_sublist by (try rewrite Zlength_sublist; lia).
  reflexivity.
Qed.

Ltac mtail :=
  first
  [ match goal with |- context [FloatArray.full ?o 4 (avx_storeu128_list (avx_cast256_128_list (avx_chain ?T ?X)))] =>
      sep_apply (tr7 o (avx_chain T X) (Zlength_avx_chain T X)) end
  | match goal with |- context [FloatArray.full ?o 4 (avx_storeu128_list (avx_cast256_128_list (avx_chain ?T ?X)))] =>
      sep_apply (tr6 o (avx_chain T X) (Zlength_avx_chain T X)) end
  | match goal with |- context [FloatArray.full ?o 4 (avx_storeu128_list (avx_cast256_128_list (avx_chain ?T ?X)))] =>
      sep_apply (tr5 o (avx_chain T X) (Zlength_avx_chain T X)) end
  | match goal with |- context [FloatArray.full ?o 4 (avx_storeu128_list (avx_cast256_128_list (avx_chain ?T ?X)))] =>
      sep_apply (tr4 o (avx_chain T X) (Zlength_avx_chain T X)) end
  | match goal with |- context [FloatArray.full ?o 2 (avx_storel_pi_list (avx_cast256_128_list (avx_chain ?T ?X)))] =>
      sep_apply (tr3 o (avx_chain T X) (Zlength_avx_chain T X)) end
  | match goal with |- context [FloatArray.full ?o 2 (avx_storel_pi_list (avx_cast256_128_list (avx_chain ?T ?X)))] =>
      sep_apply (tr2 o (avx_chain T X) (Zlength_avx_chain T X)) end
  | match goal with |- context [FloatArray.full ?o 1 (avx_store_ss_list (avx_cast256_128_list (avx_chain ?T ?X)))] =>
      sep_apply (tr1 o (avx_chain T X) (Zlength_avx_chain T X)) end ].
