(* MpX86EndU (u8 variant of MpX86End; generated from MpX86Chunk/MpX86End by scratch/mk_endU.py):  the output side of one 16-byte chunk step of the x86 s8 maxpool kernels (pass 0): the stored register = the model lanes, and the
   output-array re-assembly (analogue of MpChunk2.chunk_end0 of the RVV units). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From X86Lib Require Import X86Base X86Lib.
Import Snaive_C_Rules64.
From Mp Require Import MpModel MpModel2 MpLemmas MpLemmas2 MpArr MpX86 MpX86Byte MpChunk2 MpChunk4 MpChunkU2 MpChunkU3 MpX86Chunk.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma nv0_in : forall z, 0 <= z <= 255 -> mp_nv 0 z = z.
Proof. intros z H. unfold mp_nv. simpl. unfold mp_u8. apply Z.mod_small. lia. Qed.

Lemma u_loadu : forall T i k, 0 <= k < 16 -> bsel (x86_mm_loadu_si128_b T i) k = mp_nv 0 (Znth (i + k) T 0).
Proof. intros. rewrite bsel_loadu by assumption. reflexivity. Qed.

Lemma set1_ul8 : forall v, x86_mm_set1_epi8 (unsigned_last_nbits v 8) = x86_mm_set1_epi8 v.
Proof.
  intros v. unfold x86_mm_set1_epi8.
  assert (E : unsigned_last_nbits v 8 mod 256 = v mod 256).
  { unfold unsigned_last_nbits. change (2 ^ 8) with 256. apply Z.mod_mod; lia. }
  unfold pk4. rewrite E. reflexivity.
Qed.

Lemma u_set1 : forall v k, 0 <= k < 16 -> bsel (x86_mm_set1_epi8 (unsigned_last_nbits v 8)) k = mp_nv 0 v.
Proof.
  intros v k Hk. rewrite set1_ul8. rewrite bsel_set1 by assumption. reflexivity.
Qed.

(* the max tree lane by lane *)
Lemma lane_treeU : forall (V0 V1 V2 V3 V4 V5 V6 V7 V8 : list Z) k, 0 <= k < 16 ->
  (bsel (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 V2 V3) (x86_mm_max_epu8 V4 V5)) (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 V0 V1) V8) (x86_mm_max_epu8 V6 V7))) k) = mp_tree (fun j => (bsel (nth (Z.to_nat j) [V0; V1; V2; V3; V4; V5; V6; V7; V8] nil) k)).
Proof.
  intros V0 V1 V2 V3 V4 V5 V6 V7 V8 k Hk.
  repeat rewrite bsel_max_epu8 by assumption.
  unfold mp_tree. simpl. reflexivity.
Qed.

Lemma lane_slotsU : forall T F fb K io is st p tp d k a0 a1 a2 a3 a4 a5 a6 a7 a8,
  0 <= k < 16 ->
  a0 = mp_addr T io is st p (mp_ent K tp 0) + d - fb ->
  a1 = mp_addr T io is st p (mp_ent K tp 1) + d - fb ->
  a2 = mp_addr T io is st p (mp_ent K tp 2) + d - fb ->
  a3 = mp_addr T io is st p (mp_ent K tp 3) + d - fb ->
  a4 = mp_addr T io is st p (mp_ent K tp 4) + d - fb ->
  a5 = mp_addr T io is st p (mp_ent K tp 5) + d - fb ->
  a6 = mp_addr T io is st p (mp_ent K tp 6) + d - fb ->
  a7 = mp_addr T io is st p (mp_ent K tp 7) + d - fb ->
  a8 = mp_addr T io is st p (mp_ent K tp 8) + d - fb ->
  (bsel (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a2) (x86_mm_loadu_si128_b F a3)) (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a4) (x86_mm_loadu_si128_b F a5))) (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a0) (x86_mm_loadu_si128_b F a1)) (x86_mm_loadu_si128_b F a8)) (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a6) (x86_mm_loadu_si128_b F a7)))) k) = mp_tree (fun j => mp_slot 0 T F fb K io is st p tp j (d + k)).
Proof.
  intros T F fb K io is st p tp d k a0 a1 a2 a3 a4 a5 a6 a7 a8 Hk H0 H1 H2 H3 H4 H5 H6 H7 H8.
  repeat rewrite bsel_max_epu8 by assumption.
  repeat rewrite u_loadu by assumption.
  unfold mp_tree. subst a0 a1 a2 a3 a4 a5 a6 a7 a8.
  unfold mp_slot, mp_byte.
  repeat match goal with |- context [Znth (mp_addr T io is st p ?e + d - fb + k) F 0] =>
    replace (mp_addr T io is st p e + d - fb + k) with (mp_addr T io is st p e + (d + k) - fb) by lia end.
  reflexivity.
Qed.

Lemma lane0U : forall T F fb K io is st p d k a0 a1 a2 a3 a4 a5 a6 a7 a8 lo0 hi0,
  0 <= k < 16 ->
  a0 = mp_addr T io is st p (mp_ent K 0 0) + d - fb ->
  a1 = mp_addr T io is st p (mp_ent K 0 1) + d - fb ->
  a2 = mp_addr T io is st p (mp_ent K 0 2) + d - fb ->
  a3 = mp_addr T io is st p (mp_ent K 0 3) + d - fb ->
  a4 = mp_addr T io is st p (mp_ent K 0 4) + d - fb ->
  a5 = mp_addr T io is st p (mp_ent K 0 5) + d - fb ->
  a6 = mp_addr T io is st p (mp_ent K 0 6) + d - fb ->
  a7 = mp_addr T io is st p (mp_ent K 0 7) + d - fb ->
  a8 = mp_addr T io is st p (mp_ent K 0 8) + d - fb ->
  (bsel (x86_mm_min_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a2) (x86_mm_loadu_si128_b F a3)) (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a4) (x86_mm_loadu_si128_b F a5))) (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a0) (x86_mm_loadu_si128_b F a1)) (x86_mm_loadu_si128_b F a8)) (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a6) (x86_mm_loadu_si128_b F a7)))) (x86_mm_set1_epi8 (unsigned_last_nbits lo0 8))) (x86_mm_set1_epi8 (unsigned_last_nbits hi0 8))) k) = mp_accz 0 T F fb K io is st (mp_nv 0 lo0) (mp_nv 0 hi0) p (d + k) 0.
Proof.
  intros T F fb K io is st p d k a0 a1 a2 a3 a4 a5 a6 a7 a8 lo0 hi0 Hk H0 H1 H2 H3 H4 H5 H6 H7 H8.
  rewrite bsel_min_epu8 by assumption. rewrite bsel_max_epu8 by assumption.
  rewrite u_set1 by assumption. rewrite u_set1 by assumption.
  rewrite (lane_slotsU T F fb K io is st p 0 d k a0 a1 a2 a3 a4 a5 a6 a7 a8 Hk H0 H1 H2 H3 H4 H5 H6 H7 H8).
  rewrite mp_accz0. unfold mp_acc0. reflexivity.
Qed.

Lemma lane1U : forall T F fb K io is st p t d k VP a0 a1 a2 a3 a4 a5 a6 a7 a8 lo0 hi0,
  0 <= k < 16 -> 1 <= t -> 0 <= (d + k) ->
  (bsel VP k) = mp_accz 0 T F fb K io is st (mp_nv 0 lo0) (mp_nv 0 hi0) p (d + k) (t - 1) ->
  a0 = mp_addr T io is st p (mp_ent K t 0) + d - fb ->
  a1 = mp_addr T io is st p (mp_ent K t 1) + d - fb ->
  a2 = mp_addr T io is st p (mp_ent K t 2) + d - fb ->
  a3 = mp_addr T io is st p (mp_ent K t 3) + d - fb ->
  a4 = mp_addr T io is st p (mp_ent K t 4) + d - fb ->
  a5 = mp_addr T io is st p (mp_ent K t 5) + d - fb ->
  a6 = mp_addr T io is st p (mp_ent K t 6) + d - fb ->
  a7 = mp_addr T io is st p (mp_ent K t 7) + d - fb ->
  a8 = mp_addr T io is st p (mp_ent K t 8) + d - fb ->
  (bsel (x86_mm_min_epu8 (x86_mm_max_epu8 VP (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a2) (x86_mm_loadu_si128_b F a3)) (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a4) (x86_mm_loadu_si128_b F a5))) (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a0) (x86_mm_loadu_si128_b F a1)) (x86_mm_loadu_si128_b F a8)) (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a6) (x86_mm_loadu_si128_b F a7))))) (x86_mm_set1_epi8 (unsigned_last_nbits hi0 8))) k) = mp_accz 0 T F fb K io is st (mp_nv 0 lo0) (mp_nv 0 hi0) p (d + k) t.
Proof.
  intros T F fb K io is st p t d k VP a0 a1 a2 a3 a4 a5 a6 a7 a8 lo0 hi0 Hk Ht Hdk HV H0 H1 H2 H3 H4 H5 H6 H7 H8.
  rewrite bsel_min_epu8 by assumption. rewrite bsel_max_epu8 by assumption.
  rewrite u_set1 by assumption.
  rewrite (lane_slotsU T F fb K io is st p t d k a0 a1 a2 a3 a4 a5 a6 a7 a8 Hk H0 H1 H2 H3 H4 H5 H6 H7 H8).
  rewrite HV.
  rewrite (accz_succ' 0 T F fb K io is st (mp_nv 0 lo0) (mp_nv 0 hi0) p (d + k) t Ht). unfold mp_accn.
  rewrite Z.max_comm. reflexivity.
Qed.

Lemma lane0U' : forall T F fb K io is st p d k a0 a1 a2 a3 a4 a5 a6 a7 a8 lo0 hi0,
  0 <= k < 16 ->
  a0 = mp_addr T io is st p (mp_ent K 0 0) + d - fb ->
  a1 = mp_addr T io is st p (mp_ent K 0 1) + d - fb ->
  a2 = mp_addr T io is st p (mp_ent K 0 2) + d - fb ->
  a3 = mp_addr T io is st p (mp_ent K 0 3) + d - fb ->
  a4 = mp_addr T io is st p (mp_ent K 0 4) + d - fb ->
  a5 = mp_addr T io is st p (mp_ent K 0 5) + d - fb ->
  a6 = mp_addr T io is st p (mp_ent K 0 6) + d - fb ->
  a7 = mp_addr T io is st p (mp_ent K 0 7) + d - fb ->
  a8 = mp_addr T io is st p (mp_ent K 0 8) + d - fb ->
  (bsel (x86_mm_min_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a2) (x86_mm_loadu_si128_b F a3)) (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a4) (x86_mm_loadu_si128_b F a5))) (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a0) (x86_mm_loadu_si128_b F a1)) (x86_mm_loadu_si128_b F a8)) (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a6) (x86_mm_loadu_si128_b F a7)))) (x86_mm_set1_epi8 lo0)) (x86_mm_set1_epi8 hi0)) k) = mp_accz 0 T F fb K io is st (mp_nv 0 lo0) (mp_nv 0 hi0) p (d + k) 0.
Proof.
  intros T F fb K io is st p d k a0 a1 a2 a3 a4 a5 a6 a7 a8 lo0 hi0 Hk H0 H1 H2 H3 H4 H5 H6 H7 H8.
  rewrite <- (set1_ul8 lo0). rewrite <- (set1_ul8 hi0).
  eapply lane0U; eauto.
Qed.

Lemma chunk_end0xU : forall T F Out fb K ioff istride step oinc lo0 hi0 C P p d n outp o a0 a1 a2 a3 a4 a5 a6 a7 a8,
  mp_ctx T F Out fb K ioff istride step oinc C P 0 ->
  0 <= p < P -> 0 <= d -> 0 <= n -> n <= 16 -> d + n <= C ->
  o = outp + (p * oinc + d) * sizeof_front_end_type FET_uchar ->
  a0 = mp_addr T ioff istride step p (mp_ent K 0 0) + d - fb ->
  a1 = mp_addr T ioff istride step p (mp_ent K 0 1) + d - fb ->
  a2 = mp_addr T ioff istride step p (mp_ent K 0 2) + d - fb ->
  a3 = mp_addr T ioff istride step p (mp_ent K 0 3) + d - fb ->
  a4 = mp_addr T ioff istride step p (mp_ent K 0 4) + d - fb ->
  a5 = mp_addr T ioff istride step p (mp_ent K 0 5) + d - fb ->
  a6 = mp_addr T ioff istride step p (mp_ent K 0 6) + d - fb ->
  a7 = mp_addr T ioff istride step p (mp_ent K 0 7) + d - fb ->
  a8 = mp_addr T ioff istride step p (mp_ent K 0 8) + d - fb ->
  UCharArray.full o n (x86_store_bytes_u (x86_mm_min_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a2) (x86_mm_loadu_si128_b F a3)) (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a4) (x86_mm_loadu_si128_b F a5))) (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a0) (x86_mm_loadu_si128_b F a1)) (x86_mm_loadu_si128_b F a8)) (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a6) (x86_mm_loadu_si128_b F a7)))) (x86_mm_set1_epi8 lo0)) (x86_mm_set1_epi8 hi0)) n) **
  (UCharArray.full outp (p * oinc + d) (sublist 0 (p * oinc + d) (mp_state 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C Out p 0 d)) **
   UCharArray.full (outp + (p * oinc + d + n) * sizeof_front_end_type FET_uchar) (Zlength Out - (p * oinc + d) - n)
    (sublist (p * oinc + d + n) (Zlength Out) (mp_state 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C Out p 0 d)))
  |-- UCharArray.full outp (Zlength Out) (mp_state 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C Out p 0 (d + n)).
Proof.
  intros T F Out fb K ioff istride step oinc lo0 hi0 C P p d n outp o a0 a1 a2 a3 a4 a5 a6 a7 a8
    Hctx Hp Hd Hn0 Hn1 Hdn Ho H0 H1 H2 H3 H4 H5 H6 H7 H8.
  destruct (ctx_facts T F fb K ioff istride step oinc C P Out Hctx) as (HP & HC & Hoinc & HOut).
  pose proof (state_length 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C P Out Hctx p 0 d Hp ltac:(lia)) as HSL.
  rewrite (state_step 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C P Out Hctx p 0 d n Hp Hd ltac:(lia) Hdn).
  match goal with |- context [x86_store_bytes_u ?V n] => set (REG := V) end.
  assert (Hw : x86_store_bytes_u REG n = mp_gen n (fun k => mp_accz 0 T F fb K ioff istride step (mp_nv 0 lo0) (mp_nv 0 hi0) p (d + k) 0)).
  { apply mp_list_ext.
    - rewrite Zlength_x86_store_bytes_u by lia. rewrite mp_gen_length by lia. reflexivity.
    - intros j Hj. rewrite Zlength_x86_store_bytes_u in Hj by lia.
      rewrite mp_gen_nth by lia.
      unfold x86_store_bytes_u. rewrite Znth_agen by lia.
      pose proof (lane0U' T F fb K ioff istride step p d j a0 a1 a2 a3 a4 a5 a6 a7 a8 lo0 hi0 ltac:(lia) H0 H1 H2 H3 H4 H5 H6 H7 H8) as L.
      unfold bsel in L. exact L. }
  rewrite Hw.
  assert (Hpo : p * oinc <= (P - 1) * oinc) by nia.
  assert (Hpo0 : 0 <= p * oinc) by nia.
  subst o.
  eapply derivable1_trans.
  2: { apply (uchar_uncarve outp (Zlength Out) (sublist 0 (p * oinc + d) (mp_state 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C Out p 0 d))
               (mp_gen n (fun k => mp_accz 0 T F fb K ioff istride step (mp_nv 0 lo0) (mp_nv 0 hi0) p (d + k) 0))
               (sublist (p * oinc + d + n) (Zlength Out) (mp_state 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C Out p 0 d))
               (p * oinc + d) n ltac:(lia) ltac:(lia) ltac:(lia)). }
  cancel.
  try (apply derivable1_sepcon_comm).
Qed.

Lemma lane1U' : forall T F fb K io is st p t d k VP a0 a1 a2 a3 a4 a5 a6 a7 a8 lo0 hi0,
  0 <= k < 16 -> 1 <= t -> 0 <= (d + k) ->
  (bsel VP k) = mp_accz 0 T F fb K io is st (mp_nv 0 lo0) (mp_nv 0 hi0) p (d + k) (t - 1) ->
  a0 = mp_addr T io is st p (mp_ent K t 0) + d - fb ->
  a1 = mp_addr T io is st p (mp_ent K t 1) + d - fb ->
  a2 = mp_addr T io is st p (mp_ent K t 2) + d - fb ->
  a3 = mp_addr T io is st p (mp_ent K t 3) + d - fb ->
  a4 = mp_addr T io is st p (mp_ent K t 4) + d - fb ->
  a5 = mp_addr T io is st p (mp_ent K t 5) + d - fb ->
  a6 = mp_addr T io is st p (mp_ent K t 6) + d - fb ->
  a7 = mp_addr T io is st p (mp_ent K t 7) + d - fb ->
  a8 = mp_addr T io is st p (mp_ent K t 8) + d - fb ->
  (bsel (x86_mm_min_epu8 (x86_mm_max_epu8 VP (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a2) (x86_mm_loadu_si128_b F a3)) (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a4) (x86_mm_loadu_si128_b F a5))) (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a0) (x86_mm_loadu_si128_b F a1)) (x86_mm_loadu_si128_b F a8)) (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a6) (x86_mm_loadu_si128_b F a7))))) (x86_mm_set1_epi8 hi0)) k) = mp_accz 0 T F fb K io is st (mp_nv 0 lo0) (mp_nv 0 hi0) p (d + k) t.
Proof.
  intros T F fb K io is st p t d k VP a0 a1 a2 a3 a4 a5 a6 a7 a8 lo0 hi0 Hk Ht Hdk HV H0 H1 H2 H3 H4 H5 H6 H7 H8.
  rewrite <- (set1_ul8 hi0).
  eapply lane1U; eauto.
Qed.

Lemma chunk_end1xU : forall T F Out fb K ioff istride step oinc lo0 hi0 C P p d n t outp o V a0 a1 a2 a3 a4 a5 a6 a7 a8,
  mp_ctx T F Out fb K ioff istride step oinc C P 0 ->
  0 <= p < P -> 0 <= d -> n = 16 -> d + n <= C -> 1 <= t -> 9 * t < K ->
  o = outp + (p * oinc + d) * sizeof_front_end_type FET_uchar ->
  V = sublist (p * oinc + d) (p * oinc + d + 16) (mp_state 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C Out p t d) ->
  a0 = mp_addr T ioff istride step p (mp_ent K t 0) + d - fb ->
  a1 = mp_addr T ioff istride step p (mp_ent K t 1) + d - fb ->
  a2 = mp_addr T ioff istride step p (mp_ent K t 2) + d - fb ->
  a3 = mp_addr T ioff istride step p (mp_ent K t 3) + d - fb ->
  a4 = mp_addr T ioff istride step p (mp_ent K t 4) + d - fb ->
  a5 = mp_addr T ioff istride step p (mp_ent K t 5) + d - fb ->
  a6 = mp_addr T ioff istride step p (mp_ent K t 6) + d - fb ->
  a7 = mp_addr T ioff istride step p (mp_ent K t 7) + d - fb ->
  a8 = mp_addr T ioff istride step p (mp_ent K t 8) + d - fb ->
  UCharArray.full o n (x86_store_bytes_u (x86_mm_min_epu8 (x86_mm_max_epu8 (x86_mm_loadu_si128_b V 0) (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a2) (x86_mm_loadu_si128_b F a3)) (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a4) (x86_mm_loadu_si128_b F a5))) (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a0) (x86_mm_loadu_si128_b F a1)) (x86_mm_loadu_si128_b F a8)) (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a6) (x86_mm_loadu_si128_b F a7))))) (x86_mm_set1_epi8 hi0)) n) **
  (UCharArray.full outp (p * oinc + d) (sublist 0 (p * oinc + d) (mp_state 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C Out p t d)) **
   UCharArray.full (outp + (p * oinc + d + n) * sizeof_front_end_type FET_uchar) (Zlength Out - (p * oinc + d) - n)
    (sublist (p * oinc + d + n) (Zlength Out) (mp_state 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C Out p t d)))
  |-- UCharArray.full outp (Zlength Out) (mp_state 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C Out p t (d + n)).
Proof.
  intros T F Out fb K ioff istride step oinc lo0 hi0 C P p d n t outp o V a0 a1 a2 a3 a4 a5 a6 a7 a8
    Hctx Hp Hd Hn Hdn Ht Htk Ho HV H0 H1 H2 H3 H4 H5 H6 H7 H8.
  subst n. subst V.
  destruct (ctx_facts T F fb K ioff istride step oinc C P Out Hctx) as (HP & HC & Hoinc & HOut).
  pose proof (state_length 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C P Out Hctx p t d Hp ltac:(lia)) as HSL.
  rewrite (state_step 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C P Out Hctx p t d 16 Hp Hd ltac:(lia) Hdn).
  match goal with |- context [x86_store_bytes_u ?V 16] => set (REG := V) end.
  assert (Hw : x86_store_bytes_u REG 16 = mp_gen 16 (fun k => mp_accz 0 T F fb K ioff istride step (mp_nv 0 lo0) (mp_nv 0 hi0) p (d + k) t)).
  { apply mp_list_ext.
    - rewrite Zlength_x86_store_bytes_u by lia. rewrite mp_gen_length by lia. reflexivity.
    - intros j Hj. rewrite Zlength_x86_store_bytes_u in Hj by lia.
      rewrite mp_gen_nth by lia.
      unfold x86_store_bytes_u. rewrite Znth_agen by lia.
      assert (HVl : (bsel (x86_mm_loadu_si128_b (sublist (p * oinc + d) (p * oinc + d + 16) (mp_state 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C Out p t d)) 0) j) = mp_accz 0 T F fb K ioff istride step (mp_nv 0 lo0) (mp_nv 0 hi0) p (d + j) (t - 1)).
      { rewrite u_loadu by lia. rewrite Znth_sublist by lia.
        replace (0 + j + (p * oinc + d)) with (p * oinc + (d + j)) by lia.
        rewrite (state_prev 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C P Out Hctx p t d (d + j) Hp ltac:(lia) ltac:(lia) ltac:(lia)).
        apply nv0_in. apply accz_range_u; try (apply mp_nv0_range); lia. }
      pose proof (lane1U' T F fb K ioff istride step p t d j _ a0 a1 a2 a3 a4 a5 a6 a7 a8 lo0 hi0 ltac:(lia) Ht ltac:(lia) HVl H0 H1 H2 H3 H4 H5 H6 H7 H8) as L.
      unfold bsel in L. exact L. }
  rewrite Hw.
  assert (Hpo : p * oinc <= (P - 1) * oinc) by nia.
  assert (Hpo0 : 0 <= p * oinc) by nia.
  subst o.
  eapply derivable1_trans.
  2: { apply (uchar_uncarve outp (Zlength Out) (sublist 0 (p * oinc + d) (mp_state 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C Out p t d))
               (mp_gen 16 (fun k => mp_accz 0 T F fb K ioff istride step (mp_nv 0 lo0) (mp_nv 0 hi0) p (d + k) t))
               (sublist (p * oinc + d + 16) (Zlength Out) (mp_state 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C Out p t d))
               (p * oinc + d) 16 ltac:(lia) ltac:(lia) ltac:(lia)). }
  cancel.
  try (apply derivable1_sepcon_comm).
Qed.

Lemma chunk_end1yU : forall T F Out fb K ioff istride step oinc lo0 hi0 C P p d n t outp o R a0 a1 a2 a3 a4 a5 a6 a7 a8,
  mp_ctx T F Out fb K ioff istride step oinc C P 0 ->
  0 <= p < P -> 0 <= d -> 0 <= n -> n <= 16 -> d + n <= C -> 1 <= t -> 9 * t < K ->
  o = outp + (p * oinc + d) * sizeof_front_end_type FET_uchar ->
  mp_tail_rel (sublist (p * oinc + d) (p * oinc + d + n) (mp_state 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C Out p t d)) 0 n R ->
  a0 = mp_addr T ioff istride step p (mp_ent K t 0) + d - fb ->
  a1 = mp_addr T ioff istride step p (mp_ent K t 1) + d - fb ->
  a2 = mp_addr T ioff istride step p (mp_ent K t 2) + d - fb ->
  a3 = mp_addr T ioff istride step p (mp_ent K t 3) + d - fb ->
  a4 = mp_addr T ioff istride step p (mp_ent K t 4) + d - fb ->
  a5 = mp_addr T ioff istride step p (mp_ent K t 5) + d - fb ->
  a6 = mp_addr T ioff istride step p (mp_ent K t 6) + d - fb ->
  a7 = mp_addr T ioff istride step p (mp_ent K t 7) + d - fb ->
  a8 = mp_addr T ioff istride step p (mp_ent K t 8) + d - fb ->
  UCharArray.full o n (x86_store_bytes_u (x86_mm_min_epu8 (x86_mm_max_epu8 R (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a2) (x86_mm_loadu_si128_b F a3)) (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a4) (x86_mm_loadu_si128_b F a5))) (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a0) (x86_mm_loadu_si128_b F a1)) (x86_mm_loadu_si128_b F a8)) (x86_mm_max_epu8 (x86_mm_loadu_si128_b F a6) (x86_mm_loadu_si128_b F a7))))) (x86_mm_set1_epi8 hi0)) n) **
  (UCharArray.full outp (p * oinc + d) (sublist 0 (p * oinc + d) (mp_state 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C Out p t d)) **
   UCharArray.full (outp + (p * oinc + d + n) * sizeof_front_end_type FET_uchar) (Zlength Out - (p * oinc + d) - n)
    (sublist (p * oinc + d + n) (Zlength Out) (mp_state 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C Out p t d)))
  |-- UCharArray.full outp (Zlength Out) (mp_state 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C Out p t (d + n)).
Proof.
  intros T F Out fb K ioff istride step oinc lo0 hi0 C P p d n t outp o R a0 a1 a2 a3 a4 a5 a6 a7 a8
    Hctx Hp Hd Hn0 Hn1 Hdn Ht Htk Ho HR H0 H1 H2 H3 H4 H5 H6 H7 H8.
  destruct (ctx_facts T F fb K ioff istride step oinc C P Out Hctx) as (HP & HC & Hoinc & HOut).
  pose proof (state_length 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C P Out Hctx p t d Hp ltac:(lia)) as HSL.
  rewrite (state_step 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C P Out Hctx p t d n Hp Hd Hn0 Hdn).
  match goal with |- context [x86_store_bytes_u ?V n] => set (REG := V) end.
  assert (Hw : x86_store_bytes_u REG n = mp_gen n (fun k => mp_accz 0 T F fb K ioff istride step (mp_nv 0 lo0) (mp_nv 0 hi0) p (d + k) t)).
  { apply mp_list_ext.
    - rewrite Zlength_x86_store_bytes_u by lia. rewrite mp_gen_length by lia. reflexivity.
    - intros j Hj. rewrite Zlength_x86_store_bytes_u in Hj by lia.
      rewrite mp_gen_nth by lia.
      unfold x86_store_bytes_u. rewrite Znth_agen by lia.
      assert (HVl : (bsel R j) = mp_accz 0 T F fb K ioff istride step (mp_nv 0 lo0) (mp_nv 0 hi0) p (d + j) (t - 1)).
      { destruct HR as (_ & _ & HRk).
        rewrite (HRk j ltac:(lia)). rewrite Znth_sublist by lia.
        replace (0 + j + (p * oinc + d)) with (p * oinc + (d + j)) by lia.
        rewrite (state_prev 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C P Out Hctx p t d (d + j) Hp ltac:(lia) ltac:(lia) ltac:(lia)).
        apply Z.mod_small. pose proof (accz_range_u T F fb K ioff istride step (mp_nv 0 lo0) (mp_nv 0 hi0) p (d + j) (t - 1) (mp_nv0_range lo0) (mp_nv0_range hi0) ltac:(lia)). lia. }
      pose proof (lane1U' T F fb K ioff istride step p t d j R a0 a1 a2 a3 a4 a5 a6 a7 a8 lo0 hi0 ltac:(lia) Ht ltac:(lia) HVl H0 H1 H2 H3 H4 H5 H6 H7 H8) as L.
      unfold bsel in L. exact L. }
  rewrite Hw.
  assert (Hpo : p * oinc <= (P - 1) * oinc) by nia.
  assert (Hpo0 : 0 <= p * oinc) by nia.
  subst o.
  eapply derivable1_trans.
  2: { apply (uchar_uncarve outp (Zlength Out) (sublist 0 (p * oinc + d) (mp_state 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C Out p t d))
               (mp_gen n (fun k => mp_accz 0 T F fb K ioff istride step (mp_nv 0 lo0) (mp_nv 0 hi0) p (d + k) t))
               (sublist (p * oinc + d + n) (Zlength Out) (mp_state 0 T F fb K ioff istride step oinc (mp_nv 0 lo0) (mp_nv 0 hi0) C Out p t d))
               (p * oinc + d) n ltac:(lia) ltac:(lia) ltac:(lia)). }
  cancel.
  try (apply derivable1_sepcon_comm).
Qed.
