(* MpX86End: the output side of one 16-byte chunk step of the x86 s8 maxpool kernels (pass 0): the stored register = the model lanes, and the
   output-array re-assembly (analogue of MpChunk2.chunk_end0 of the RVV units). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From X86Lib Require Import X86Base X86Lib.
Import Snaive_C_Rules64.
From Mp Require Import MpModel MpModel2 MpLemmas MpLemmas2 MpArr MpX86 MpX86Byte MpChunk2 MpChunk4 MpX86Chunk.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma lane0' : forall T F fb K io is st p d k a0 a1 a2 a3 a4 a5 a6 a7 a8 lo0 hi0,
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
  s8 (bsel (x86_mm_min_epi8 (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_loadu_si128_b F a2) (x86_mm_loadu_si128_b F a3)) (x86_mm_max_epi8 (x86_mm_loadu_si128_b F a4) (x86_mm_loadu_si128_b F a5))) (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_loadu_si128_b F a0) (x86_mm_loadu_si128_b F a1)) (x86_mm_loadu_si128_b F a8)) (x86_mm_max_epi8 (x86_mm_loadu_si128_b F a6) (x86_mm_loadu_si128_b F a7)))) (x86_mm_set1_epi8 lo0)) (x86_mm_set1_epi8 hi0)) k) = mp_accz 1 T F fb K io is st (mp_nv 1 lo0) (mp_nv 1 hi0) p (d + k) 0.
Proof.
  intros T F fb K io is st p d k a0 a1 a2 a3 a4 a5 a6 a7 a8 lo0 hi0 Hk H0 H1 H2 H3 H4 H5 H6 H7 H8.
  rewrite <- (set1_sl8 lo0). rewrite <- (set1_sl8 hi0).
  eapply lane0; eauto.
Qed.

Lemma chunk_end0x : forall T F Out fb K ioff istride step oinc lo0 hi0 C P p d n outp o a0 a1 a2 a3 a4 a5 a6 a7 a8,
  mp_ctx T F Out fb K ioff istride step oinc C P 0 ->
  0 <= p < P -> 0 <= d -> 0 <= n -> n <= 16 -> d + n <= C ->
  o = outp + (p * oinc + d) * sizeof_front_end_type FET_char ->
  a0 = mp_addr T ioff istride step p (mp_ent K 0 0) + d - fb ->
  a1 = mp_addr T ioff istride step p (mp_ent K 0 1) + d - fb ->
  a2 = mp_addr T ioff istride step p (mp_ent K 0 2) + d - fb ->
  a3 = mp_addr T ioff istride step p (mp_ent K 0 3) + d - fb ->
  a4 = mp_addr T ioff istride step p (mp_ent K 0 4) + d - fb ->
  a5 = mp_addr T ioff istride step p (mp_ent K 0 5) + d - fb ->
  a6 = mp_addr T ioff istride step p (mp_ent K 0 6) + d - fb ->
  a7 = mp_addr T ioff istride step p (mp_ent K 0 7) + d - fb ->
  a8 = mp_addr T ioff istride step p (mp_ent K 0 8) + d - fb ->
  CharArray.full o n (x86_store_bytes_s (x86_mm_min_epi8 (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_loadu_si128_b F a2) (x86_mm_loadu_si128_b F a3)) (x86_mm_max_epi8 (x86_mm_loadu_si128_b F a4) (x86_mm_loadu_si128_b F a5))) (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_loadu_si128_b F a0) (x86_mm_loadu_si128_b F a1)) (x86_mm_loadu_si128_b F a8)) (x86_mm_max_epi8 (x86_mm_loadu_si128_b F a6) (x86_mm_loadu_si128_b F a7)))) (x86_mm_set1_epi8 lo0)) (x86_mm_set1_epi8 hi0)) n) **
  (CharArray.full outp (p * oinc + d) (sublist 0 (p * oinc + d) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p 0 d)) **
   CharArray.full (outp + (p * oinc + d + n) * sizeof_front_end_type FET_char) (Zlength Out - (p * oinc + d) - n)
    (sublist (p * oinc + d + n) (Zlength Out) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p 0 d)))
  |-- CharArray.full outp (Zlength Out) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p 0 (d + n)).
Proof.
  intros T F Out fb K ioff istride step oinc lo0 hi0 C P p d n outp o a0 a1 a2 a3 a4 a5 a6 a7 a8
    Hctx Hp Hd Hn0 Hn1 Hdn Ho H0 H1 H2 H3 H4 H5 H6 H7 H8.
  destruct (ctx_facts T F fb K ioff istride step oinc C P Out Hctx) as (HP & HC & Hoinc & HOut).
  pose proof (state_length 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C P Out Hctx p 0 d Hp ltac:(lia)) as HSL.
  rewrite (state_step 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C P Out Hctx p 0 d n Hp Hd ltac:(lia) Hdn).
  match goal with |- context [x86_store_bytes_s ?V n] => set (REG := V) end.
  assert (Hw : x86_store_bytes_s REG n = mp_gen n (fun k => mp_accz 1 T F fb K ioff istride step (mp_nv 1 lo0) (mp_nv 1 hi0) p (d + k) 0)).
  { apply mp_list_ext.
    - rewrite Zlength_x86_store_bytes_s by lia. rewrite mp_gen_length by lia. reflexivity.
    - intros j Hj. rewrite Zlength_x86_store_bytes_s in Hj by lia.
      rewrite mp_gen_nth by lia.
      unfold x86_store_bytes_s. rewrite Znth_agen by lia.
      pose proof (lane0' T F fb K ioff istride step p d j a0 a1 a2 a3 a4 a5 a6 a7 a8 lo0 hi0 ltac:(lia) H0 H1 H2 H3 H4 H5 H6 H7 H8) as L.
      unfold bsel in L. exact L. }
  rewrite Hw.
  assert (Hpo : p * oinc <= (P - 1) * oinc) by nia.
  assert (Hpo0 : 0 <= p * oinc) by nia.
  subst o.
  eapply derivable1_trans.
  2: { apply (char_uncarve outp (Zlength Out) (sublist 0 (p * oinc + d) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p 0 d))
               (mp_gen n (fun k => mp_accz 1 T F fb K ioff istride step (mp_nv 1 lo0) (mp_nv 1 hi0) p (d + k) 0))
               (sublist (p * oinc + d + n) (Zlength Out) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p 0 d))
               (p * oinc + d) n ltac:(lia) ltac:(lia) ltac:(lia)). }
  cancel.
  try (apply derivable1_sepcon_comm).
Qed.

Lemma lane1' : forall T F fb K io is st p t d k VP a0 a1 a2 a3 a4 a5 a6 a7 a8 lo0 hi0,
  0 <= k < 16 -> 1 <= t -> 0 <= (d + k) ->
  s8 (bsel VP k) = mp_accz 1 T F fb K io is st (mp_nv 1 lo0) (mp_nv 1 hi0) p (d + k) (t - 1) ->
  a0 = mp_addr T io is st p (mp_ent K t 0) + d - fb ->
  a1 = mp_addr T io is st p (mp_ent K t 1) + d - fb ->
  a2 = mp_addr T io is st p (mp_ent K t 2) + d - fb ->
  a3 = mp_addr T io is st p (mp_ent K t 3) + d - fb ->
  a4 = mp_addr T io is st p (mp_ent K t 4) + d - fb ->
  a5 = mp_addr T io is st p (mp_ent K t 5) + d - fb ->
  a6 = mp_addr T io is st p (mp_ent K t 6) + d - fb ->
  a7 = mp_addr T io is st p (mp_ent K t 7) + d - fb ->
  a8 = mp_addr T io is st p (mp_ent K t 8) + d - fb ->
  s8 (bsel (x86_mm_min_epi8 (x86_mm_max_epi8 VP (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_loadu_si128_b F a2) (x86_mm_loadu_si128_b F a3)) (x86_mm_max_epi8 (x86_mm_loadu_si128_b F a4) (x86_mm_loadu_si128_b F a5))) (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_loadu_si128_b F a0) (x86_mm_loadu_si128_b F a1)) (x86_mm_loadu_si128_b F a8)) (x86_mm_max_epi8 (x86_mm_loadu_si128_b F a6) (x86_mm_loadu_si128_b F a7))))) (x86_mm_set1_epi8 hi0)) k) = mp_accz 1 T F fb K io is st (mp_nv 1 lo0) (mp_nv 1 hi0) p (d + k) t.
Proof.
  intros T F fb K io is st p t d k VP a0 a1 a2 a3 a4 a5 a6 a7 a8 lo0 hi0 Hk Ht Hdk HV H0 H1 H2 H3 H4 H5 H6 H7 H8.
  rewrite <- (set1_sl8 hi0).
  eapply lane1; eauto.
Qed.

Lemma chunk_end1x : forall T F Out fb K ioff istride step oinc lo0 hi0 C P p d n t outp o V a0 a1 a2 a3 a4 a5 a6 a7 a8,
  mp_ctx T F Out fb K ioff istride step oinc C P 0 ->
  0 <= p < P -> 0 <= d -> n = 16 -> d + n <= C -> 1 <= t -> 9 * t < K ->
  o = outp + (p * oinc + d) * sizeof_front_end_type FET_char ->
  V = sublist (p * oinc + d) (p * oinc + d + 16) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p t d) ->
  a0 = mp_addr T ioff istride step p (mp_ent K t 0) + d - fb ->
  a1 = mp_addr T ioff istride step p (mp_ent K t 1) + d - fb ->
  a2 = mp_addr T ioff istride step p (mp_ent K t 2) + d - fb ->
  a3 = mp_addr T ioff istride step p (mp_ent K t 3) + d - fb ->
  a4 = mp_addr T ioff istride step p (mp_ent K t 4) + d - fb ->
  a5 = mp_addr T ioff istride step p (mp_ent K t 5) + d - fb ->
  a6 = mp_addr T ioff istride step p (mp_ent K t 6) + d - fb ->
  a7 = mp_addr T ioff istride step p (mp_ent K t 7) + d - fb ->
  a8 = mp_addr T ioff istride step p (mp_ent K t 8) + d - fb ->
  CharArray.full o n (x86_store_bytes_s (x86_mm_min_epi8 (x86_mm_max_epi8 (x86_mm_loadu_si128_b V 0) (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_loadu_si128_b F a2) (x86_mm_loadu_si128_b F a3)) (x86_mm_max_epi8 (x86_mm_loadu_si128_b F a4) (x86_mm_loadu_si128_b F a5))) (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_loadu_si128_b F a0) (x86_mm_loadu_si128_b F a1)) (x86_mm_loadu_si128_b F a8)) (x86_mm_max_epi8 (x86_mm_loadu_si128_b F a6) (x86_mm_loadu_si128_b F a7))))) (x86_mm_set1_epi8 hi0)) n) **
  (CharArray.full outp (p * oinc + d) (sublist 0 (p * oinc + d) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p t d)) **
   CharArray.full (outp + (p * oinc + d + n) * sizeof_front_end_type FET_char) (Zlength Out - (p * oinc + d) - n)
    (sublist (p * oinc + d + n) (Zlength Out) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p t d)))
  |-- CharArray.full outp (Zlength Out) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p t (d + n)).
Proof.
  intros T F Out fb K ioff istride step oinc lo0 hi0 C P p d n t outp o V a0 a1 a2 a3 a4 a5 a6 a7 a8
    Hctx Hp Hd Hn Hdn Ht Htk Ho HV H0 H1 H2 H3 H4 H5 H6 H7 H8.
  subst n. subst V.
  destruct (ctx_facts T F fb K ioff istride step oinc C P Out Hctx) as (HP & HC & Hoinc & HOut).
  pose proof (state_length 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C P Out Hctx p t d Hp ltac:(lia)) as HSL.
  rewrite (state_step 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C P Out Hctx p t d 16 Hp Hd ltac:(lia) Hdn).
  match goal with |- context [x86_store_bytes_s ?V 16] => set (REG := V) end.
  assert (Hw : x86_store_bytes_s REG 16 = mp_gen 16 (fun k => mp_accz 1 T F fb K ioff istride step (mp_nv 1 lo0) (mp_nv 1 hi0) p (d + k) t)).
  { apply mp_list_ext.
    - rewrite Zlength_x86_store_bytes_s by lia. rewrite mp_gen_length by lia. reflexivity.
    - intros j Hj. rewrite Zlength_x86_store_bytes_s in Hj by lia.
      rewrite mp_gen_nth by lia.
      unfold x86_store_bytes_s. rewrite Znth_agen by lia.
      assert (HVl : s8 (bsel (x86_mm_loadu_si128_b (sublist (p * oinc + d) (p * oinc + d + 16) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p t d)) 0) j) = mp_accz 1 T F fb K ioff istride step (mp_nv 1 lo0) (mp_nv 1 hi0) p (d + j) (t - 1)).
      { rewrite s8_loadu by lia. rewrite Znth_sublist by lia.
        replace (0 + j + (p * oinc + d)) with (p * oinc + (d + j)) by lia.
        rewrite (state_prev 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C P Out Hctx p t d (d + j) Hp ltac:(lia) ltac:(lia) ltac:(lia)).
        rewrite nv1. apply accz_s8; try (apply mp_nv1_range); lia. }
      pose proof (lane1' T F fb K ioff istride step p t d j _ a0 a1 a2 a3 a4 a5 a6 a7 a8 lo0 hi0 ltac:(lia) Ht ltac:(lia) HVl H0 H1 H2 H3 H4 H5 H6 H7 H8) as L.
      unfold bsel in L. exact L. }
  rewrite Hw.
  assert (Hpo : p * oinc <= (P - 1) * oinc) by nia.
  assert (Hpo0 : 0 <= p * oinc) by nia.
  subst o.
  eapply derivable1_trans.
  2: { apply (char_uncarve outp (Zlength Out) (sublist 0 (p * oinc + d) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p t d))
               (mp_gen 16 (fun k => mp_accz 1 T F fb K ioff istride step (mp_nv 1 lo0) (mp_nv 1 hi0) p (d + k) t))
               (sublist (p * oinc + d + 16) (Zlength Out) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p t d))
               (p * oinc + d) 16 ltac:(lia) ltac:(lia) ltac:(lia)). }
  cancel.
  try (apply derivable1_sepcon_comm).
Qed.

Lemma s8_byte_mod : forall x, -128 <= x <= 127 -> s8 (x mod 256) = x.
Proof.
  intros x H.
  destruct (Z_le_dec 0 x).
  - rewrite (Z.mod_small x 256) by lia. unfold s8. destruct (Z.ltb_spec x 128); lia.
  - assert (E : x mod 256 = x + 256).
    { pose proof (Z.mod_add x 1 256 ltac:(lia)) as E1.
      pose proof (Z.mod_small (x + 256) 256 ltac:(lia)) as E2.
      replace (x + 1 * 256) with (x + 256) in E1 by lia. lia. }
    rewrite E. unfold s8. destruct (Z.ltb_spec (x + 256) 128); lia.
Qed.

Lemma chunk_end1y : forall T F Out fb K ioff istride step oinc lo0 hi0 C P p d n t outp o R a0 a1 a2 a3 a4 a5 a6 a7 a8,
  mp_ctx T F Out fb K ioff istride step oinc C P 0 ->
  0 <= p < P -> 0 <= d -> 0 <= n -> n <= 16 -> d + n <= C -> 1 <= t -> 9 * t < K ->
  o = outp + (p * oinc + d) * sizeof_front_end_type FET_char ->
  mp_tail_rel (sublist (p * oinc + d) (p * oinc + d + n) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p t d)) 0 n R ->
  a0 = mp_addr T ioff istride step p (mp_ent K t 0) + d - fb ->
  a1 = mp_addr T ioff istride step p (mp_ent K t 1) + d - fb ->
  a2 = mp_addr T ioff istride step p (mp_ent K t 2) + d - fb ->
  a3 = mp_addr T ioff istride step p (mp_ent K t 3) + d - fb ->
  a4 = mp_addr T ioff istride step p (mp_ent K t 4) + d - fb ->
  a5 = mp_addr T ioff istride step p (mp_ent K t 5) + d - fb ->
  a6 = mp_addr T ioff istride step p (mp_ent K t 6) + d - fb ->
  a7 = mp_addr T ioff istride step p (mp_ent K t 7) + d - fb ->
  a8 = mp_addr T ioff istride step p (mp_ent K t 8) + d - fb ->
  CharArray.full o n (x86_store_bytes_s (x86_mm_min_epi8 (x86_mm_max_epi8 R (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_loadu_si128_b F a2) (x86_mm_loadu_si128_b F a3)) (x86_mm_max_epi8 (x86_mm_loadu_si128_b F a4) (x86_mm_loadu_si128_b F a5))) (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_max_epi8 (x86_mm_loadu_si128_b F a0) (x86_mm_loadu_si128_b F a1)) (x86_mm_loadu_si128_b F a8)) (x86_mm_max_epi8 (x86_mm_loadu_si128_b F a6) (x86_mm_loadu_si128_b F a7))))) (x86_mm_set1_epi8 hi0)) n) **
  (CharArray.full outp (p * oinc + d) (sublist 0 (p * oinc + d) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p t d)) **
   CharArray.full (outp + (p * oinc + d + n) * sizeof_front_end_type FET_char) (Zlength Out - (p * oinc + d) - n)
    (sublist (p * oinc + d + n) (Zlength Out) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p t d)))
  |-- CharArray.full outp (Zlength Out) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p t (d + n)).
Proof.
  intros T F Out fb K ioff istride step oinc lo0 hi0 C P p d n t outp o R a0 a1 a2 a3 a4 a5 a6 a7 a8
    Hctx Hp Hd Hn0 Hn1 Hdn Ht Htk Ho HR H0 H1 H2 H3 H4 H5 H6 H7 H8.
  destruct (ctx_facts T F fb K ioff istride step oinc C P Out Hctx) as (HP & HC & Hoinc & HOut).
  pose proof (state_length 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C P Out Hctx p t d Hp ltac:(lia)) as HSL.
  rewrite (state_step 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C P Out Hctx p t d n Hp Hd Hn0 Hdn).
  match goal with |- context [x86_store_bytes_s ?V n] => set (REG := V) end.
  assert (Hw : x86_store_bytes_s REG n = mp_gen n (fun k => mp_accz 1 T F fb K ioff istride step (mp_nv 1 lo0) (mp_nv 1 hi0) p (d + k) t)).
  { apply mp_list_ext.
    - rewrite Zlength_x86_store_bytes_s by lia. rewrite mp_gen_length by lia. reflexivity.
    - intros j Hj. rewrite Zlength_x86_store_bytes_s in Hj by lia.
      rewrite mp_gen_nth by lia.
      unfold x86_store_bytes_s. rewrite Znth_agen by lia.
      assert (HVl : s8 (bsel R j) = mp_accz 1 T F fb K ioff istride step (mp_nv 1 lo0) (mp_nv 1 hi0) p (d + j) (t - 1)).
      { destruct HR as (_ & _ & HRk).
        rewrite (HRk j ltac:(lia)). rewrite Znth_sublist by lia.
        replace (0 + j + (p * oinc + d)) with (p * oinc + (d + j)) by lia.
        rewrite (state_prev 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C P Out Hctx p t d (d + j) Hp ltac:(lia) ltac:(lia) ltac:(lia)).
        apply s8_byte_mod.
        apply accz_range; try (apply mp_nv1_range); lia. }
      pose proof (lane1' T F fb K ioff istride step p t d j R a0 a1 a2 a3 a4 a5 a6 a7 a8 lo0 hi0 ltac:(lia) Ht ltac:(lia) HVl H0 H1 H2 H3 H4 H5 H6 H7 H8) as L.
      unfold bsel in L. exact L. }
  rewrite Hw.
  assert (Hpo : p * oinc <= (P - 1) * oinc) by nia.
  assert (Hpo0 : 0 <= p * oinc) by nia.
  subst o.
  eapply derivable1_trans.
  2: { apply (char_uncarve outp (Zlength Out) (sublist 0 (p * oinc + d) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p t d))
               (mp_gen n (fun k => mp_accz 1 T F fb K ioff istride step (mp_nv 1 lo0) (mp_nv 1 hi0) p (d + k) t))
               (sublist (p * oinc + d + n) (Zlength Out) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p t d))
               (p * oinc + d) n ltac:(lia) ltac:(lia) ltac:(lia)). }
  cancel.
  try (apply derivable1_sepcon_comm).
Qed.
