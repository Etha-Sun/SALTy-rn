(* AVX2 kernel-level lane results: 8-element block shape and tail bytes. *)
Require Import ZArith List Lia.
Require Import LaneBase LaneLemmas AvxLists ElemBridge AvxBlocks AvxTail.
Import ListNotations.
Open Scope Z_scope.

Lemma avx_block8_shape : forall p a b, avx_params_ok p ->
  (8 <= length a)%nat -> (8 <= length b)%nat -> Forall i8 (firstn 8 a) -> Forall i8 (firstn 8 b) ->
  exists N, length N = 16%nat /\ inr 8 N /\ avx_block8 p a b = words_of_lanes 8 4 N.
Proof.
  intros p a b (Hs & Hmin & Hmax & Hz) Ha Hb Fa Fb.
  unfold avx_block8, avx_out8. cbv zeta.
  rewrite vacc8_lanes by auto.
  assert (HA : length (firstn 8 a) = 8%nat) by (rewrite length_firstn; lia).
  assert (HB : length (firstn 8 b) = 8%nat) by (rewrite length_firstn; lia).
  set (A := firstn 8 a) in *. set (B := firstn 8 b) in *.
  set (S := map2 (avx_sr p) A B).
  assert (HS : length S = 8%nat) by (unfold S; lens).
  rewrite stage_adds by exact HS.
  set (R := map2 (fun x y => uwrap 16 (ssat 16 (sgn 16 x + sgn 16 y)))
                 (map (fun v => uwrap 16 (ssat 16 (sgn 32 v))) S) (repeat (uwrap 16 (p_ozp p)) 8)).
  assert (HR : length R = 8%nat) by (unfold R; lens).
  assert (IR : inr 16 R) by (unfold R; apply inr_map2_gen; intros; apply uwrap_bounds; lia).
  rewrite stage_pack8 by auto.
  set (T := map (fun v => uwrap 8 (ssat 8 (sgn 16 v))) (R ++ R)).
  assert (HT : length T = 16%nat) by (unfold T; lens).
  assert (IT : inr 8 T) by (unfold T; apply inr_map_uwrap; lia).
  rewrite stage_minmax by auto.
  eexists. split; [|split; [|reflexivity]].
  - lens.
  - apply inr_map2_gen; intros; apply uwrap_bounds; lia.
Qed.

Lemma words16_shape : forall N, length N = 16%nat -> inr 8 N ->
  exists w0 w1 w2 w3, words_of_lanes 8 4 N = [w0; w1; w2; w3] /\
    0 <= w0 < 2^32 /\ 0 <= w1 < 2^32 /\ 0 <= w2 < 2^32 /\ 0 <= w3 < 2^32.
Proof.
  intros N HN IN.
  do 16 (destruct N as [|? N]; [simpl in HN; lia|]). destruct N; [|simpl in HN; lia].
  eexists _, _, _, _. split; [reflexivity|].
  unfold inr in IN. inversion IN as [|? ? H0 R0]; subst. inversion R0 as [|? ? H1 R1]; subst.
  inversion R1 as [|? ? H2 R2]; subst. inversion R2 as [|? ? H3 R3]; subst.
  inversion R3 as [|? ? H4 R4]; subst. inversion R4 as [|? ? H5 R5]; subst.
  inversion R5 as [|? ? H6 R6]; subst. inversion R6 as [|? ? H7 R7]; subst.
  inversion R7 as [|? ? H8 R8]; subst. inversion R8 as [|? ? H9 R9]; subst.
  inversion R9 as [|? ? H10 R10]; subst. inversion R10 as [|? ? H11 R11]; subst.
  inversion R11 as [|? ? H12 R12]; subst. inversion R12 as [|? ? H13 R13]; subst.
  inversion R13 as [|? ? H14 R14]; subst. inversion R14 as [|? ? H15 R15]; subst.
  inversion R15 as [|? ? H16 R16]; subst.
  cbn [firstn skipn pack_lanes].
  repeat rewrite Z.mod_small by lia.
  change (2^8) with 256 in *. change (2^32) with 4294967296.
  repeat split; lia.
Qed.

Theorem avx_tail_ok : forall p a b k, avx_params_ok p ->
  (8 <= length a)%nat -> (8 <= length b)%nat -> Forall i8 (firstn 8 a) -> Forall i8 (firstn 8 b) ->
  1 <= k <= 7 ->
  avx_tail_bytes (avx_block8 p a b) k
  = firstn (Z.to_nat k) (map2 (avx_lane p) (firstn 8 a) (firstn 8 b)).
Proof.
  intros p a b k Hp Ha Hb Fa Fb Hk.
  destruct (avx_block8_shape p a b Hp Ha Hb Fa Fb) as (N & HN & IN & E).
  destruct (words16_shape N HN IN) as (w0&w1&w2&w3&EW&R0&R1&R2&R3).
  rewrite E, EW. rewrite avx_tail_bytes_ok by assumption.
  rewrite <- EW, <- E. rewrite avx_block8_bytes by assumption.
  rewrite firstn_app.
  assert (HL : length (map2 (avx_lane p) (firstn 8 a) (firstn 8 b)) = 8%nat)
    by (rewrite length_map2, !length_firstn; lia).
  rewrite HL.
  replace (Z.to_nat k - 8)%nat with 0%nat by lia. rewrite firstn_O, app_nil_r. reflexivity.
Qed.
