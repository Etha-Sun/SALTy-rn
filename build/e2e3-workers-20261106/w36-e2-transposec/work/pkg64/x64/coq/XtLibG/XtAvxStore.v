(* The bytes written by the stores of the AVX unit are the column data (E = 8): full 32-byte stores of the 4-row loop, 16-byte / 8-byte stores of the tail.
   NET = xt_net X0 X1 X2 X3 c with X_k = maskload(MK, IN, off_k); the lane is active (xt_mon MK c = true) iff the column exists. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtRvvLane XtX86 XtX86Net XtX86Col.
From X86Lib Require Import X86Base X86Lib.
From XtLibG Require Import XtAvx XtAvxCol XtAvxChain.
Local Open Scope Z_scope.

Lemma xt_lo_xb : forall X b q, (b = 0 \/ b = 1) -> 0 <= q < 16 -> Zlength X = 8 -> xb (xt_lo X b) q = xb X (16 * b + q).
Proof.
  intros X b q Hb Hq HX. unfold xb.
  assert (Hq4 : 0 <= q / 4 < 4) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (E1 : (16 * b + q) / 4 = 4 * b + q / 4) by (replace (16 * b + q) with (q + (4 * b) * 4) by ring; rewrite Z.div_add by lia; lia).
  assert (E2 : (16 * b + q) mod 4 = q mod 4) by (replace (16 * b + q) with (q + (4 * b) * 4) by ring; rewrite Z.mod_add by lia; reflexivity).
  rewrite E1, E2. unfold xt_lo.
  destruct Hb as [-> | ->]; cbv [Z.eqb Pos.eqb]; cbv iota; unfold x86_mm256_extractf128_pd, x86_mm256_castpd256_pd128;
    rewrite Znth_agen by lia; f_equal; f_equal; lia.
Qed.

(* the bytes of lanes s .. s+n-1 of NET are the column data of rows irow .. irow+n-1 (every lane of the tail is a clamped row) *)
Lemma xt_net_bytes_col : forall IN M c g IS irow n s o0 o1 o2 o3,
  xt_bytes IN = 1 -> 0 <= c < 4 -> xt_mon M c = true -> 0 <= s -> 0 <= n -> s + n <= 4 ->
  (forall j, 0 <= j < n -> (match s + j with 0 => o0 | 1 => o1 | 2 => o2 | _ => o3 end) = 32 * g + (irow + j) * IS) ->
  forall X3, (s + n <= 3 \/ X3 = x86_mm256_maskload_pd_b M IN o3) -> Zlength X3 = 8 ->
  forall m, 0 <= m < 8 * n ->
    xb (xt_net (x86_mm256_maskload_pd_b M IN o0) (x86_mm256_maskload_pd_b M IN o1) (x86_mm256_maskload_pd_b M IN o2) X3 c) (8 * s + m)
    = Znth ((irow + m / 8) * IS + 8 * (4 * g + c) + m mod 8) IN 0.
Proof.
  intros IN M c g IS irow n s o0 o1 o2 o3 Hb Hc Hm Hs Hn Hsn Ho X3 HX3 LX3 m Hm'.
  assert (Hk : 0 <= m / 8 < n) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  pose proof (Z.mod_pos_bound m 8 ltac:(lia)) as Hr.
  assert (Hidx : 8 * s + m = 8 * (s + m / 8) + m mod 8) by (pose proof (Z.div_mod m 8 ltac:(lia)); lia).
  assert (Hlane : 0 <= s + m / 8 < 4) by lia.
  rewrite Hidx. rewrite xt_net_xb by (try rewrite ?Zlength_maskload; try assumption; lia).
  replace (8 * (s + m / 8) + m mod 8) with (8 * (s + m / 8) + m mod 8) by ring.
  assert (Hdiv : (8 * (s + m / 8) + m mod 8) / 8 = s + m / 8) by (replace (8 * (s + m / 8) + m mod 8) with (m mod 8 + (s + m / 8) * 8) by ring; rewrite Z.div_add by lia; rewrite (Z.div_small (m mod 8) 8) by lia; lia).
  assert (Hmod : (8 * (s + m / 8) + m mod 8) mod 8 = m mod 8) by (replace (8 * (s + m / 8) + m mod 8) with (m mod 8 + (s + m / 8) * 8) by ring; rewrite Z.mod_add by lia; apply Z.mod_small; lia).
  rewrite Hdiv, Hmod.
  specialize (Ho (m / 8) Hk).
  assert (HL : forall l, 0 <= l < 4 -> (l <= 2 \/ X3 = x86_mm256_maskload_pd_b M IN o3) ->
            xb (match l with 0 => x86_mm256_maskload_pd_b M IN o0 | 1 => x86_mm256_maskload_pd_b M IN o1 | 2 => x86_mm256_maskload_pd_b M IN o2 | _ => X3 end) (8 * c + m mod 8)
            = Znth ((match l with 0 => o0 | 1 => o1 | 2 => o2 | _ => o3 end) + 8 * c + m mod 8) IN 0).
  { intros l Hl Hx. assert (l = 0 \/ l = 1 \/ l = 2 \/ l = 3) as [-> | [-> | [-> | ->]]] by lia; try (apply maskload_xb; try assumption; lia).
    destruct Hx as [Hx | Hx]; [lia |]. rewrite Hx. apply maskload_xb; try assumption; lia. }
  rewrite (HL (s + m / 8) ltac:(lia) ltac:(destruct HX3 as [H | H]; [left; lia | right; exact H])).
  rewrite Ho. f_equal. ring.
Qed.

(* whole 32-byte store of the 4-row loop *)
Lemma xt_store32_col : forall IN M c g IS irow o0 o1 o2 o3,
  xt_bytes IN = 1 -> 0 <= c < 4 -> xt_mon M c = true ->
  o0 = 32 * g + (irow + 0) * IS -> o1 = 32 * g + (irow + 1) * IS -> o2 = 32 * g + (irow + 2) * IS -> o3 = 32 * g + (irow + 3) * IS ->
  x86_store_bytes_u (xt_net (x86_mm256_maskload_pd_b M IN o0) (x86_mm256_maskload_pd_b M IN o1) (x86_mm256_maskload_pd_b M IN o2) (x86_mm256_maskload_pd_b M IN o3) c) 32
  = xt_col8 IN IS (4 * g + c) irow 4.
Proof.
  intros IN M c g IS irow o0 o1 o2 o3 Hb Hc Hm H0 H1 H2 H3.
  apply xt_gen_ext.
  - rewrite Zlength_x86_store_bytes_u by lia. rewrite Zlength_xt_col8 by lia. reflexivity.
  - intros k Hk. rewrite Zlength_x86_store_bytes_u in Hk by lia.
    rewrite x86_store_bytes_u_Znth by lia. unfold xt_col8. rewrite Znth_xt_gen by lia.
    replace k with (8 * 0 + k) at 1 by lia.
    apply (xt_net_bytes_col IN M c g IS irow 4 0 o0 o1 o2 o3 Hb Hc Hm ltac:(lia) ltac:(lia) ltac:(lia)).
    + intros j Hj. assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 3) as [-> | [-> | [-> | ->]]] by lia; cbn; assumption.
    + right. reflexivity.
    + apply Zlength_maskload.
    + lia.
Qed.

(* a store of the low half register after (b = 1: the extractf128 of the upper half) the (bh & 2) block: n <= 2 rows, lanes 2b .. 2b+n-1 *)
Lemma xt_store_lo_col : forall IN M c g IS irow n b o0 o1 o2 X3,
  xt_bytes IN = 1 -> 0 <= c < 4 -> xt_mon M c = true -> (b = 0 \/ b = 1) -> 0 <= n <= 2 -> 2 * b + n <= 3 -> Zlength X3 = 8 ->
  (forall j, 0 <= j < n -> (match 2 * b + j with 0 => o0 | 1 => o1 | _ => o2 end) = 32 * g + (irow + j) * IS) ->
  x86_store_bytes_u (xt_lo (xt_net (x86_mm256_maskload_pd_b M IN o0) (x86_mm256_maskload_pd_b M IN o1) (x86_mm256_maskload_pd_b M IN o2) X3 c) b) (8 * n)
  = xt_col8 IN IS (4 * g + c) irow n.
Proof.
  intros IN M c g IS irow n b o0 o1 o2 X3 Hb Hc Hm Hbb Hn Hbn HX Ho.
  assert (HN : Zlength (xt_net (x86_mm256_maskload_pd_b M IN o0) (x86_mm256_maskload_pd_b M IN o1) (x86_mm256_maskload_pd_b M IN o2) X3 c) = 8).
  { unfold xt_net. destruct (c =? 0); [| destruct (c =? 1); [| destruct (c =? 2)]];
    unfold x86_mm256_insertf128_pd, x86_mm256_permute2f128_pd; apply Zlength_agen; lia. }
  apply xt_gen_ext.
  - rewrite Zlength_x86_store_bytes_u by lia. rewrite Zlength_xt_col8 by lia. reflexivity.
  - intros k Hk. rewrite Zlength_x86_store_bytes_u in Hk by lia.
    rewrite x86_store_bytes_u_Znth by lia. unfold xt_col8. rewrite Znth_xt_gen by lia.
    rewrite xt_lo_xb by (try assumption; lia).
    replace (16 * b + k) with (8 * (2 * b) + k) by ring.
    apply (xt_net_bytes_col IN M c g IS irow n (2 * b) o0 o1 o2 o2 Hb Hc Hm ltac:(lia) ltac:(lia) ltac:(lia)).
    + intros j Hj. specialize (Ho j Hj). destruct Hbb as [Hb0 | Hb1].
      * subst b. assert (j = 0 \/ j = 1) as [-> | ->] by lia; cbn in *; exact Ho.
      * subst b. assert (j = 0) as -> by lia; cbn in *; exact Ho.
    + left. lia.
    + assumption.
    + lia.
Qed.
