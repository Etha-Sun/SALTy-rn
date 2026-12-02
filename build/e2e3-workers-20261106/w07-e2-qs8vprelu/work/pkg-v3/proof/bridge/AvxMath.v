(* Block and tail facts for the AVX2 verification conditions: the stores of a computed block equal the reference
   prelu_list on that block; the partial stores of the tail are a prefix of the same eight bytes. *)
From compcert.lib Require Coqlib.
From Coq Require Import ZArith List Lia Reals Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From PreluSpec Require Import AvxChar PreluCore PreluSpec PreluChain PreluX86 AvxVC.
From X86Contracts Require Import X86Lanes X86Lists.
Import ListNotations.
Local Open Scope Z_scope.

Lemma magic_Q : fp32_of_real (Rdefinitions.Q2R {| QArith_base.Qnum := 125829120; QArith_base.Qden := 10 |}) = magic.
Proof.
  rewrite <- magic_real. f_equal.
Qed.

Lemma blk_core : forall zpa zpb zpo pm nm mn mx A8 B8 VA VB VO,
  Zlength A8 = 8 -> Zlength B8 = 8 ->
  (forall j, 0 <= j < 8 -> xs (Znth j VA 0) = Znth j A8 0) ->
  (forall j, 0 <= j < 8 -> xs (Znth j VB 0) = Znth j B8 0) ->
  VO = x_pipe zpa zpb zpo pm nm (Z_to_fp32 (mn - zpo)) (Z_to_fp32 (mx - zpo))
         (fp32_of_real (Rdefinitions.Q2R {| QArith_base.Qnum := 125829120; QArith_base.Qden := 10 |})) VA VB ->
  Zlength VO = 8 /\ x86_storeu_si64_list (x_final VO) = prelu_list zpa zpb zpo pm nm mn mx A8 B8.
Proof.
  intros zpa zpb zpo pm nm mn mx A8 B8 VA VB VO HA HB HVA HVB HO. subst VO. split.
  - apply Zlength_x_pipe.
  - unfold x_final. unfold Z_to_fp32. rewrite magic_Q.
    exact (block_prelu zpa zpb zpo pm nm mn mx VA VB A8 B8 HA HB HVA HVB).
Qed.

Lemma blk64k : forall zpa zpb zpo pm nm mn mx A B lo hi VA VB VO,
  int8_list A -> int8_list B -> 0 <= lo -> hi = lo + 8 -> hi <= Zlength A -> hi <= Zlength B ->
  VA = x86_cvtepi8_epi32_list (x86_loadu_si64_list (sublist lo hi A)) ->
  VB = x86_cvtepi8_epi32_list (x86_loadu_si64_list (sublist lo hi B)) ->
  VO = x_pipe zpa zpb zpo pm nm (Z_to_fp32 (mn - zpo)) (Z_to_fp32 (mx - zpo))
         (fp32_of_real (Rdefinitions.Q2R {| QArith_base.Qnum := 125829120; QArith_base.Qden := 10 |})) VA VB ->
  Zlength VO = 8 /\ x86_storeu_si64_list (x_final VO) = prelu_list zpa zpb zpo pm nm mn mx (sublist lo hi A) (sublist lo hi B).
Proof.
  intros zpa zpb zpo pm nm mn mx A B lo hi VA VB VO IA IB Hlo Hhi HlA HlB EA EB EO.
  apply blk_core with (VA := VA) (VB := VB); auto.
  - rewrite Zlength_sublist; lia.
  - rewrite Zlength_sublist; lia.
  - intros j Hj. rewrite EA. apply xs_cvt_load64; [lia | apply int8_list_sublist; assumption | rewrite Zlength_sublist; lia].
  - intros j Hj. rewrite EB. apply xs_cvt_load64; [lia | apply int8_list_sublist; assumption | rewrite Zlength_sublist; lia].
Qed.

Lemma blk128k : forall zpa zpb zpo pm nm mn mx A B lo hi VA VB VO,
  int8_list A -> int8_list B -> 0 <= lo -> hi = lo + 16 -> hi <= Zlength A -> hi <= Zlength B ->
  VA = x86_cvtepi8_epi32_list (x86_loadu_si128_list (sublist lo hi A)) ->
  VB = x86_cvtepi8_epi32_list (x86_loadu_si128_list (sublist lo hi B)) ->
  VO = x_pipe zpa zpb zpo pm nm (Z_to_fp32 (mn - zpo)) (Z_to_fp32 (mx - zpo))
         (fp32_of_real (Rdefinitions.Q2R {| QArith_base.Qnum := 125829120; QArith_base.Qden := 10 |})) VA VB ->
  Zlength VO = 8 /\ x86_storeu_si64_list (x_final VO) = prelu_list zpa zpb zpo pm nm mn mx (sublist lo (lo + 8) A) (sublist lo (lo + 8) B).
Proof.
  intros zpa zpb zpo pm nm mn mx A B lo hi VA VB VO IA IB Hlo Hhi HlA HlB EA EB EO.
  apply blk_core with (VA := VA) (VB := VB); auto.
  - rewrite Zlength_sublist; lia.
  - rewrite Zlength_sublist; lia.
  - intros j Hj. rewrite EA. rewrite xs_cvt_load128; [ | lia | apply int8_list_sublist; assumption | rewrite Zlength_sublist; lia].
    rewrite !Znth_sublist by lia. reflexivity.
  - intros j Hj. rewrite EB. rewrite xs_cvt_load128; [ | lia | apply int8_list_sublist; assumption | rewrite Zlength_sublist; lia].
    rewrite !Znth_sublist by lia. reflexivity.
Qed.

(* ---- the partial stores of the tail ---- *)
Lemma rl_range : forall V i, -128 <= rlane V i <= 127.
Proof. intros. unfold rlane. apply sat8_range. Qed.

Lemma signed_last8 : forall r, -128 <= r <= 127 -> signed_last_nbits (r mod 256) 8 = r.
Proof.
  intros r H. unfold signed_last_nbits. change (2 ^ 8) with 256. change (2 ^ (8 - 1)) with 128.
  destruct (Z_le_dec 0 r) as [P | P].
  - assert (R : r mod 256 = r) by (apply Z.mod_small; lia).
    rewrite R, Z.mod_small by lia. destruct (compcert.lib.Coqlib.zlt r 128); lia.
  - assert (R : r mod 256 = r + 256) by (symmetry; apply Z.mod_unique_pos with (-1); lia).
    rewrite R, Z.mod_small by lia. destruct (compcert.lib.Coqlib.zlt (r + 256) 128); lia.
Qed.

Section tail.
Variable V : list Z.
Let r0 := rlane V 0. Let r1 := rlane V 1. Let r2 := rlane V 2. Let r3 := rlane V 3.
Let r4 := rlane V 4. Let r5 := rlane V 5. Let r6 := rlane V 6. Let r7 := rlane V 7.

Lemma tl_w0 : xs (Znth 0 (x_final V) 0) = x86_le32 r0 r1 r2 r3.
Proof. apply xfinal_w0. Qed.

Lemma tl_w1 : xs (Znth 1 (x_final V) 0) = x86_le32 r4 r5 r6 r7.
Proof. apply xfinal_w1. Qed.

Lemma tl_sh_w0 : xs (Znth 0 (x86_srli_epi64_list (x_final V) 32) 0) = x86_le32 r4 r5 r6 r7.
Proof. rewrite srli64_32_w0. apply tl_w1. Qed.

Ltac rg := first [ apply rl_range | lia ].

Lemma tl_st32 : x86_storeu_si32_list (x_final V) = [r0; r1; r2; r3].
Proof. apply st32_bytes; [rg | rg | rg | rg | apply tl_w0]. Qed.

Lemma tl_st16 : x86_storeu_si16_list (x_final V) = [r0; r1].
Proof. apply (st16_bytes _ r0 r1 r2 r3); [rg | rg | rg | rg | apply tl_w0]. Qed.

Lemma tl_ext0 : x86_extract_epi8_val (x_final V) 0 = r0 mod 256.
Proof. apply (extract0_le32 _ r0 r1 r2 r3); [rg | rg | rg | rg | apply tl_w0]. Qed.

Lemma tl_st16_sh : x86_storeu_si16_list (x86_srli_epi64_list (x_final V) 32) = [r4; r5].
Proof. apply (st16_bytes _ r4 r5 r6 r7); [rg | rg | rg | rg | apply tl_sh_w0]. Qed.

Lemma tl_ext_sh : x86_extract_epi8_val (x86_srli_epi64_list (x_final V) 32) 0 = r4 mod 256.
Proof. apply (extract0_le32 _ r4 r5 r6 r7); [rg | rg | rg | rg | apply tl_sh_w0]. Qed.

Lemma tl_ext_s16 : x86_extract_epi8_val (x86_srli_epi32_list (x_final V) 16) 0 = r2 mod 256.
Proof.
  apply (extract0_le32 _ r2 r3 0 0); [rg | rg | lia | lia | ].
  apply (srli32_16_w0 _ r0 r1 r2 r3); [rg | rg | rg | rg | apply tl_w0].
Qed.

Lemma tl_ext_sh_s16 : x86_extract_epi8_val (x86_srli_epi32_list (x86_srli_epi64_list (x_final V) 32) 16) 0 = r6 mod 256.
Proof.
  apply (extract0_le32 _ r6 r7 0 0); [rg | rg | lia | lia | ].
  apply (srli32_16_w0 _ r4 r5 r6 r7); [rg | rg | rg | rg | apply tl_sh_w0].
Qed.
End tail.

Section tailsum.
Variable V : list Z.
Let L8 := [rlane V 0; rlane V 1; rlane V 2; rlane V 3; rlane V 4; rlane V 5; rlane V 6; rlane V 7].

Lemma tail8 : Zlength V = 8 -> x86_storeu_si64_list (x_final V) = L8.
Proof. intro H. apply st64_bytes. exact H. Qed.

Lemma tail1 : forall rv, rv = x86_extract_epi8_val (x_final V) 0 ->
  [signed_last_nbits rv 8] = sublist 0 1 L8.
Proof. intros rv E. rewrite E, tl_ext0, signed_last8 by apply rl_range. reflexivity. Qed.

Lemma tail2 : x86_storeu_si16_list (x_final V) = sublist 0 2 L8.
Proof. rewrite tl_st16. reflexivity. Qed.

Lemma tail3 : forall rv, rv = x86_extract_epi8_val (x86_srli_epi32_list (x_final V) 16) 0 ->
  x86_storeu_si16_list (x_final V) ++ [signed_last_nbits rv 8] = sublist 0 3 L8.
Proof. intros rv E. rewrite E, tl_ext_s16, signed_last8 by apply rl_range. rewrite tl_st16. reflexivity. Qed.

Lemma tail4 : x86_storeu_si32_list (x_final V) = sublist 0 4 L8.
Proof. rewrite tl_st32. reflexivity. Qed.

Lemma tail5 : forall rv, rv = x86_extract_epi8_val (x86_srli_epi64_list (x_final V) 32) 0 ->
  x86_storeu_si32_list (x_final V) ++ [signed_last_nbits rv 8] = sublist 0 5 L8.
Proof. intros rv E. rewrite E, tl_ext_sh, signed_last8 by apply rl_range. rewrite tl_st32. reflexivity. Qed.

Lemma tail6 : x86_storeu_si32_list (x_final V) ++ x86_storeu_si16_list (x86_srli_epi64_list (x_final V) 32) = sublist 0 6 L8.
Proof. rewrite tl_st32, tl_st16_sh. reflexivity. Qed.

Lemma tail7 : forall rv, rv = x86_extract_epi8_val (x86_srli_epi32_list (x86_srli_epi64_list (x_final V) 32) 16) 0 ->
  (x86_storeu_si32_list (x_final V) ++ x86_storeu_si16_list (x86_srli_epi64_list (x_final V) 32)) ++ [signed_last_nbits rv 8] = sublist 0 7 L8.
Proof.
  intros rv E. rewrite E, tl_ext_sh_s16, signed_last8 by apply rl_range.
  rewrite tl_st32, tl_st16_sh. reflexivity.
Qed.
End tailsum.

(* ---- list algebra of the output prefix ---- *)
Lemma sublist_nil_z : forall (X : list Z) lo hi, hi <= lo -> sublist lo hi X = nil.
Proof.
  intros X lo hi H. unfold sublist. apply skipn_all2. rewrite length_firstn. lia.
Qed.

Lemma prelu_list_app : forall zpa zpb zpo pm nm mn mx A1 A2 B1 B2,
  Zlength A1 = Zlength B1 ->
  prelu_list zpa zpb zpo pm nm mn mx (A1 ++ A2) (B1 ++ B2) =
  prelu_list zpa zpb zpo pm nm mn mx A1 B1 ++ prelu_list zpa zpb zpo pm nm mn mx A2 B2.
Proof.
  intros zpa zpb zpo pm nm mn mx A1. induction A1 as [|a A1 IH]; intros A2 B1 B2 H.
  - destruct B1; [reflexivity | rewrite Zlength_nil, Zlength_cons in H; pose proof (Zlength_nonneg B1); lia].
  - destruct B1 as [|b B1]; [rewrite Zlength_nil, Zlength_cons in H; pose proof (Zlength_nonneg A1); lia|].
    rewrite !Zlength_cons in H. cbn [app prelu_list]. rewrite IH by lia. reflexivity.
Qed.

Lemma prelu_list_sub : forall zpa zpb zpo pm nm mn mx A B lo hi,
  0 <= lo <= hi -> hi <= Zlength A -> Zlength A = Zlength B ->
  prelu_list zpa zpb zpo pm nm mn mx (sublist lo hi A) (sublist lo hi B) = sublist lo hi (prelu_list zpa zpb zpo pm nm mn mx A B).
Proof.
  intros zpa zpb zpo pm nm mn mx A B lo hi Hlo Hhi HAB.
  pose proof (Zlength_prelu_list zpa zpb zpo pm nm mn mx A B HAB) as HL.
  assert (HSA : Zlength (sublist lo hi A) = hi - lo) by (apply Zlength_sublist; lia).
  assert (HSB : Zlength (sublist lo hi B) = hi - lo) by (apply Zlength_sublist; lia).
  assert (HSP : Zlength (sublist lo hi (prelu_list zpa zpb zpo pm nm mn mx A B)) = hi - lo) by (apply Zlength_sublist; lia).
  apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite Zlength_prelu_list by lia. lia.
  - intros j Hj. rewrite Zlength_prelu_list in Hj by lia.
    rewrite Znth_prelu_list by lia.
    rewrite !Znth_sublist by lia.
    rewrite Znth_prelu_list by lia.
    reflexivity.
Qed.

(* ---- assembling the output prefix ---- *)
Section assemble.
Variables zpa zpb zpo : Z. Variables pm nm : fp32. Variables mn mx : Z.
Variables A B W : list Z. Variable bp : Z.
Hypothesis HA : Zlength A = bp + 16.
Hypothesis HB : Zlength B = bp + 16.
Hypothesis HW : Zlength W = bp.
Let PL k := prelu_list zpa zpb zpo pm nm mn mx (sublist 0 k A) (sublist 0 k B).
Let PRE k := PL k ++ sublist k bp W.

Lemma PL_len : forall k, 0 <= k <= bp -> Zlength (PL k) = k.
Proof. intros k H. unfold PL. rewrite Zlength_prelu_list by (rewrite !Zlength_sublist by lia; lia). rewrite Zlength_sublist by lia. lia. Qed.

Lemma PL_ext : forall k n, 0 <= k -> 0 <= n -> k + n <= bp + 16 ->
  PL (k + n) = PL k ++ prelu_list zpa zpb zpo pm nm mn mx (sublist k (k + n) A) (sublist k (k + n) B).
Proof.
  intros k n Hk Hn Hkn. unfold PL.
  rewrite (sublist_split 0 (k + n) k A) by lia. rewrite (sublist_split 0 (k + n) k B) by lia.
  apply prelu_list_app. rewrite !Zlength_sublist by lia. lia.
Qed.

Lemma PRE_len : forall k, 0 <= k <= bp -> Zlength (PRE k) = bp.
Proof. intros k H. unfold PRE. rewrite Zlength_app, PL_len by lia. rewrite Zlength_sublist by lia. lia. Qed.

Lemma PRE_front : forall k o, 0 <= k <= bp -> o = k -> sublist 0 o (PRE k) = PL k.
Proof.
  intros k o H E. subst o. unfold PRE. rewrite sublist_split_app_l by (try rewrite PL_len; lia).
  apply sublist_self. rewrite PL_len by lia. reflexivity.
Qed.

Lemma PRE_back : forall k p hi, 0 <= k <= bp -> k <= p <= hi -> hi <= bp ->
  sublist p hi (PRE k) = sublist p hi W.
Proof.
  intros k p hi H1 H2 H3. unfold PRE. rewrite (sublist_split_app_r p hi k) by (try rewrite PL_len; lia).
  rewrite sublist_sublist_gen by lia. f_equal; lia.
Qed.

Lemma PRE_back2 : forall k p x y, 0 <= k <= bp -> k <= p -> 0 <= x <= y -> y + p <= bp ->
  sublist x y (sublist p bp (PRE k)) = sublist (p + x) (p + y) W.
Proof.
  intros k p x y H1 H2 H3 H4. pose proof (PRE_len k H1). rewrite sublist_sublist_gen by lia.
  apply PRE_back; lia.
Qed.

Lemma adv8 : forall S k o p a0, 0 <= k -> k + 8 <= bp ->
  S = prelu_list zpa zpb zpo pm nm mn mx (sublist k (k + 8) A) (sublist k (k + 8) B) ->
  o = k -> p = k + 8 -> a0 = k + 8 ->
  (sublist 0 o (PRE k) ++ S) ++ sublist p bp (PRE k) = PL a0 ++ sublist a0 bp W.
Proof.
  intros S k o p a0 Hk Hkb ES Eo Ep Ea. subst S p a0.
  rewrite PRE_front by lia. rewrite PRE_back by lia. rewrite PL_ext by lia. reflexivity.
Qed.

Lemma adv16 : forall S0 S1 k o p x y a0, 0 <= k -> k + 16 <= bp ->
  S0 = prelu_list zpa zpb zpo pm nm mn mx (sublist k (k + 8) A) (sublist k (k + 8) B) ->
  S1 = prelu_list zpa zpb zpo pm nm mn mx (sublist (k + 8) (k + 16) A) (sublist (k + 8) (k + 16) B) ->
  o = k -> p = k + 8 -> x = 8 -> y = bp - k - 8 -> a0 = k + 16 ->
  ((sublist 0 o (PRE k) ++ S0) ++ S1) ++ sublist x y (sublist p bp (PRE k)) = PL a0 ++ sublist a0 bp W.
Proof.
  intros S0 S1 k o p x y a0 Hk Hkb ES0 ES1 Eo Ep Ex Ey Ea. subst S0 S1 p x y a0 o.
  rewrite PRE_front by lia. rewrite PRE_back2 by lia.
  replace (k + 16) with ((k + 8) + 8) by lia. rewrite PL_ext by lia. rewrite PL_ext by lia.
  replace ((k + 8) + 8) with (k + 8 + 8) by lia. replace ((k + 8) + (bp - k - 8)) with bp by lia.
  rewrite <- !app_assoc. reflexivity.
Qed.

Lemma ret_gen : forall F k o t, 0 <= k -> 0 <= t -> k + t <= bp -> o = k ->
  F = prelu_list zpa zpb zpo pm nm mn mx (sublist k (k + t) A) (sublist k (k + t) B) ->
  sublist 0 o (PRE k) ++ F = PL (k + t).
Proof.
  intros F k o t Hk Ht Hkt Eo EF. subst F o. rewrite PRE_front by lia. rewrite PL_ext by lia. reflexivity.
Qed.
End assemble.

Lemma tail_to_pl : forall zpa zpb zpo pm nm mn mx A B k t Lp, 0 <= k -> 0 <= t <= 8 -> k + 8 <= Zlength A -> Zlength A = Zlength B ->
  Lp = prelu_list zpa zpb zpo pm nm mn mx (sublist k (k + 8) A) (sublist k (k + 8) B) ->
  sublist 0 t Lp = prelu_list zpa zpb zpo pm nm mn mx (sublist k (k + t) A) (sublist k (k + t) B).
Proof.
  intros zpa zpb zpo pm nm mn mx A B k t Lp Hk Ht HA HAB EL. subst Lp.
  rewrite <- prelu_list_sub by (rewrite ?Zlength_sublist; lia).
  rewrite !sublist_sublist_gen by lia. replace (k + 0) with k by lia. reflexivity.
Qed.

(* ---- block lemmas in the closed form that the kernel's cut states produce ---- *)
Definition x_pipe_k zpa zpb zpo pm nm mn mx VA VB :=
  x_pipe zpa zpb zpo pm nm (Z_to_fp32 (mn - zpo)) (Z_to_fp32 (mx - zpo))
    (fp32_of_real (Rdefinitions.Q2R {| QArith_base.Qnum := 125829120; QArith_base.Qden := 10 |})) VA VB.

Lemma blk64s : forall zpa zpb zpo pm nm mn mx A B lo,
  int8_list A -> int8_list B -> 0 <= lo -> lo + 8 <= Zlength A -> lo + 8 <= Zlength B ->
  x86_storeu_si64_list (x_final (x_pipe_k zpa zpb zpo pm nm mn mx
    (x86_cvtepi8_epi32_list (x86_loadu_si64_list (sublist lo (lo + 8) A)))
    (x86_cvtepi8_epi32_list (x86_loadu_si64_list (sublist lo (lo + 8) B)))))
  = prelu_list zpa zpb zpo pm nm mn mx (sublist lo (lo + 8) A) (sublist lo (lo + 8) B).
Proof.
  intros. unfold x_pipe_k.
  exact (proj2 (blk64k zpa zpb zpo pm nm mn mx A B lo (lo + 8) _ _ _ ltac:(assumption) ltac:(assumption) ltac:(assumption) eq_refl ltac:(assumption) ltac:(assumption) eq_refl eq_refl eq_refl)).
Qed.

Lemma blk64v : forall zpa zpb zpo pm nm mn mx A B lo c a b VO,
  int8_list A -> int8_list B -> 0 <= lo -> lo + 8 <= Zlength A -> lo + 8 <= Zlength B ->
  c = lo + 8 -> a = lo -> b = lo + 8 ->
  VO = x_pipe_k zpa zpb zpo pm nm mn mx
    (x86_cvtepi8_epi32_list (x86_loadu_si64_list (sublist a b A)))
    (x86_cvtepi8_epi32_list (x86_loadu_si64_list (sublist a b B))) ->
  x86_storeu_si64_list (x_final VO)
  = prelu_list zpa zpb zpo pm nm mn mx (sublist lo c A) (sublist lo c B).
Proof.
  intros zpa zpb zpo pm nm mn mx A B lo c a b VO HA HB Hlo HlA HlB Hc Ha Hb EV.
  subst c a b VO. apply blk64s; assumption.
Qed.

Lemma blk128s : forall zpa zpb zpo pm nm mn mx A B lo,
  int8_list A -> int8_list B -> 0 <= lo -> lo + 16 <= Zlength A -> lo + 16 <= Zlength B ->
  x86_storeu_si64_list (x_final (x_pipe_k zpa zpb zpo pm nm mn mx
    (x86_cvtepi8_epi32_list (x86_loadu_si128_list (sublist lo (lo + 16) A)))
    (x86_cvtepi8_epi32_list (x86_loadu_si128_list (sublist lo (lo + 16) B)))))
  = prelu_list zpa zpb zpo pm nm mn mx (sublist lo (lo + 8) A) (sublist lo (lo + 8) B).
Proof.
  intros. unfold x_pipe_k.
  exact (proj2 (blk128k zpa zpb zpo pm nm mn mx A B lo (lo + 16) _ _ _ ltac:(assumption) ltac:(assumption) ltac:(assumption) eq_refl ltac:(assumption) ltac:(assumption) eq_refl eq_refl eq_refl)).
Qed.

(* ---- return-path lemmas: tail bytes = prelu of the first t lanes ---- *)
Lemma tail_pl : forall zpa zpb zpo pm nm mn mx A B k VO t,
  int8_list A -> int8_list B -> 0 <= k -> k + 16 <= Zlength A -> Zlength A = Zlength B -> 0 <= t <= 8 ->
  VO = x_pipe_k zpa zpb zpo pm nm mn mx
         (x86_cvtepi8_epi32_list (x86_loadu_si128_list (sublist (k + 0) (k + 16) A)))
         (x86_cvtepi8_epi32_list (x86_loadu_si128_list (sublist (k + 0) (k + 16) B))) ->
  sublist 0 t [rlane VO 0; rlane VO 1; rlane VO 2; rlane VO 3; rlane VO 4; rlane VO 5; rlane VO 6; rlane VO 7]
  = prelu_list zpa zpb zpo pm nm mn mx (sublist k (k + t) A) (sublist k (k + t) B).
Proof.
  intros zpa zpb zpo pm nm mn mx A B k VO t HA HB Hk HkA HAB Ht EV.
  replace (k + 0) with k in EV by lia.
  assert (HL : Zlength VO = 8) by (rewrite EV; unfold x_pipe_k; apply Zlength_x_pipe).
  assert (H64 := blk128s zpa zpb zpo pm nm mn mx A B k HA HB ltac:(lia) ltac:(lia) ltac:(lia)).
  rewrite <- EV in H64.
  rewrite (tail8 VO HL) in H64.
  refine (tail_to_pl zpa zpb zpo pm nm mn mx A B k t _ Hk Ht ltac:(lia) HAB H64).
Qed.

Section retK.
Variables zpa zpb zpo : Z. Variables pm nm : fp32. Variables mn mx : Z.
Variables A B : list Z. Variable k : Z. Variable VO : list Z.
Hypothesis HAi : int8_list A.
Hypothesis HBi : int8_list B.
Hypothesis Hk : 0 <= k.
Hypothesis HkA : k + 16 <= Zlength A.
Hypothesis HAB : Zlength A = Zlength B.
Hypothesis EV : VO = x_pipe_k zpa zpb zpo pm nm mn mx
         (x86_cvtepi8_epi32_list (x86_loadu_si128_list (sublist (k + 0) (k + 16) A)))
         (x86_cvtepi8_epi32_list (x86_loadu_si128_list (sublist (k + 0) (k + 16) B))).
Let PLt t := prelu_list zpa zpb zpo pm nm mn mx (sublist k (k + t) A) (sublist k (k + t) B).
Let TP := tail_pl zpa zpb zpo pm nm mn mx A B k VO.

Lemma ret1 : forall rv, rv = x86_extract_epi8_val (x_final VO) 0 ->
  [signed_last_nbits rv 8] = PLt 1.
Proof. intros rv E. rewrite (tail1 VO rv E). apply TP; auto; lia. Qed.

Lemma ret2 : x86_storeu_si16_list (x_final VO) = PLt 2.
Proof. rewrite tail2. apply TP; auto; lia. Qed.

Lemma ret3 : forall rv, rv = x86_extract_epi8_val (x86_srli_epi32_list (x_final VO) 16) 0 ->
  x86_storeu_si16_list (x_final VO) ++ [signed_last_nbits rv 8] = PLt 3.
Proof. intros rv E. rewrite (tail3 VO rv E). apply TP; auto; lia. Qed.

Lemma ret4 : x86_storeu_si32_list (x_final VO) = PLt 4.
Proof. rewrite tail4. apply TP; auto; lia. Qed.

Lemma ret5 : forall rv, rv = x86_extract_epi8_val (x86_srli_epi64_list (x_final VO) 32) 0 ->
  x86_storeu_si32_list (x_final VO) ++ [signed_last_nbits rv 8] = PLt 5.
Proof. intros rv E. rewrite (tail5 VO rv E). apply TP; auto; lia. Qed.

Lemma ret6 : x86_storeu_si32_list (x_final VO) ++ x86_storeu_si16_list (x86_srli_epi64_list (x_final VO) 32) = PLt 6.
Proof. rewrite tail6. apply TP; auto; lia. Qed.

Lemma ret7 : forall rv, rv = x86_extract_epi8_val (x86_srli_epi32_list (x86_srli_epi64_list (x_final VO) 32) 16) 0 ->
  x86_storeu_si32_list (x_final VO) ++ (x86_storeu_si16_list (x86_srli_epi64_list (x_final VO) 32) ++ [signed_last_nbits rv 8]) = PLt 7.
Proof. intros rv E. rewrite app_assoc. rewrite (tail7 VO rv E). apply TP; auto; lia. Qed.
End retK.

Lemma ret_gen_bp : forall zpa zpb zpo pm nm mn mx A B W bp F k o t,
  Zlength A = bp + 16 -> Zlength B = bp + 16 -> Zlength W = bp ->
  0 <= k -> 0 <= t -> k + t = bp -> o = k ->
  F = prelu_list zpa zpb zpo pm nm mn mx (sublist k (k + t) A) (sublist k (k + t) B) ->
  sublist 0 o (prelu_list zpa zpb zpo pm nm mn mx (sublist 0 k A) (sublist 0 k B) ++ sublist k bp W) ++ F
  = prelu_list zpa zpb zpo pm nm mn mx (sublist 0 bp A) (sublist 0 bp B).
Proof.
  intros zpa zpb zpo pm nm mn mx A B W bp F k o t HA HB HW Hk Ht Hkt Eo EF.
  pose proof (ret_gen zpa zpb zpo pm nm mn mx A B W bp HA HB F k o t Hk Ht ltac:(lia) Eo EF) as R.
  rewrite Hkt in R. exact R.
Qed.

