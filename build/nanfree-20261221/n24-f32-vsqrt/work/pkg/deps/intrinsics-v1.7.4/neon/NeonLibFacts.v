(* NeonLibFacts.v -- readable statements of the C-level relations, and lemmas connecting the library to FloatLib. No axiom. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
Import ListNotations.
Local Open Scope Z_scope.

Lemma leqb_iff : forall x y, leqb x y = true <-> x = y.
Proof.
  intros x y. unfold leqb. destruct (ListLib.list_eq_dec Z.eq_dec x y) as [H|H]; split; intro K.
  - exact H.
  - reflexivity.
  - discriminate K.
  - exfalso. apply H. exact K.
Qed.

Lemma forall_lanes_iff : forall n p, forall_lanes n p = true <-> forall j, 0 <= j < n -> p j = true.
Proof.
  intros n p. unfold forall_lanes. rewrite forallb_forall. split.
  - intros H j Hj. apply H. apply in_map_iff. exists (Z.to_nat j). split; [lia|]. apply in_seq. lia.
  - intros H x Hx. apply in_map_iff in Hx. destruct Hx as [k [E Hk]]. apply in_seq in Hk. subst x. apply H. lia.
Qed.

(* the readable form of the C-level relations *)
Lemma n_vmulq_f32_rel_iff : forall X Y R, n_vmulq_f32_rel X Y R <-> (R = n_vmulq_f32 X Y \/ R = n_vmulq_f32 Y X).
Proof.
  intros. unfold n_vmulq_f32_rel, relb_comm. rewrite orb_true_iff, leqb_iff, leqb_iff. tauto.
Qed.
Lemma n_vaddq_f32_rel_iff : forall X Y R, n_vaddq_f32_rel X Y R <-> (R = n_vaddq_f32 X Y \/ R = n_vaddq_f32 Y X).
Proof.
  intros. unfold n_vaddq_f32_rel, relb_comm. rewrite orb_true_iff, leqb_iff, leqb_iff. tauto.
Qed.
Lemma n_vfmaq_f32_rel_iff : forall A X Y R, n_vfmaq_f32_rel A X Y R <->
  (Zlength R = 4 /\ forall j, 0 <= j < 4 -> lane j R = nl_fma (lane j A) (lane j X) (lane j Y) \/ lane j R = nl_fma (lane j A) (lane j Y) (lane j X)).
Proof.
  intros. unfold n_vfmaq_f32_rel, relb_fma, nl_fmla, nl_fma_sw. rewrite andb_true_iff, forall_lanes_iff, Z.eqb_eq. split.
  - intros [H1 H2]. split; auto. intros j Hj. specialize (H2 j Hj). rewrite orb_true_iff, Z.eqb_eq, Z.eqb_eq in H2. exact H2.
  - intros [H1 H2]. split; auto. intros j Hj. specialize (H2 j Hj). rewrite orb_true_iff, Z.eqb_eq, Z.eqb_eq. exact H2.
Qed.
Lemma n_vfmsq_f32_rel_iff : forall A X Y R, n_vfmsq_f32_rel A X Y R <->
  (Zlength R = 4 /\ forall j, 0 <= j < 4 ->
     let a := lane j A in let x := lane j X in let y := lane j Y in let r := lane j R in
     r = nl_fma a (nl_fneg x) y \/ r = nl_fma a y (nl_fneg x) \/ r = nl_fma a (nl_fneg y) x \/ r = nl_fma a x (nl_fneg y)).
Proof.
  intros. unfold n_vfmsq_f32_rel, relb_fms. rewrite andb_true_iff, forall_lanes_iff, Z.eqb_eq. split.
  - intros [H1 H2]. split; auto. intros j Hj. specialize (H2 j Hj). simpl in H2 |- *.
    rewrite !orb_true_iff, !Z.eqb_eq in H2. tauto.
  - intros [H1 H2]. split; auto. intros j Hj. specialize (H2 j Hj). simpl in H2 |- *.
    rewrite !orb_true_iff, !Z.eqb_eq. tauto.
Qed.

(* The hardware lane functions agree with FloatLib's IEEE arithmetic whenever no NaN is involved (inputs or result);
   the NaN behaviour (payload, sign, quietening) is the library's and is NOT FloatLib's single canonical NaN. *)
Lemma issnan_nonnan : forall b, isnan b = false -> issnan b = false.
Proof. intros b H. unfold issnan. rewrite H. reflexivity. Qed.

Lemma nl_fbin_nonnan : forall f x y, isnan x = false -> isnan y = false ->
  isnan (bits32 (f (of32 x) (of32 y))) = false -> nl_fbin f x y = bits32 (f (of32 x) (of32 y)).
Proof.
  intros f x y Hx Hy Hr. unfold nl_fbin, nl_procnan. rewrite (issnan_nonnan x Hx), (issnan_nonnan y Hy), Hx, Hy. simpl. rewrite Hr. reflexivity.
Qed.
Corollary nl_fmul_nonnan : forall x y, isnan x = false -> isnan y = false ->
  isnan (bits32 (fp32_mul (of32 x) (of32 y))) = false -> nl_fmul x y = bits32 (fp32_mul (of32 x) (of32 y)).
Proof. intros. apply nl_fbin_nonnan; assumption. Qed.
Corollary nl_fadd_nonnan : forall x y, isnan x = false -> isnan y = false ->
  isnan (bits32 (fp32_add (of32 x) (of32 y))) = false -> nl_fadd x y = bits32 (fp32_add (of32 x) (of32 y)).
Proof. intros. apply nl_fbin_nonnan; assumption. Qed.

(* a NaN first operand is propagated (quietened); the result is never QCP's canonical 0x7F800001 unless an input already is that value *)
Lemma nl_fmul_nan_l : forall x y, isnan x = true -> nl_fmul x y = if issnan x then quiet x else if issnan y then quiet y else x.
Proof.
  intros x y H. unfold nl_fmul, nl_fbin, nl_procnan.
  destruct (issnan x) eqn:Ex; [reflexivity|]. destruct (issnan y) eqn:Ey; [reflexivity|]. rewrite H. reflexivity.
Qed.

(* ------------------------------------------------------------------------------------------------------------ *)
(* regbits / regsplit: lane j of the split is the j-th element; the same-width reinterpret is the identity          *)
(* ------------------------------------------------------------------------------------------------------------ *)
Lemma Znth_cons_pos : forall (x : Z) (r : list Z) j, 0 < j -> Znth j (x :: r) 0 = Znth (j - 1) r 0.
Proof.
  intros x r j Hj. unfold Znth. replace (Z.to_nat j) with (S (Z.to_nat (j - 1))) by lia. reflexivity.
Qed.

Lemma regbits_lane : forall w L j, 0 < w -> Forall (fun x => 0 <= x < 2 ^ w) L -> 0 <= j < Zlength L ->
  Znth j L 0 = (regbits w L / 2 ^ (w * j)) mod 2 ^ w.
Proof.
  intros w L. induction L as [|x r IH]; intros j Hw HF Hj.
  - rewrite Zlength_nil in Hj. lia.
  - inversion HF as [|x' r' Hx HFr]; subst. rewrite Zlength_cons in Hj. simpl regbits.
    assert (Hp : 0 < 2 ^ w) by (apply Z.pow_pos_nonneg; lia).
    destruct (Z.eq_dec j 0) as [E|E].
    + subst j. rewrite Z.mul_0_r, Z.pow_0_r, Z.div_1_r. unfold Znth. simpl.
      replace (x + 2 ^ w * regbits w r) with (x + regbits w r * 2 ^ w) by ring.
      rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. reflexivity.
    + rewrite Znth_cons_pos by lia.
      assert (Hrl : 0 <= j - 1 < Zlength r) by lia.
      rewrite (IH (j - 1) Hw HFr Hrl).
      replace (w * j) with (w + w * (j - 1)) by ring. rewrite Z.pow_add_r by nia.
      rewrite <- Z.div_div by (try apply Z.pow_pos_nonneg; nia).
      replace ((x + 2 ^ w * regbits w r) / 2 ^ w) with (regbits w r).
      * reflexivity.
      * replace (x + 2 ^ w * regbits w r) with (x + regbits w r * 2 ^ w) by ring.
        rewrite Z.div_add by lia. rewrite (Z.div_small x) by lia. lia.
Qed.

Lemma regsplit_regbits : forall w L, 0 < w -> Forall (fun x => 0 <= x < 2 ^ w) L -> regsplit w (Zlength L) (regbits w L) = L.
Proof.
  intros w L Hw HF. unfold regsplit.
  apply (nth_ext _ _ 0 0).
  - unfold ngen. rewrite length_map, Zseq_length. rewrite Zlength_correct. lia.
  - intros n Hn. unfold ngen in Hn |- *. rewrite length_map, Zseq_length in Hn.
    set (f := fun j : Z => (regbits w L / 2 ^ (w * j)) mod 2 ^ w).
    assert (Hl : (n < length (map f (Zseq 0 (Z.to_nat (Zlength L)))))%nat) by (rewrite length_map, Zseq_length; exact Hn).
    rewrite (nth_indep _ 0 (f 0) Hl). rewrite (map_nth f (Zseq 0 (Z.to_nat (Zlength L))) 0 n).
    rewrite Zseq_nth by lia.
    assert (Hj : 0 <= Z.of_nat n < Zlength L) by (rewrite Zlength_correct in *; lia).
    pose proof (regbits_lane w L (Z.of_nat n) Hw HF Hj) as H. unfold Znth in H. rewrite Nat2Z.id in H.
    rewrite H. subst f. simpl. replace (0 + Z.of_nat n) with (Z.of_nat n) by lia. reflexivity.
Qed.

Lemma regcast_same : forall w n L, 0 < w -> Zlength L = n -> Forall (fun x => 0 <= x < 2 ^ w) L -> regcast w w n L = L.
Proof. intros. unfold regcast. subst n. apply regsplit_regbits; assumption. Qed.

(* ------------------------------------------------------------------------------------------------------------ *)
(* bit operations on patterns in [0, 2^32): the facts the cross-checks use to relate Z.land / Z.lor / Z.testbit      *)
(* definitions of the packages to the div/mod definitions of the library                                              *)
(* ------------------------------------------------------------------------------------------------------------ *)
Lemma testbit_div : forall u n, 0 <= u -> 0 <= n -> Z.testbit u n = ((u / 2 ^ n) mod 2 =? 1).
Proof.
  intros u n Hu Hn. pose proof (Z.testbit_spec' u n) as H. 
  assert (Hp : 0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia).
  specialize (H ltac:(lia)). 
  pose proof (Z.mod_pos_bound (u / 2 ^ n) 2 ltac:(lia)) as Hb.
  destruct (Z.testbit u n); simpl in H.
  - symmetry. apply Z.eqb_eq. lia.
  - symmetry. apply Z.eqb_neq. lia.
Qed.

Lemma land_ones31 : forall u, 0 <= u -> Z.land u 2147483647 = u mod 2147483648.
Proof.
  intros u Hu. replace 2147483647 with (Z.ones 31) by reflexivity. rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma land_pow2_zero : forall u n, 0 <= n -> Z.testbit u n = false -> Z.land u (2 ^ n) = 0.
Proof.
  intros u n Hn H. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec n i) as [E|E].
  - subst. rewrite H. reflexivity.
  - rewrite andb_false_r. reflexivity.
Qed.

Lemma bit22_mod : forall u, 0 <= u -> (((u / 4194304) mod 2 =? 1) = false <-> u mod 8388608 < 4194304).
Proof.
  intros u Hu.
  pose proof (Z.div_mod u 4194304 ltac:(lia)) as D1.
  pose proof (Z.div_mod u 8388608 ltac:(lia)) as D2.
  pose proof (Z.div_mod (u / 4194304) 2 ltac:(lia)) as D3.
  pose proof (Z.mod_pos_bound u 4194304 ltac:(lia)) as B1.
  pose proof (Z.mod_pos_bound u 8388608 ltac:(lia)) as B2.
  pose proof (Z.mod_pos_bound (u / 4194304) 2 ltac:(lia)) as B3.
  assert (E : (u / 4194304) / 2 = u / 8388608) by (rewrite Z.div_div by lia; reflexivity).
  rewrite Z.eqb_neq. lia.
Qed.

(* setting bit 22 of a pattern: add 2^22 when the bit is clear, unchanged when it is set *)
Lemma lor_bit22 : forall u, 0 <= u -> Z.lor u 4194304 = if u mod 8388608 <? 4194304 then u + 4194304 else u.
Proof.
  intros u Hu. pose proof (testbit_div u 22 Hu ltac:(lia)) as T. replace (2 ^ 22) with 4194304 in T by reflexivity.
  destruct (u mod 8388608 <? 4194304) eqn:E.
  - apply Z.ltb_lt in E.
    assert (Z.testbit u 22 = false) by (rewrite T; apply bit22_mod; lia).
    pose proof (Z.add_lor_land u 4194304) as H2.
    assert (Z.land u 4194304 = 0) as H3 by (replace 4194304 with (2 ^ 22) by reflexivity; apply land_pow2_zero; [lia|assumption]).
    lia.
  - apply Z.ltb_ge in E.
    assert (Z.testbit u 22 = true) by (rewrite T; destruct ((u / 4194304) mod 2 =? 1) eqn:Eb; [reflexivity | exfalso; apply bit22_mod in Eb; lia]).
    apply Z.bits_inj'. intros i Hi. rewrite Z.lor_spec. replace 4194304 with (2 ^ 22) by reflexivity. rewrite Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec 22 i) as [Ei|Ei]; [subst; rewrite H; reflexivity | rewrite orb_false_r; reflexivity].
Qed.

Lemma testbit_pattern31 : forall u, 0 <= u -> Z.testbit u 31 = (2147483648 <=? u) \/ 4294967296 <= u.
Proof.
  intros u Hu. destruct (Z.lt_ge_cases u 4294967296) as [H|H]; [left|right; assumption].
  rewrite testbit_div by lia. replace (2 ^ 31) with 2147483648 by reflexivity.
  destruct (Z.leb_spec 2147483648 u) as [L|L].
  - apply Z.eqb_eq. pose proof (Z.div_mod u 2147483648 ltac:(lia)) as D. pose proof (Z.mod_pos_bound u 2147483648 ltac:(lia)) as B.
    assert (u / 2147483648 = 1) by nia. rewrite H0. reflexivity.
  - apply Z.eqb_neq. rewrite (Z.div_small u) by lia. discriminate.
Qed.

Lemma ngen_Znth_id : forall (X : list Z) n, Zlength X = n -> ngen n (fun j => Znth j X 0) = X.
Proof.
  intros X n H. subst n. unfold ngen. apply (nth_ext _ _ 0 0).
  - rewrite length_map, Zseq_length, Zlength_correct. lia.
  - intros k Hk. rewrite length_map, Zseq_length in Hk.
    set (f := fun j : Z => Znth j X 0).
    assert (Hl : (k < length (map f (Zseq 0 (Z.to_nat (Zlength X)))))%nat) by (rewrite length_map, Zseq_length; exact Hk).
    rewrite (nth_indep _ 0 (f 0) Hl). rewrite (map_nth f (Zseq 0 (Z.to_nat (Zlength X))) 0 k). rewrite Zseq_nth by lia.
    subst f. simpl. unfold Znth. rewrite Nat2Z.id. reflexivity.
Qed.

Lemma testbit31 : forall u, 0 <= u < 4294967296 -> Z.testbit u 31 = (2147483648 <=? u).
Proof.
  intros u Hu. destruct (testbit_pattern31 u ltac:(lia)) as [H|H]; [exact H | lia].
Qed.

Lemma in_Zseq0 : forall k a, In a (Zseq 0 k) -> 0 <= a < Z.of_nat k.
Proof.
  intros k a H. apply (In_nth _ a 0) in H. destruct H as [i [Hi E]]. rewrite Zseq_length in Hi.
  rewrite Zseq_nth in E by assumption. lia.
Qed.

Lemma ngen_ext : forall {A : Type} n (f g : Z -> A), (forall j, 0 <= j < n -> f j = g j) -> ngen n f = ngen n g.
Proof.
  intros A n f g H. unfold ngen. apply map_ext_in. intros a Ha. apply in_Zseq0 in Ha. apply H.
  destruct (Z.le_gt_cases 0 n) as [Hn|Hn]; [rewrite Z2Nat.id in Ha by assumption; lia | destruct n; simpl in Ha; lia].
Qed.

Lemma Znth_range : forall (X : list Z) lo hi j, Forall (fun x => lo <= x < hi) X -> 0 <= j < Zlength X -> lo <= Znth j X 0 < hi.
Proof.
  intros X lo hi j HF Hj. unfold Znth. rewrite Forall_forall in HF. apply HF. apply nth_In. rewrite Zlength_correct in Hj. lia.
Qed.

(* list extensionality through Znth, and Znth of map / ngen / append *)
Lemma list_ext_Znth : forall (A B : list Z), Zlength A = Zlength B -> (forall j, 0 <= j < Zlength A -> Znth j A 0 = Znth j B 0) -> A = B.
Proof.
  intros A B HL H. apply (nth_ext _ _ 0 0).
  - rewrite !Zlength_correct in HL. lia.
  - intros n Hn. specialize (H (Z.of_nat n) ltac:(rewrite Zlength_correct; lia)). unfold Znth in H. rewrite !Nat2Z.id in H. exact H.
Qed.

Lemma Znth_map_in : forall (f : Z -> Z) (X : list Z) j, 0 <= j < Zlength X -> Znth j (map f X) 0 = f (Znth j X 0).
Proof.
  intros f X j Hj. unfold Znth.
  assert (Hl : (Z.to_nat j < length (map f X))%nat) by (rewrite length_map, Zlength_correct in *; lia).
  rewrite (nth_indep _ 0 (f 0) Hl). rewrite map_nth. reflexivity.
Qed.

Lemma Zlength_map_Z : forall (f : Z -> Z) (X : list Z), Zlength (map f X) = Zlength X.
Proof. intros. rewrite !Zlength_correct, length_map. reflexivity. Qed.

Lemma Znth_app_l : forall (X Y : list Z) j, 0 <= j < Zlength X -> Znth j (X ++ Y) 0 = Znth j X 0.
Proof. intros X Y j Hj. unfold Znth. rewrite app_nth1; [reflexivity|]. rewrite Zlength_correct in Hj. lia. Qed.

Lemma Znth_app_r : forall (X Y : list Z) j, Zlength X <= j -> Znth j (X ++ Y) 0 = Znth (j - Zlength X) Y 0.
Proof.
  intros X Y j Hj. unfold Znth. rewrite app_nth2.
  - f_equal. rewrite Zlength_correct in Hj |- *. lia.
  - rewrite Zlength_correct in Hj. lia.
Qed.

(* ------------------------------------------------------------------------------------------------------------ *)
(* The bit-level NaN test agrees with Flocq's is_nan on of32 b (adapted from W14 proof/bridge/RmaxF32/NanLink.v)     *)
(* ------------------------------------------------------------------------------------------------------------ *)
From Flocq Require Import IEEE754.Bits IEEE754.Binary.

Lemma isnan_fields : forall z, isnan z = true <-> (z / 8388608) mod 256 = 255 /\ z mod 8388608 <> 0.
Proof.
  intros z. unfold isnan, fexp, fman. rewrite andb_true_iff, negb_true_iff, Z.eqb_eq, Z.eqb_neq. tauto.
Qed.

Lemma bits_nan : forall x, Binary.is_nan 24 128 x = true -> isnan (bits32 x) = true.
Proof.
  intros x Hx. pose proof (bits32_range x) as Hb. unfold M32 in Hb.
  apply isnan_fields.
  destruct x as [s|s|s pl Hpl|s m e Hf]; simpl in Hx; try discriminate.
  assert (Hr : Bits.split_bits 23 8 (bits32 (B754_nan 24 128 s pl Hpl)) = (s, Z.pos pl, 255)).
  { exact (Bits.split_bits_of_binary_float_correct 23 8 (eq_refl _) (eq_refl _) (B754_nan 24 128 s pl Hpl)). }
  unfold Bits.split_bits in Hr. injection Hr as H1 H2 H3.
  change (Zpower 2 23) with 8388608 in H2, H3. change (Zpower 2 8) with 256 in H3.
  split; [exact H3|].
  assert (Hp : 0 < bits32 (B754_nan 24 128 s pl Hpl) mod 8388608).
  { eapply Z.lt_le_trans with (m := Z.pos pl); [lia | apply Z.eq_le_incl; symmetry; exact H2]. }
  lia.
Qed.

Lemma nan_of32 : forall z, 0 <= z -> isnan z = true -> Binary.is_nan 24 128 (of32 z) = true.
Proof.
  intros z Hz H. apply isnan_fields in H. destruct H as [He Hm].
  unfold of32, fp32_of_bits, Bits.b32_of_bits, Bits.binary_float_of_bits.
  unfold Binary.FF2B.
  assert (Ha : exists s pl, Bits.binary_float_of_bits_aux 23 8 z = F754_nan s pl).
  { unfold Bits.binary_float_of_bits_aux, Bits.split_bits.
    assert (E1 : Zpower 2 23 = 8388608) by reflexivity.
    assert (E2 : Zpower 2 8 = 256) by reflexivity.
    rewrite E1, E2. rewrite He.
    change (256 - 1) with 255.
    cbv zeta iota beta.
    destruct (z mod 8388608) as [|p|p] eqn:Em; [lia | | pose proof (Z.mod_pos_bound z 8388608 ltac:(lia)); lia].
    eexists. eexists. reflexivity. }
  destruct Ha as [s [pl Ha]].
  generalize (Bits.binary_float_of_bits_aux_correct 23 8 eq_refl eq_refl eq_refl z).
  rewrite Ha. intro Hc. reflexivity.
Qed.

Lemma isnan_is_nan_iff : forall x, isnan (bits32 x) = true <-> Binary.is_nan 24 128 x = true.
Proof.
  intros x. split.
  - intros H. rewrite <- (of32_bits32 x). apply nan_of32; [pose proof (bits32_range x); lia | exact H].
  - apply bits_nan.
Qed.

(* ------------------------------------------------------------------------------------------------------------ *)
(* signed readings: s8/s16/s32 are left inverses of w8/w16/w32 on the signed ranges, and w* of s* is the identity     *)
(* on patterns                                                                                                          *)
(* ------------------------------------------------------------------------------------------------------------ *)
Lemma mod_neg : forall z M, 0 < M -> -M <= z < 0 -> z mod M = z + M.
Proof. intros z M HM H. rewrite <- (Z.mod_add z 1 M) by lia. rewrite Z.mul_1_l. apply Z.mod_small; lia. Qed.
Lemma s32_w32 : forall z, -2147483648 <= z < 2147483648 -> s32 (w32 z) = z.
Proof.
  intros z H. unfold s32, w32. destruct (Z.lt_ge_cases z 0) as [N|N].
  - rewrite (mod_neg z 4294967296) by lia. destruct (z + 4294967296 <? 2147483648) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia.
  - rewrite Z.mod_small by lia. destruct (z <? 2147483648) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia.
Qed.
Lemma s16_w16 : forall z, -32768 <= z < 32768 -> s16 (w16 z) = z.
Proof.
  intros z H. unfold s16, w16. destruct (Z.lt_ge_cases z 0) as [N|N].
  - rewrite (mod_neg z 65536) by lia. destruct (z + 65536 <? 32768) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia.
  - rewrite Z.mod_small by lia. destruct (z <? 32768) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia.
Qed.
Lemma s8_w8 : forall z, -128 <= z < 128 -> s8 (w8 z) = z.
Proof.
  intros z H. unfold s8, w8. destruct (Z.lt_ge_cases z 0) as [N|N].
  - rewrite (mod_neg z 256) by lia. destruct (z + 256 <? 128) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia.
  - rewrite Z.mod_small by lia. destruct (z <? 128) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia.
Qed.
Lemma w32_s32 : forall z, 0 <= z < 4294967296 -> w32 (s32 z) = z.
Proof.
  intros z H. unfold s32, w32. destruct (z <? 2147483648) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; [apply Z.mod_small; lia | ].
  replace (z - 4294967296) with (z + (-1) * 4294967296) by ring. rewrite Z.mod_add by lia. apply Z.mod_small; lia.
Qed.
Lemma w16_s16 : forall z, 0 <= z < 65536 -> w16 (s16 z) = z.
Proof.
  intros z H. unfold s16, w16. destruct (z <? 32768) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; [apply Z.mod_small; lia | ].
  replace (z - 65536) with (z + (-1) * 65536) by ring. rewrite Z.mod_add by lia. apply Z.mod_small; lia.
Qed.
Lemma w8_s8 : forall z, 0 <= z < 256 -> w8 (s8 z) = z.
Proof.
  intros z H. unfold s8, w8. destruct (z <? 128) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; [apply Z.mod_small; lia | ].
  replace (z - 256) with (z + (-1) * 256) by ring. rewrite Z.mod_add by lia. apply Z.mod_small; lia.
Qed.
Lemma s16_range : forall z, 0 <= z < 65536 -> -32768 <= s16 z < 32768.
Proof. intros z H. unfold s16. destruct (z <? 32768) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia. Qed.
Lemma s8_range : forall z, 0 <= z < 256 -> -128 <= s8 z < 128.
Proof. intros z H. unfold s8. destruct (z <? 128) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia. Qed.
Lemma s32_range : forall z, 0 <= z < 4294967296 -> -2147483648 <= s32 z < 2147483648.
Proof. intros z H. unfold s32. destruct (z <? 2147483648) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia. Qed.
Lemma w32_range : forall z, 0 <= w32 z < 4294967296.
Proof. intros z. unfold w32. apply Z.mod_pos_bound. lia. Qed.
Lemma w16_range : forall z, 0 <= w16 z < 65536.
Proof. intros z. unfold w16. apply Z.mod_pos_bound. lia. Qed.
Lemma w8_range : forall z, 0 <= w8 z < 256.
Proof. intros z. unfold w8. apply Z.mod_pos_bound. lia. Qed.

(* ------------------------------------------------------------------------------------------------------------ *)
(* arithmetic form of the field predicates; ranges of the lane functions                                              *)
(* ------------------------------------------------------------------------------------------------------------ *)
Lemma isnan_arith : forall x, 0 <= x < 4294967296 -> (2139095040 <? x mod 2147483648) = isnan x.
Proof.
  intros x Hx. unfold isnan, fexp, fman.
  pose proof (Z.div_mod x 8388608 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound x 8388608 ltac:(lia)) as B1.
  pose proof (Z.div_mod (x / 8388608) 256 ltac:(lia)) as D2. pose proof (Z.mod_pos_bound (x / 8388608) 256 ltac:(lia)) as B2.
  pose proof (Z.div_mod x 2147483648 ltac:(lia)) as D3. pose proof (Z.mod_pos_bound x 2147483648 ltac:(lia)) as B3.
  assert (E : (x / 8388608) / 256 = x / 2147483648) by (rewrite Z.div_div by lia; reflexivity).
  destruct (2139095040 <? x mod 2147483648) eqn:E1; destruct ((x / 8388608) mod 256 =? 255) eqn:E2; destruct (negb (x mod 8388608 =? 0)) eqn:E3; simpl;
    try reflexivity; exfalso;
    first [apply Z.ltb_lt in E1 | apply Z.ltb_ge in E1]; first [apply Z.eqb_eq in E2 | apply Z.eqb_neq in E2];
    first [apply negb_true_iff, Z.eqb_neq in E3 | apply negb_false_iff, Z.eqb_eq in E3]; nia.
Qed.

Lemma quiet_range : forall z, 0 <= z < 4294967296 -> 0 <= quiet z < 4294967296.
Proof.
  intros z Hz. unfold quiet, fman.
  pose proof (Z.div_mod z 8388608 ltac:(lia)) as D. pose proof (Z.mod_pos_bound z 8388608 ltac:(lia)) as B.
  destruct (z mod 8388608 <? 4194304) eqn:E; [apply Z.ltb_lt in E|apply Z.ltb_ge in E]; nia.
Qed.

Lemma negb_testbit22 : forall z, 0 <= z -> negb (Z.testbit z 22) = (z mod 8388608 <? 4194304).
Proof.
  intros z Hz. pose proof (testbit_div z 22 Hz ltac:(lia)) as T. replace (2 ^ 22) with 4194304 in T by reflexivity.
  pose proof (bit22_mod z Hz) as B. rewrite T.
  destruct ((z / 4194304) mod 2 =? 1) eqn:E; simpl.
  - destruct (z mod 8388608 <? 4194304) eqn:E2; [exfalso; apply Z.ltb_lt in E2; apply B in E2; congruence | reflexivity].
  - symmetry. apply Z.ltb_lt. apply B. reflexivity.
Qed.

Lemma fsgn_lt : forall a, fsgn a = negb (a <? 2147483648).
Proof. intros a. unfold fsgn. rewrite Z.ltb_antisym. rewrite negb_involutive. reflexivity. Qed.

Lemma mod31_neg : forall a, 2147483648 <= a < 4294967296 -> a mod 2147483648 = a - 2147483648.
Proof. intros a H. symmetry. apply (Z.mod_unique_pos a 2147483648 1 (a - 2147483648)); lia. Qed.

(* ------------------------------------------------------------------------------------------------------------ *)
(* bitwise operations commute with the reduction to a 32-bit pattern (used for the signed-int views of the packages) *)
(* ------------------------------------------------------------------------------------------------------------ *)
Lemma w32_ones : forall x, w32 x = Z.land x (Z.ones 32).
Proof. intros x. unfold w32. rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma land_w32 : forall a b, w32 (Z.land a b) = Z.land (w32 a) (w32 b).
Proof.
  intros a b. rewrite !w32_ones. apply Z.bits_inj'. intros i Hi.
  rewrite !Z.land_spec. destruct (Z.testbit a i), (Z.testbit b i), (Z.testbit (Z.ones 32) i); reflexivity.
Qed.
Lemma lor_w32 : forall a b, w32 (Z.lor a b) = Z.lor (w32 a) (w32 b).
Proof.
  intros a b. rewrite !w32_ones. apply Z.bits_inj'. intros i Hi.
  rewrite Z.land_spec, !Z.lor_spec, !Z.land_spec. destruct (Z.testbit a i), (Z.testbit b i), (Z.testbit (Z.ones 32) i); reflexivity.
Qed.

Lemma land_range32 : forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> 0 <= Z.land a b < 4294967296.
Proof.
  intros a b Ha Hb. split; [apply Z.land_nonneg; lia|].
  assert (E : w32 (Z.land a b) = Z.land (w32 a) (w32 b)) by apply land_w32.
  assert (Ea : w32 a = a) by (unfold w32; apply Z.mod_small; lia). assert (Eb : w32 b = b) by (unfold w32; apply Z.mod_small; lia).
  rewrite Ea, Eb in E. rewrite <- E. unfold w32. apply Z.mod_pos_bound. lia.
Qed.
Lemma lor_range32 : forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> 0 <= Z.lor a b < 4294967296.
Proof.
  intros a b Ha Hb. split; [apply Z.lor_nonneg; lia|].
  assert (E : w32 (Z.lor a b) = Z.lor (w32 a) (w32 b)) by apply lor_w32.
  assert (Ea : w32 a = a) by (unfold w32; apply Z.mod_small; lia). assert (Eb : w32 b = b) by (unfold w32; apply Z.mod_small; lia).
  rewrite Ea, Eb in E. rewrite <- E. unfold w32. apply Z.mod_pos_bound. lia.
Qed.

Lemma lxor_w32 : forall a b, w32 (Z.lxor a b) = Z.lxor (w32 a) (w32 b).
Proof.
  intros a b. rewrite !w32_ones. apply Z.bits_inj'. intros i Hi.
  rewrite Z.land_spec, !Z.lxor_spec, !Z.land_spec. destruct (Z.testbit a i), (Z.testbit b i), (Z.testbit (Z.ones 32) i); reflexivity.
Qed.
Lemma lxor_range32 : forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> 0 <= Z.lxor a b < 4294967296.
Proof.
  intros a b Ha Hb. split; [apply Z.lxor_nonneg; lia|].
  assert (E : w32 (Z.lxor a b) = Z.lxor (w32 a) (w32 b)) by apply lxor_w32.
  assert (Ea : w32 a = a) by (unfold w32; apply Z.mod_small; lia). assert (Eb : w32 b = b) by (unfold w32; apply Z.mod_small; lia).
  rewrite Ea, Eb in E. rewrite <- E. unfold w32. apply Z.mod_pos_bound. lia.
Qed.

(* quietening a NaN leaves a NaN; the result of the hardware multiply is a NaN iff ... (used by the W16 relation check) *)
Lemma isnan_quiet : forall z, 0 <= z < 4294967296 -> isnan z = true -> isnan (quiet z) = true.
Proof.
  intros z Hz H. apply isnan_fields in H. destruct H as [He Hm].
  unfold quiet, fman. destruct (z mod 8388608 <? 4194304) eqn:E.
  - apply Z.ltb_lt in E.
    pose proof (Z.div_mod z 8388608 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound z 8388608 ltac:(lia)) as B1.
    assert (Hq : 0 <= z / 8388608 < 512) by lia.
    apply isnan_fields.
    assert (Hq2 : (z + 4194304) / 8388608 = z / 8388608).
    { symmetry. apply (Z.div_unique (z + 4194304) 8388608 (z / 8388608) (z mod 8388608 + 4194304)); lia. }
    assert (Hm2 : (z + 4194304) mod 8388608 = z mod 8388608 + 4194304).
    { symmetry. apply (Z.mod_unique (z + 4194304) 8388608 (z / 8388608) (z mod 8388608 + 4194304)); lia. }
    rewrite Hq2, Hm2. split; [exact He | lia].
  - apply isnan_fields. split; assumption.
Qed.

(* ------------------------------------------------------------------------------------------------------------ *)
(* v1.4: the generalised vld1q_f32 contract (partly undefined window) contains the old contract as the case m = n   *)
(* ------------------------------------------------------------------------------------------------------------ *)
Lemma ld1q_part_lane : forall idx m (L : list fp32) R j, 0 <= idx -> idx + 4 <= m -> 0 <= j < 4 ->
  n_vld1q_f32_part_rel idx m L R -> lane j R = bits32 (Znth (idx + j) L (of32 0)).
Proof.
  intros idx m L R j Hi Hm Hj H. unfold n_vld1q_f32_part_rel, relb_ld1q_part in H.
  apply andb_true_iff in H. destruct H as [_ H]. rewrite forall_lanes_iff in H. specialize (H j Hj).
  apply andb_true_iff in H. destruct H as [_ H].
  assert (E : idx + j <? m = true) by (apply Z.ltb_lt; lia). rewrite E in H. apply Z.eqb_eq in H. exact H.
Qed.

(* old contract: when the whole window is defined (idx + 4 <= m, in particular m = n) the result is exactly n_vld1q_f32 of the window *)
Lemma ld1q_part_implies_old : forall idx m (L : list fp32) R, 0 <= idx -> idx + 4 <= m -> idx + 4 <= Zlength L ->
  n_vld1q_f32_part_rel idx m L R -> R = n_vld1q_f32 (win_get idx 4 L).
Proof.
  intros idx m L R Hi Hm HL H.
  assert (HR : Zlength R = 4).
  { unfold n_vld1q_f32_part_rel, relb_ld1q_part in H. apply andb_true_iff in H. destruct H as [H _]. apply Z.eqb_eq in H. exact H. }
  apply list_ext_Znth.
  - rewrite HR. unfold n_vld1q_f32. rewrite Zlength_ngen by lia. reflexivity.
  - intros j Hj. rewrite HR in Hj. change (Znth j R 0) with (lane j R). rewrite (ld1q_part_lane idx m L R j Hi Hm Hj H).
    unfold n_vld1q_f32, win_get. rewrite Znth_ngen by lia. rewrite Znth_sublist by lia. replace (j + idx) with (idx + j) by lia. reflexivity.
Qed.

(* and the old result satisfies the new relation (the relation is not empty / not stronger than the old contract) *)
Lemma old_implies_ld1q_part : forall idx m (L : list fp32), 0 <= idx -> idx + 4 <= m -> idx + 4 <= Zlength L ->
  n_vld1q_f32_part_rel idx m L (n_vld1q_f32 (win_get idx 4 L)).
Proof.
  intros idx m L Hi Hm HL. unfold n_vld1q_f32_part_rel, relb_ld1q_part. apply andb_true_iff. split.
  - apply Z.eqb_eq. unfold n_vld1q_f32. rewrite Zlength_ngen by lia. reflexivity.
  - rewrite forall_lanes_iff. intros j Hj. unfold lane, n_vld1q_f32, win_get. rewrite Znth_ngen by lia. rewrite Znth_sublist by lia.
    replace (j + idx) with (idx + j) by lia.
    pose proof (bits32_range (Znth (idx + j) L (of32 0))) as B. unfold M32 in B.
    assert (E : idx + j <? m = true) by (apply Z.ltb_lt; lia). rewrite E.
    apply andb_true_iff. split; [apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia | apply Z.eqb_eq; reflexivity].
Qed.

(* v1.5: the same for vld1q_u32 *)
Lemma ld1q_u32_part_lane : forall idx m (L : list Z) R j, 0 <= idx -> idx + 4 <= m -> 0 <= j < 4 ->
  n_vld1q_u32_part_rel idx m L R -> lane j R = w32 (Znth (idx + j) L 0).
Proof.
  intros idx m L R j Hi Hm Hj H. unfold n_vld1q_u32_part_rel, relb_ld1q_u32_part in H.
  apply andb_true_iff in H. destruct H as [_ H]. rewrite forall_lanes_iff in H. specialize (H j Hj).
  apply andb_true_iff in H. destruct H as [_ H].
  assert (E : idx + j <? m = true) by (apply Z.ltb_lt; lia). rewrite E in H. apply Z.eqb_eq in H. exact H.
Qed.

(* old contract: when the whole window is defined (idx + 4 <= m, in particular m = n) the result is exactly n_vld1q_u32 of the window *)
Lemma ld1q_u32_part_implies_old : forall idx m (L : list Z) R, 0 <= idx -> idx + 4 <= m -> idx + 4 <= Zlength L ->
  n_vld1q_u32_part_rel idx m L R -> R = n_vld1q_u32 (win_get idx 4 L).
Proof.
  intros idx m L R Hi Hm HL H.
  assert (HR : Zlength R = 4).
  { unfold n_vld1q_u32_part_rel, relb_ld1q_u32_part in H. apply andb_true_iff in H. destruct H as [H _]. apply Z.eqb_eq in H. exact H. }
  apply list_ext_Znth.
  - rewrite HR. unfold n_vld1q_u32. rewrite Zlength_ngen by lia. reflexivity.
  - intros j Hj. rewrite HR in Hj. change (Znth j R 0) with (lane j R). rewrite (ld1q_u32_part_lane idx m L R j Hi Hm Hj H).
    unfold n_vld1q_u32, win_get. rewrite Znth_ngen by lia. rewrite Znth_sublist by lia. replace (j + idx) with (idx + j) by lia. reflexivity.
Qed.

(* and the old result satisfies the new relation (the relation is not empty / not stronger than the old contract) *)
Lemma old_implies_ld1q_u32_part : forall idx m (L : list Z), 0 <= idx -> idx + 4 <= m -> idx + 4 <= Zlength L ->
  n_vld1q_u32_part_rel idx m L (n_vld1q_u32 (win_get idx 4 L)).
Proof.
  intros idx m L Hi Hm HL. unfold n_vld1q_u32_part_rel, relb_ld1q_u32_part. apply andb_true_iff. split.
  - apply Z.eqb_eq. unfold n_vld1q_u32. rewrite Zlength_ngen by lia. reflexivity.
  - rewrite forall_lanes_iff. intros j Hj. unfold lane, n_vld1q_u32, win_get. rewrite Znth_ngen by lia. rewrite Znth_sublist by lia.
    replace (j + idx) with (idx + j) by lia.
    pose proof (w32_range (Znth (idx + j) L 0)) as B.
    assert (E : idx + j <? m = true) by (apply Z.ltb_lt; lia). rewrite E.
    apply andb_true_iff. split; [apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia | apply Z.eqb_eq; reflexivity].
Qed.


(* ------------------------------------------------------------------------------------------------------------ *)
(* v1.6: per-cell definedness; the v1.4 prefix form and the original all-defined form are special cases           *)
(* ------------------------------------------------------------------------------------------------------------ *)
Lemma some_pre_0 : forall {A : Type} (L : list A), some_pre L 0 = some_all L.
Proof. intros. unfold some_pre, some_all. simpl. apply app_nil_r. Qed.

Lemma Zlength_some_pre : forall {A : Type} (L : list A) u, 0 <= u -> Zlength (some_pre L u) = Zlength L + u.
Proof.
  intros. unfold some_pre. rewrite !Zlength_correct, length_app, length_map, repeat_length.
  rewrite Nat2Z.inj_add, Z2Nat.id by lia. lia.
Qed.

Lemma Znth_some_pre : forall {A : Type} (L : list A) u m k (d : A), Zlength L = m -> 0 <= k ->
  Znth k (some_pre L u) None = if k <? m then Some (Znth k L d) else None.
Proof.
  intros A L u m k d HL Hk. assert (HLn : length L = Z.to_nat m) by (rewrite Zlength_correct in HL; lia).
  unfold some_pre, Znth. destruct (k <? m) eqn:E.
  - apply Z.ltb_lt in E. rewrite app_nth1 by (rewrite length_map; lia).
    rewrite (nth_indep (map (@Some A) L) None (Some d)) by (rewrite length_map; lia). rewrite map_nth. reflexivity.
  - apply Z.ltb_ge in E. rewrite app_nth2 by (rewrite length_map; lia). rewrite length_map, HLn.
    destruct (lt_dec (Nat.sub (Z.to_nat k) (Z.to_nat m)) (Z.to_nat u)) as [Hl | Hl].
    + assert (HI : In (nth (Nat.sub (Z.to_nat k) (Z.to_nat m)) (repeat (@None A) (Z.to_nat u)) None) (repeat (@None A) (Z.to_nat u)))
        by (apply nth_In; rewrite repeat_length; lia).
      apply repeat_spec in HI. exact HI.
    + apply nth_overflow. rewrite repeat_length. lia.
Qed.

Lemma ld1q_f32_mix_lane : forall idx S R j v, 0 <= j < 4 ->
  Znth (idx + j) S None = Some v -> n_vld1q_f32_mix_rel idx S R -> lane j R = bits32 v.
Proof.
  intros idx S R j v Hj Hs H. unfold n_vld1q_f32_mix_rel, relb_ld1q_mix in H.
  apply andb_true_iff in H. destruct H as [_ H]. rewrite forall_lanes_iff in H. specialize (H j Hj).
  apply andb_true_iff in H. destruct H as [_ H]. rewrite Hs in H. apply Z.eqb_eq in H. exact H.
Qed.

(* prefix form (v1.4, first m cells defined, then u undefined) = the mix relation on some_pre *)
Lemma ld1q_f32_mix_iff_part : forall idx m u (L : list fp32) R, Zlength L = m -> 0 <= idx ->
  n_vld1q_f32_part_rel idx m L R <-> n_vld1q_f32_mix_rel idx (some_pre L u) R.
Proof.
  intros idx m u L R HL Hi.
  unfold n_vld1q_f32_part_rel, n_vld1q_f32_mix_rel, relb_ld1q_part, relb_ld1q_mix.
  assert (E : forall j, 0 <= j < 4 ->
    (0 <=? lane j R) && (lane j R <? 4294967296) && (if idx + j <? m then lane j R =? bits32 (Znth (idx + j) L (of32 0)) else true)
    = (0 <=? lane j R) && (lane j R <? 4294967296) && (match Znth (idx + j) (some_pre L u) None with Some v => lane j R =? bits32 v | None => true end)).
  { intros j Hj. rewrite (Znth_some_pre L u m (idx + j) (of32 0)) by lia. destruct (idx + j <? m); reflexivity. }
  split; intro H; apply andb_true_iff in H; destruct H as [H1 H2]; apply andb_true_iff; split; auto;
    rewrite forall_lanes_iff in H2 |- *; intros j Hj; [rewrite <- E by lia | rewrite E by lia]; apply H2; lia.
Qed.

(* original all-defined form: S = some_all L (m = n, u = 0) *)
Lemma ld1q_f32_mix_implies_old : forall idx (L : list fp32) R, 0 <= idx -> idx + 4 <= Zlength L ->
  n_vld1q_f32_mix_rel idx (some_all L) R -> R = n_vld1q_f32 (win_get idx 4 L).
Proof.
  intros idx L R Hi HL H. rewrite <- some_pre_0 in H.
  apply (ld1q_f32_mix_iff_part idx (Zlength L) 0 L R eq_refl Hi) in H.
  apply (ld1q_part_implies_old idx (Zlength L) L R Hi HL HL H).
Qed.

Lemma old_implies_ld1q_f32_mix : forall idx (L : list fp32), 0 <= idx -> idx + 4 <= Zlength L ->
  n_vld1q_f32_mix_rel idx (some_all L) (n_vld1q_f32 (win_get idx 4 L)).
Proof.
  intros idx L Hi HL. rewrite <- some_pre_0.
  apply (ld1q_f32_mix_iff_part idx (Zlength L) 0 L _ eq_refl Hi).
  apply (old_implies_ld1q_part idx (Zlength L) L Hi HL HL).
Qed.

Lemma ld1q_u32_mix_lane : forall idx S R j v, 0 <= j < 4 ->
  Znth (idx + j) S None = Some v -> n_vld1q_u32_mix_rel idx S R -> lane j R = w32 v.
Proof.
  intros idx S R j v Hj Hs H. unfold n_vld1q_u32_mix_rel, relb_ld1q_u32_mix in H.
  apply andb_true_iff in H. destruct H as [_ H]. rewrite forall_lanes_iff in H. specialize (H j Hj).
  apply andb_true_iff in H. destruct H as [_ H]. rewrite Hs in H. apply Z.eqb_eq in H. exact H.
Qed.

(* prefix form (v1.4, first m cells defined, then u undefined) = the mix relation on some_pre *)
Lemma ld1q_u32_mix_iff_part : forall idx m u (L : list Z) R, Zlength L = m -> 0 <= idx ->
  n_vld1q_u32_part_rel idx m L R <-> n_vld1q_u32_mix_rel idx (some_pre L u) R.
Proof.
  intros idx m u L R HL Hi.
  unfold n_vld1q_u32_part_rel, n_vld1q_u32_mix_rel, relb_ld1q_u32_part, relb_ld1q_u32_mix.
  assert (E : forall j, 0 <= j < 4 ->
    (0 <=? lane j R) && (lane j R <? 4294967296) && (if idx + j <? m then lane j R =? w32 (Znth (idx + j) L 0) else true)
    = (0 <=? lane j R) && (lane j R <? 4294967296) && (match Znth (idx + j) (some_pre L u) None with Some v => lane j R =? w32 v | None => true end)).
  { intros j Hj. rewrite (Znth_some_pre L u m (idx + j) 0) by lia. destruct (idx + j <? m); reflexivity. }
  split; intro H; apply andb_true_iff in H; destruct H as [H1 H2]; apply andb_true_iff; split; auto;
    rewrite forall_lanes_iff in H2 |- *; intros j Hj; [rewrite <- E by lia | rewrite E by lia]; apply H2; lia.
Qed.

(* original all-defined form: S = some_all L (m = n, u = 0) *)
Lemma ld1q_u32_mix_implies_old : forall idx (L : list Z) R, 0 <= idx -> idx + 4 <= Zlength L ->
  n_vld1q_u32_mix_rel idx (some_all L) R -> R = n_vld1q_u32 (win_get idx 4 L).
Proof.
  intros idx L R Hi HL H. rewrite <- some_pre_0 in H.
  apply (ld1q_u32_mix_iff_part idx (Zlength L) 0 L R eq_refl Hi) in H.
  apply (ld1q_u32_part_implies_old idx (Zlength L) L R Hi HL HL H).
Qed.

Lemma old_implies_ld1q_u32_mix : forall idx (L : list Z), 0 <= idx -> idx + 4 <= Zlength L ->
  n_vld1q_u32_mix_rel idx (some_all L) (n_vld1q_u32 (win_get idx 4 L)).
Proof.
  intros idx L Hi HL. rewrite <- some_pre_0.
  apply (ld1q_u32_mix_iff_part idx (Zlength L) 0 L _ eq_refl Hi).
  apply (old_implies_ld1q_u32_part idx (Zlength L) L Hi HL HL).
Qed.
