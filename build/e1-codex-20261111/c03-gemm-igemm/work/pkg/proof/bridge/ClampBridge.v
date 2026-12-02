(* NEON/RVV repaired clamp bridge on valid binary32 representations.
   This proves functional library correspondence, not C-loop correctness. *)
From Coq Require Import ZArith Bool Lia.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel RvvNan.
From C03Bridge Require Import FloatOrder FloatOrderChecked RepairBridge.
Local Open Scope Z_scope.

Lemma nan_views : forall a, 0 <= a -> NeonLib.isnan a = isnan32 a.
Proof.
  intros a Ha. pose proof (isnan32_fields a Ha) as H.
  unfold NeonLib.isnan, NeonLib.fexp, NeonLib.fman.
  destruct (Z.eqb_spec ((a / 8388608) mod 256) 255);
  destruct (Z.eqb_spec (a mod 8388608) 0);
  destruct (isnan32 a) eqn:N; cbn; try reflexivity;
  pose proof (Z.mod_pos_bound a 8388608 ltac:(lia)); intuition lia.
Qed.
Lemma sign_views : forall a, 0 <= a < 4294967296 ->
  NeonLib.fsgn a = sign32 a.
Proof. intros a Ha. unfold NeonLib.fsgn, sign32. rewrite Z.mod_small by exact Ha. reflexivity. Qed.
Lemma key_view : forall a, 0 <= a < 4294967296 -> NeonLib.fkey a = sv a.
Proof.
  intros a Ha. unfold NeonLib.fkey, NeonLib.fsgn, sv, sg, u31.
  destruct (Z.leb_spec 2147483648 a); [reflexivity|].
  rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma key_equal_cases : forall a b,
  0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
  sv a = sv b -> a=b \/ sv a=0.
Proof.
  intros a b Ha Hb E.
  destruct (decomp a Ha) as [s1 [e1 [m1 [Hs1 [He1 [Hm1 A]]]]]].
  destruct (decomp b Hb) as [s2 [e2 [m2 [Hs2 [He2 [Hm2 B]]]]]].
  subst a b. unfold sv, sg, u31 in *.
  rewrite (f_sg s1 e1 m1 Hs1 He1 Hm1), (f_sg s2 e2 m2 Hs2 He2 Hm2),
          (f_u31 s1 e1 m1 Hs1 He1 Hm1), (f_u31 s2 e2 m2 Hs2 He2 Hm2) in E.
  rewrite (f_sg s1 e1 m1 Hs1 He1 Hm1), (f_u31 s1 e1 m1 Hs1 He1 Hm1).
  destruct (Z.eqb_spec s1 1); destruct (Z.eqb_spec s2 1); intuition lia.
Qed.
Lemma procnan_none : forall a b,
  NeonLib.isnan a=false -> NeonLib.isnan b=false -> NeonLib.nl_procnan a b=None.
Proof. intros a b Na Nb. unfold NeonLib.nl_procnan, NeonLib.issnan. rewrite Na,Nb. reflexivity. Qed.

Lemma min_numeric_bridge : forall a b,
  0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
  isnan32 a=false -> isnan32 b=false ->
  NeonLib.nl_fmin a b = fixed_min a b.
Proof.
  intros a b Ha Hb Na Nb.
  assert (Nla : NeonLib.isnan a=false) by now rewrite nan_views by lia.
  assert (Nlb : NeonLib.isnan b=false) by now rewrite nan_views by lia.
  unfold fixed_min. rewrite repaired_lane_cases by assumption. rewrite Na,Nb.
  unfold NeonLib.nl_fmin, rv_fmin.
  rewrite (procnan_none a b Nla Nlb),Na,Nb,(bcompare_bits a b Ha Hb Na Nb).
  rewrite (key_view a Ha),(key_view b Hb), (sign_views a Ha).
  destruct (Z.compare_spec (sv a) (sv b));
  destruct (Z.ltb_spec (sv a) (sv b)); destruct (Z.ltb_spec (sv b) (sv a));
  destruct (Z.eqb_spec (sv a) 0); try lia; try reflexivity.
  all: destruct (key_equal_cases a b Ha Hb ltac:(lia)) as [E|E]; [subst b|contradiction];
       destruct (sign32 a); reflexivity.
Qed.
Lemma max_numeric_bridge : forall a b,
  0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
  isnan32 a=false -> isnan32 b=false ->
  NeonLib.nl_fmax a b = fixed_max a b.
Proof.
  intros a b Ha Hb Na Nb.
  assert (Nla : NeonLib.isnan a=false) by now rewrite nan_views by lia.
  assert (Nlb : NeonLib.isnan b=false) by now rewrite nan_views by lia.
  unfold fixed_max. rewrite repaired_lane_cases by assumption. rewrite Na,Nb.
  unfold NeonLib.nl_fmax, rv_fmax.
  rewrite (procnan_none a b Nla Nlb),Na,Nb,(bcompare_bits a b Ha Hb Na Nb).
  rewrite (key_view a Ha),(key_view b Hb), (sign_views a Ha).
  destruct (Z.compare_spec (sv a) (sv b));
  destruct (Z.ltb_spec (sv a) (sv b)); destruct (Z.ltb_spec (sv b) (sv a));
  destruct (Z.eqb_spec (sv a) 0); try lia; try reflexivity.
  all: destruct (key_equal_cases a b Ha Hb ltac:(lia)) as [E|E]; [subst b|contradiction];
       destruct (sign32 a); reflexivity.
Qed.

Lemma quiet_nan : forall a,
  0 <= a < 4294967296 -> isnan32 a=true ->
  0 <= NeonLib.quiet a < 4294967296 /\ isnan32 (NeonLib.quiet a)=true.
Proof.
  intros a Ha Na.
  destruct (decomp a Ha) as [s [e [m [Hs [He [Hm A]]]]]].
  subst a. unfold isnan32 in Na.
  rewrite (f_u31 s e m Hs He Hm) in Na. apply Z.ltb_lt in Na.
  assert (E : e=255) by lia. subst e.
  unfold NeonLib.quiet, NeonLib.fman. rewrite (f_mx s 255 m Hs He Hm).
  destruct (Z.ltb_spec m 4194304).
  - split; [lia|]. unfold isnan32.
    replace (s*2147483648+255*8388608+m+4194304)
      with (s*2147483648+255*8388608+(m+4194304)) by lia.
    rewrite (f_u31 s 255 (m+4194304) Hs He ltac:(lia)). apply Z.ltb_lt; lia.
  - split; [exact Ha|]. unfold isnan32.
    rewrite (f_u31 s 255 m Hs He Hm). apply Z.ltb_lt; exact Na.
Qed.
Lemma procnan_result : forall a b r,
  0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
  NeonLib.nl_procnan a b=Some r ->
  0 <= r < 4294967296 /\ isnan32 r=true.
Proof.
  intros a b r Ha Hb H.
  unfold NeonLib.nl_procnan in H.
  destruct (NeonLib.issnan a) eqn:Sa.
  - inversion H; subst r. apply quiet_nan; [exact Ha|].
    unfold NeonLib.issnan in Sa. apply andb_true_iff in Sa.
    destruct Sa as [Na _]. now rewrite nan_views in Na by lia.
  - destruct (NeonLib.issnan b) eqn:Sb.
    + inversion H; subst r. apply quiet_nan; [exact Hb|].
      unfold NeonLib.issnan in Sb. apply andb_true_iff in Sb.
      destruct Sb as [Nb _]. now rewrite nan_views in Nb by lia.
    + destruct (NeonLib.isnan a) eqn:Na.
      * inversion H; subst r. split; [exact Ha|]. now rewrite nan_views in Na by lia.
      * destruct (NeonLib.isnan b) eqn:Nb; [|discriminate].
        inversion H; subst r. split; [exact Hb|]. now rewrite nan_views in Nb by lia.
Qed.
Lemma procnan_none_inputs : forall a b,
  NeonLib.nl_procnan a b=None -> NeonLib.isnan a=false /\ NeonLib.isnan b=false.
Proof.
  intros a b H. unfold NeonLib.nl_procnan in H.
  destruct (NeonLib.issnan a), (NeonLib.issnan b),
           (NeonLib.isnan a), (NeonLib.isnan b); intuition discriminate.
Qed.
Theorem min_bridge : forall a b,
  0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
  nan_eqv (NeonLib.nl_fmin a b) (fixed_min a b).
Proof.
  intros a b Ha Hb.
  destruct (NeonLib.nl_procnan a b) as [r|] eqn:P.
  - pose proof (procnan_result a b r Ha Hb P) as [Hr Nr].
    right. unfold NeonLib.nl_fmin. rewrite P. split; [exact Nr|].
    unfold fixed_min. rewrite repaired_lane_cases by assumption.
    destruct (isnan32 a) eqn:Na; [exact Na|].
    destruct (isnan32 b) eqn:Nb; [exact Nb|].
    assert (Nla : NeonLib.isnan a=false) by now rewrite nan_views by lia.
    assert (Nlb : NeonLib.isnan b=false) by now rewrite nan_views by lia.
    rewrite (procnan_none a b Nla Nlb) in P. discriminate.
  - pose proof (procnan_none_inputs a b P) as [Na Nb].
    rewrite nan_views in Na,Nb by lia. left. now apply min_numeric_bridge.
Qed.
Theorem max_bridge : forall a b,
  0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
  nan_eqv (NeonLib.nl_fmax a b) (fixed_max a b).
Proof.
  intros a b Ha Hb.
  destruct (NeonLib.nl_procnan a b) as [r|] eqn:P.
  - pose proof (procnan_result a b r Ha Hb P) as [Hr Nr].
    right. unfold NeonLib.nl_fmax. rewrite P. split; [exact Nr|].
    unfold fixed_max. rewrite repaired_lane_cases by assumption.
    destruct (isnan32 a) eqn:Na; [exact Na|].
    destruct (isnan32 b) eqn:Nb; [exact Nb|].
    assert (Nla : NeonLib.isnan a=false) by now rewrite nan_views by lia.
    assert (Nlb : NeonLib.isnan b=false) by now rewrite nan_views by lia.
    rewrite (procnan_none a b Nla Nlb) in P. discriminate.
  - pose proof (procnan_none_inputs a b P) as [Na Nb].
    rewrite nan_views in Na,Nb by lia. left. now apply max_numeric_bridge.
Qed.

Lemma neon_min_range : forall a b,
  0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
  0 <= NeonLib.nl_fmin a b < 4294967296.
Proof.
  intros a b Ha Hb.
  destruct (NeonLib.nl_procnan a b) as [r|] eqn:P.
  - unfold NeonLib.nl_fmin. rewrite P. exact (proj1 (procnan_result a b r Ha Hb P)).
  - pose proof (procnan_none_inputs a b P) as [Na Nb].
    rewrite nan_views in Na,Nb by lia.
    rewrite (min_numeric_bridge a b Ha Hb Na Nb). now apply fixed_min_range.
Qed.
Lemma fixed_max_respects_nan_eqv : forall a a' b,
  0 <= a < 4294967296 -> 0 <= a' < 4294967296 -> 0 <= b < 4294967296 ->
  nan_eqv a a' -> nan_eqv (fixed_max a b) (fixed_max a' b).
Proof.
  intros a a' b Ha Ha' Hb [E|[Na Na']].
  - subst a'. apply nan_eqv_refl.
  - unfold fixed_max. rewrite !repaired_lane_cases by assumption.
    rewrite Na,Na'. right. auto.
Qed.
Theorem clamp_bridge : forall a lo hi,
  0 <= a < 4294967296 -> 0 <= lo < 4294967296 -> 0 <= hi < 4294967296 ->
  nan_eqv (NeonLib.nl_fmax (NeonLib.nl_fmin a hi) lo) (fixed_clamp a lo hi).
Proof.
  intros a lo hi Ha Hl Hh.
  assert (Hn : 0 <= NeonLib.nl_fmin a hi < 4294967296) by now apply neon_min_range.
  assert (Hf : 0 <= fixed_min a hi < 4294967296) by now apply fixed_min_range.
  unfold fixed_clamp.
  eapply nan_eqv_trans; [apply max_bridge; assumption|].
  apply fixed_max_respects_nan_eqv; try assumption. now apply min_bridge.
Qed.

Print Assumptions nan_views.
Print Assumptions sign_views.
Print Assumptions key_view.
Print Assumptions key_equal_cases.
Print Assumptions procnan_none.
Print Assumptions min_numeric_bridge.
Print Assumptions max_numeric_bridge.
Print Assumptions quiet_nan.
Print Assumptions procnan_result.
Print Assumptions procnan_none_inputs.
Print Assumptions min_bridge.
Print Assumptions max_bridge.
Print Assumptions neon_min_range.
Print Assumptions fixed_max_respects_nan_eqv.
Print Assumptions clamp_bridge.
