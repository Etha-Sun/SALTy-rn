From Coq Require Import ZArith Bool Lia.
From SimpleC.SL Require Import FloatLib.
From Flocq Require Import IEEE754.Binary.
Require Import VektoRvv.RvvModel VektoRvv.RvvNan NeonLib.NeonLib.
Require Import Observation ClampExamples FloatBridge CompareBridge ClassifyBridge ObservationFacts.
Module R := VektoRvv.RvvModel.
Module RN := VektoRvv.RvvNan.
Module N := NeonLib.NeonLib.
Local Open Scope Z_scope.
Lemma procnan_none : forall a b,N.isnan a=false ->N.isnan b=false ->N.nl_procnan a b=None.
Proof. intros a b Ha Hb;unfold N.nl_procnan,N.issnan;rewrite Ha,Hb;reflexivity. Qed.
Lemma minmax_nonnan : forall a b,
 0<=a<4294967296 ->0<=b<4294967296 ->N.isnan a=false ->N.isnan b=false ->
 N.nl_fmax a b=R.rv_fmax a b /\ N.nl_fmin a b=R.rv_fmin a b.
Proof.
 intros a b Ha Hb Na Nb.
 assert (Ra:R.isnan32 a=false) by (rewrite <-nan_tests_same by lia;assumption).
 assert (Rb:R.isnan32 b=false) by (rewrite <-nan_tests_same by lia;assumption).
 assert (Sa:R.sign32 a=N.fsgn a).
 { unfold R.sign32,N.fsgn;rewrite Z.mod_small by exact Ha;reflexivity. }
 unfold N.nl_fmax,N.nl_fmin. rewrite procnan_none by assumption.
 unfold R.rv_fmax,R.rv_fmin. rewrite Ra,Rb,Sa,bcompare_key by assumption.
 destruct (Z.compare_spec (N.fkey a) (N.fkey b)).
 all: repeat match goal with
 | |-context[Z.ltb ?x ?y] => destruct (Z.ltb_spec x y);try lia
 end.
 all: try (split;reflexivity).
 destruct (Z.eqb_spec (N.fkey a) 0);destruct (N.fsgn a);try (split;reflexivity).
 all: assert (a=b) by (eapply key_nonzero_injective;eassumption);subst;split;reflexivity.
Qed.
Print Assumptions minmax_nonnan.
Lemma quiet_range : forall x,0<=x<4294967296 ->0<=N.quiet x<4294967296.
Proof.
 intros x Hx;unfold N.quiet. destruct (N.fman x <?4194304) eqn:E;[|assumption].
 apply Z.ltb_lt in E. unfold N.fman in E.
 pose proof (Z.div_mod x 8388608 ltac:(lia)).
 pose proof (Z.mod_pos_bound x 8388608 ltac:(lia)).
 assert (x/8388608<512) by (apply Z.div_lt_upper_bound;lia). lia.
Qed.
Lemma procnan_range : forall a b r,
 0<=a<4294967296 ->0<=b<4294967296 ->N.nl_procnan a b=Some r ->0<=r<4294967296.
Proof.
 intros a b r Ha Hb H;unfold N.nl_procnan in H.
 destruct (N.issnan a);[inversion H;subst;apply quiet_range;assumption|].
 destruct (N.issnan b);[inversion H;subst;apply quiet_range;assumption|].
 destruct (N.isnan a);[inversion H;subst;assumption|].
 destruct (N.isnan b);[inversion H;subst;assumption|discriminate].
Qed.
Lemma minmax_range : forall a b,
 0<=a<4294967296 ->0<=b<4294967296 ->
 (0<=N.nl_fmax a b<4294967296 /\ 0<=N.nl_fmin a b<4294967296).
Proof.
 intros a b Ha Hb;unfold N.nl_fmax,N.nl_fmin.
 destruct (N.nl_procnan a b) as [r|] eqn:E.
 - split;exact (procnan_range a b r Ha Hb E).
 - repeat match goal with |-context[if ?c then _ else _] =>destruct c end;tauto.
Qed.
Lemma minmax_nan : forall a b,
 0<=a ->0<=b ->(N.isnan a=true \/ N.isnan b=true) ->
 R.isnan32(N.nl_fmax a b)=true /\ R.isnan32(N.nl_fmin a b)=true.
Proof.
 intros a b Ha Hb H;unfold N.nl_fmax,N.nl_fmin.
 destruct (N.nl_procnan a b) as [r|] eqn:E.
 - pose proof (procnan_some a b r Ha Hb E);tauto.
 - unfold N.nl_procnan in E.
   destruct (N.issnan a);try discriminate E.
   destruct (N.issnan b);try discriminate E.
   destruct (N.isnan a);try discriminate E.
   destruct (N.isnan b);try discriminate E.
   intuition discriminate.
Qed.
Lemma minmax_nonnan_results : forall a b,
 0<=a ->0<=b ->N.isnan a=false ->N.isnan b=false ->
 N.isnan(N.nl_fmax a b)=false /\ N.isnan(N.nl_fmin a b)=false.
Proof.
 intros a b Ha Hb Na Nb;unfold N.nl_fmax,N.nl_fmin.
 rewrite procnan_none by assumption.
 repeat match goal with |-context[if ?c then _ else _] =>destruct c end;tauto.
Qed.
Lemma ne_self_nan : forall x,0<=x<4294967296 ->
 R.rv_fne x x=if R.isnan32 x then 1 else 0.
Proof.
 intros x Hx.
 pose proof (ClassifyBridge.decode_classification x Hx) as [Ca _].
 unfold R.rv_fne,R.rv_feq.
 rewrite <-nan_tests_same by lia. rewrite Ca.
 unfold Binary.Bcompare,BinarySingleNaN.Bcompare.
 destruct (R.of32 x) as [s|s|s p Hp|s m e He];
 cbn [Binary.B2BSN BinarySingleNaN.B2SF Binary.is_nan SpecFloat.SFcompare];try reflexivity.
 - destruct s;reflexivity.
 - destruct s;cbn [SpecFloat.SFcompare];rewrite Z.compare_refl,Pos.compare_refl;reflexivity.
Qed.
Lemma neon_clamp_any_nan : forall x lo hi,
 0<=x<4294967296 ->0<=lo<4294967296 ->0<=hi<4294967296 ->
 (N.isnan x=true \/ N.isnan lo=true \/ N.isnan hi=true) ->
 R.isnan32 (N.nl_fmin (N.nl_fmax x lo) hi)=true.
Proof.
 intros x lo hi Hx Hl Hh Hn.
 pose proof (minmax_range x lo Hx Hl) as [Hr _].
 assert (Hn':N.isnan(N.nl_fmax x lo)=true \/ N.isnan hi=true).
 { destruct Hn as [Hn|[Hn|Hn]].
   - left. rewrite nan_tests_same by lia.
     exact (proj1 (minmax_nan x lo ltac:(lia) ltac:(lia) (or_introl Hn))).
   - left. rewrite nan_tests_same by lia.
     exact (proj1 (minmax_nan x lo ltac:(lia) ltac:(lia) (or_intror Hn))).
   - right;assumption. }
 exact (proj2 (minmax_nan (N.nl_fmax x lo) hi ltac:(lia) ltac:(lia) Hn')).
Qed.
Theorem clamp_repair_bridge : forall x lo hi,
 0<=x<4294967296 ->0<=lo<4294967296 ->0<=hi<4294967296 ->
 lane_related (N.nl_fmin (N.nl_fmax x lo) hi) (fixed_clamp x lo hi).
Proof.
 intros x lo hi Hx Hl Hh.
 assert (Nx:N.isnan x=R.isnan32 x) by (apply nan_tests_same;lia).
 assert (Nl:N.isnan lo=R.isnan32 lo) by (apply nan_tests_same;lia).
 assert (Nh:N.isnan hi=R.isnan32 hi) by (apply nan_tests_same;lia).
 unfold fixed_clamp. rewrite ne_self_nan by assumption.
 destruct (R.isnan32 hi) eqn:Hi.
 { right;split;[apply neon_clamp_any_nan;try assumption;right;right;congruence|assumption]. }
 destruct (R.isnan32 lo) eqn:Lo.
 { right;split;[apply neon_clamp_any_nan;try assumption;right;left;congruence|assumption]. }
 destruct (R.isnan32 x) eqn:X.
 { right;split;[apply neon_clamp_any_nan;try assumption;left;congruence|assumption]. }
 cbn [Z.eqb].
 assert (Na:N.isnan x=false) by congruence.
 assert (Nb:N.isnan lo=false) by congruence.
 assert (Nc:N.isnan hi=false) by congruence.
 pose proof (minmax_nonnan x lo Hx Hl Na Nb) as [Emax _].
 pose proof (minmax_nonnan_results x lo ltac:(lia) ltac:(lia) Na Nb) as [Hmax _].
 pose proof (minmax_range x lo Hx Hl) as [Rmax _].
 pose proof (minmax_nonnan (N.nl_fmax x lo) hi Rmax Hh Hmax Nc) as [_ Emin].
 rewrite Emin,Emax.
 left. unfold fp32_eq,fp32_compare.
 rewrite bcompare_key.
 - rewrite Z.compare_refl;reflexivity.
 - rewrite <-Emax,<-Emin. exact (proj2 (minmax_range (N.nl_fmax x lo) hi Rmax Hh)).
 - rewrite <-Emax,<-Emin. exact (proj2 (minmax_range (N.nl_fmax x lo) hi Rmax Hh)).
 - rewrite <-Emax,<-Emin. exact (proj2 (minmax_nonnan_results (N.nl_fmax x lo) hi ltac:(lia) ltac:(lia) Hmax Nc)).
 - rewrite <-Emax,<-Emin. exact (proj2 (minmax_nonnan_results (N.nl_fmax x lo) hi ltac:(lia) ltac:(lia) Hmax Nc)).
Qed.
Print Assumptions ne_self_nan.
Print Assumptions clamp_repair_bridge.
Lemma minmax_keys : forall a b,
 N.isnan a=false ->N.isnan b=false ->
 N.fkey(N.nl_fmax a b)=Z.max(N.fkey a)(N.fkey b) /\
 N.fkey(N.nl_fmin a b)=Z.min(N.fkey a)(N.fkey b).
Proof.
 intros a b Na Nb. unfold N.nl_fmax,N.nl_fmin. rewrite procnan_none by assumption.
 destruct (Z.ltb_spec (N.fkey a) (N.fkey b)).
 - rewrite Z.max_r,Z.min_l by lia;split;reflexivity.
 - destruct (Z.ltb_spec (N.fkey b) (N.fkey a)).
   + rewrite Z.max_l,Z.min_r by lia;split;reflexivity.
   + assert (E:N.fkey a=N.fkey b) by lia.
     rewrite Z.max_l,Z.min_l by lia.
     destruct (N.fkey a =?0);destruct (N.fsgn a);split;congruence.
Qed.
Definition neon_clamp x lo hi := N.nl_fmin (N.nl_fmax x lo) hi.
Lemma neon_clamp_range : forall x lo hi,
 0<=x<4294967296 ->0<=lo<4294967296 ->0<=hi<4294967296 ->
 0<=neon_clamp x lo hi<4294967296.
Proof. intros;apply (proj2 (minmax_range _ _ (proj1 (minmax_range _ _ H H0)) H1)). Qed.
Theorem neon_clamp_congruent : forall x y lo hi,
 0<=x<4294967296 ->0<=y<4294967296 ->0<=lo<4294967296 ->0<=hi<4294967296 ->
 lane_related x y ->lane_related (neon_clamp x lo hi) (neon_clamp y lo hi).
Proof.
 intros x y lo hi Hx Hy Hl Hh Hrel.
 destruct (N.isnan lo) eqn:Nl.
 { right;split;apply neon_clamp_any_nan;try assumption;tauto. }
 destruct (N.isnan hi) eqn:Nh.
 { right;split;apply neon_clamp_any_nan;try assumption;tauto. }
 destruct Hrel as [E|[Nx Ny]].
 2: { right;split;apply neon_clamp_any_nan;try assumption;left;
      rewrite nan_tests_same by lia;assumption. }
 pose proof (ObservationFacts.numeric_eq_not_nan (R.of32 x) (R.of32 y) E) as [Nx Ny].
 pose proof (ClassifyBridge.decode_classification x Hx) as [Cx _].
 pose proof (ClassifyBridge.decode_classification y Hy) as [Cy _].
 assert (Px:N.isnan x=false) by congruence.
 assert (Py:N.isnan y=false) by congruence.
 assert (K:N.fkey x=N.fkey y).
 { unfold fp32_eq,fp32_compare in E. rewrite bcompare_key in E by assumption.
   injection E as E;apply Z.compare_eq_iff;assumption. }
 pose proof (minmax_range x lo Hx Hl) as [Rx _].
 pose proof (minmax_range y lo Hy Hl) as [Ry _].
 pose proof (minmax_nonnan_results x lo ltac:(lia) ltac:(lia) Px Nl) as [NNx _].
 pose proof (minmax_nonnan_results y lo ltac:(lia) ltac:(lia) Py Nl) as [NNy _].
 pose proof (minmax_nonnan_results (N.nl_fmax x lo) hi ltac:(lia) ltac:(lia) NNx Nh) as [_ NCx].
 pose proof (minmax_nonnan_results (N.nl_fmax y lo) hi ltac:(lia) ltac:(lia) NNy Nh) as [_ NCy].
 left;unfold fp32_eq,fp32_compare.
 rewrite bcompare_key;try (apply neon_clamp_range;assumption);try assumption.
 - unfold neon_clamp.
   rewrite (proj2 (minmax_keys _ _ NNx Nh)),(proj2 (minmax_keys _ _ NNy Nh)),
    (proj1 (minmax_keys _ _ Px Nl)),(proj1 (minmax_keys _ _ Py Nl)),K,Z.compare_refl;reflexivity.
Qed.
Print Assumptions neon_clamp_congruent.
Lemma rvv_minmax_range : forall a b,
 0<=a<4294967296 ->0<=b<4294967296 ->
 0<=R.rv_fmax a b<4294967296 /\ 0<=R.rv_fmin a b<4294967296.
Proof.
 intros a b Ha Hb;unfold R.rv_fmax,R.rv_fmin.
 destruct (R.isnan32 a),(R.isnan32 b);try (split;assumption);try (split;unfold R.cnan_bits;lia).
 destruct (Binary.Bcompare 24 128 (R.of32 a) (R.of32 b)) as [[| |]|];
 destruct (R.sign32 a);split;assumption.
Qed.
Lemma fixed_clamp_range : forall x lo hi,
 0<=x<4294967296 ->0<=lo<4294967296 ->0<=hi<4294967296 ->
 0<=fixed_clamp x lo hi<4294967296.
Proof.
 intros x lo hi Hx Hl Hh;unfold fixed_clamp.
 destruct (R.isnan32 hi), (R.isnan32 lo);try assumption.
 destruct (Z.eqb (R.rv_fne x x) 0);try assumption.
 apply (proj2 (rvv_minmax_range _ _ (proj1 (rvv_minmax_range _ _ Hx Hl)) Hh)).
Qed.
Print Assumptions fixed_clamp_range.
