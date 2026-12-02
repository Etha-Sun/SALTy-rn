From Coq Require Import ZArith Bool Lia.
From SimpleC.SL Require Import FloatLib.
From Flocq Require Import IEEE754.Binary.
Require Import VektoRvv.RvvModel VektoRvv.RvvNan NeonLib.NeonLib.
Require Import Observation ObservationFacts ClassifyBridge CompareBridge FloatBridge.
Module R := VektoRvv.RvvModel.
Module RN := VektoRvv.RvvNan.
Module N := NeonLib.NeonLib.
Local Open Scope Z_scope.
Lemma lane_numeric_or_nan_cases : forall a b,
 0<=a<4294967296 ->0<=b<4294967296 ->lane_related a b ->
 a=b \/ ((a=0 \/ a=2147483648) /\ (b=0 \/ b=2147483648)) \/
 (R.isnan32 a=true /\ R.isnan32 b=true).
Proof.
 intros a b Ha Hb [E|H];[|tauto].
 pose proof (numeric_eq_not_nan (R.of32 a) (R.of32 b) E) as [Na Nb].
 pose proof (decode_classification a Ha) as [Ca _].
 pose proof (decode_classification b Hb) as [Cb _].
 assert (Pa:N.isnan a=false) by congruence.
 assert (Pb:N.isnan b=false) by congruence.
 unfold fp32_eq,fp32_compare in E.
 rewrite bcompare_key in E by assumption. injection E as E.
 apply Z.compare_eq_iff in E.
 destruct (Z.eq_dec (N.fkey a) 0) as [Ez|Ez].
 - right;left;split;apply key_zero_bits;try assumption;congruence.
 - left;eapply key_nonzero_injective;eassumption.
Qed.
Lemma lane_related_transitive : forall a b c,
 0<=a<4294967296 ->0<=b<4294967296 ->0<=c<4294967296 ->
 lane_related a b ->lane_related b c ->lane_related a c.
Proof.
 intros a b c Ha Hb Hc [Hab|[Na Nb]] [Hbc|[Nb' Nc]].
 - left;eapply numeric_eq_transitive;eassumption.
 - pose proof (numeric_eq_not_nan (R.of32 a) (R.of32 b) Hab) as [_ H].
   pose proof (RN.isnan32_is_nan b ltac:(lia) Nb');congruence.
 - pose proof (numeric_eq_not_nan (R.of32 b) (R.of32 c) Hbc) as [H _].
   pose proof (RN.isnan32_is_nan b ltac:(lia) Nb);congruence.
 - right;auto.
Qed.
Print Assumptions lane_numeric_or_nan_cases.
Print Assumptions lane_related_transitive.
