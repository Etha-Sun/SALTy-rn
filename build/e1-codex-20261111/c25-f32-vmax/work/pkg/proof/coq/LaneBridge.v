From Coq Require Import ZArith Bool Lia List.
From SimpleC.SL Require Import FloatLib.
From Flocq Require Import IEEE754.Binary.
Require Import VektoRvv.RvvModel VektoRvv.RvvNan NeonLib.NeonLib.
From C25 Require Import FloatBridge CompareBridge.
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

Lemma original_nan_counterexample :
 N.nl_fmax 2143363909 1065353216 = 2143363909 /\
 R.rv_fmax 2143363909 1065353216 = 1065353216.
Proof. vm_compute. split; reflexivity. Qed.
Print Assumptions original_nan_counterexample.
