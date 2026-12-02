From Coq Require Import ZArith Lia.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Definition c29_minvl (N a:Z) := Z.min a N.
Lemma c29_minvl_ok : forall N, 0 < N -> vsl_ok N (c29_minvl N).
Proof.
 intros N HN a Ha. unfold c29_minvl,vsetvl_rel.
 destruct (Z_le_dec a N).
 - left. rewrite Z.min_l by lia. lia.
 - rewrite Z.min_r by lia.
   destruct (Z_lt_dec a (2*N));[right;left|right;right];lia.
Qed.
Print Assumptions c29_minvl_ok.

Definition c29_zeros : list Z := 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: nil.

From Coq Require Import String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPredxnn_s8_minmax_params (p:Z) : Assertion :=
 &(p # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "min") # Int |->_ **
 &(p # "xnn_s8_minmax_params" ->ₛ "scalar" .ₛ "max") # Int |->_ .
