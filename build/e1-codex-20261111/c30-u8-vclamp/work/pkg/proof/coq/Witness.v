From Coq Require Import ZArith Lia.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Definition c30_minvl (N a:Z) := Z.min a N.
Lemma c30_minvl_ok : forall N, 0 < N -> vsl_ok N (c30_minvl N).
Proof.
 intros N HN a Ha. unfold c30_minvl,vsetvl_rel.
 destruct (Z_le_dec a N).
 - left. rewrite Z.min_l by lia. lia.
 - rewrite Z.min_r by lia.
   destruct (Z_lt_dec a (2*N));[right;left|right;right];lia.
Qed.
Print Assumptions c30_minvl_ok.

Definition c30_zeros : list Z := 0 :: nil.

From Coq Require Import String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPredxnn_u8_minmax_params (p:Z) : Assertion :=
 &(p # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min") # UInt |->_ **
 &(p # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max") # UInt |->_ .
