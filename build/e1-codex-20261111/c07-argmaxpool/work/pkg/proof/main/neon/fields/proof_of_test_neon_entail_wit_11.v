From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import NeonAddresses FrameSupport.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked : test_neon_entail_wit_11.
Proof. unfold test_neon_entail_wit_11;right;intros.
 subst. unfold a_counter_ok in *. match goal with H:_ \/_ |- _=>destruct H as[Hbad|Hreg];[lia|]end.
 unfold a_loop_output,a_loop_index.
 assert(Hk:(k =? 0)=false)by(apply Z.eqb_neq;lia);rewrite Hk.
 entailer_with ltac:(lia||assumption).
 all: eapply row_native_offset;[eassumption|lia|apply a_row_valid;lia].
Qed.
