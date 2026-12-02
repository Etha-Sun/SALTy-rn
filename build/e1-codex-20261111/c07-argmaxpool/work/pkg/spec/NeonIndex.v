From Coq Require Import ZArith List Lia.
From ArgmaxPool Require Export NeonMemory NeonAlignment.
From ArgmaxPool Require Import BitPool.
Local Open Scope Z_scope.
Lemma a_index_lane_range : forall E pix base ch active V I j,
 0<=base<env_rows E->0<=j<active->a_regs E pix base ch 9 active V I->0<=N.lane j I<4294967296.
Proof.
 intros E pix base ch active V I j HB HJ HR.
 assert(Hr:0<Z.min(env_rows E)(base+9))by(apply Z.min_glb_lt;lia).
 pose proof(pool_value_valid E pix(ch+j)(Z.min(env_rows E)(base+9))Hr)as HV.
 unfold cell_valid in HV. pose proof(f_equal snd(HR j HJ))as HI;cbn[snd]in HI;rewrite HI;tauto.
Qed.
From ArgmaxPool Require Import FastFrame.
Import ListNotations Snaive_C_Rules64. Local Open Scope sac.
Lemma bytes_as_uint_at : forall p v,isvalidptr_int p ->0<=v<4294967296 ->
 UCharArray.full p 4(word_bytes v)|--UIntArray.full p 1[v].
Proof.
 intros p v HV HR. eapply derivable1_trans.
 - apply _derivable1_andp_intros;[apply pure_right;exact HV|apply derivable1_refl].
 - apply bytes_as_uint;exact HR.
Qed.
