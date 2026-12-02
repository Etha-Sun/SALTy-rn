From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib.
Require Import KernelMemoryFacts NeonControlFacts NeonPointerFacts NeonIterationFacts NeonKernelFacts NeonGroupFacts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix e1_inputs e1_zero UIntArray.full IntArray.full UShortArray.full UCharArray.full CharArray.full.
Require Import NeonInitFacts.
Local Transparent e1_inputs.
Lemma full_batch_cb_zero : forall r cb,
 252<r -> -6<=cb<=0 -> Z.rem(e1_min252 r-cb)7=0 ->cb=0.
Proof.
 intros r cb Hr Hcb H;unfold e1_min252 in H;rewrite Z.min_r in H by lia.
 rewrite Z.rem_mod_nonneg in H by lia.
 pose proof(Z.div_mod(252-cb)7 ltac:(lia));rewrite H in H0;lia.
Qed.
Lemma proof_of_test_neon_entail_wit_12_2 : test_neon_entail_wit_12_2.
Proof.
unfold test_neon_entail_wit_12_2;left;intros.
match goal with H:e1_inputs ?m _ _ _ _ |- _=>rename m into MemData end.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;rewrite ?local_field_address.
prop_apply(rd_mem_range MemData). Intros_p HB.
pose proof(e1_min252_range r ltac:(lia))as CapRange.
assert(Ret:retval=Z.max 0(r-252)).
{ destruct(Z_le_gt_dec r 252);[rewrite Z.max_l by lia|rewrite Z.max_r by lia];lia. }
assert(P252:Z.modulo(rows_pre-r)252=0).
{ match goal with H:Z.rem(rows_pre-r)252=0 |- _=>rewrite Z.rem_mod_nonneg in H by lia;exact H end. }
pose proof(e1_progress_step rows_pre r ltac:(lia)(or_intror P252))as NewProgress.
rewrite Ret.
rewrite e1_done_finish by lia.
rewrite !neon_v16_low,!neon_v16_high.
replace((channels_pre-channels+0)+4)with(channels_pre-channels+4)in * by ring.
replace((channels_pre-channels+8)+4)with(channels_pre-channels+12)in * by ring.
pose proof(neon_v32_batch MemData input_pre input_stride_pre(channels_pre-channels+0)(rows_pre-r)(e1_min252 r)
 ltac:(lia) ltac:(lia))as B0.
assert(HB0:forall j rr,0<=j<4 ->0<=rr<e1_min252 r ->
 -128<=rd_get MemData(input_pre+(rows_pre-r+rr)*input_stride_pre+(channels_pre-channels+0+j))<=127).
{ intros j rr Hj HR;apply HB;match goal with H:e1_inputs MemData input_pre rows_pre channels_pre input_stride_pre |- _=>apply H;lia end. }
specialize(B0 HB0);rewrite <- (e1_rows_step rows_pre r ltac:(lia))in B0;rewrite B0.
pose proof(neon_v32_batch MemData input_pre input_stride_pre(channels_pre-channels+4)(rows_pre-r)(e1_min252 r)
 ltac:(lia) ltac:(lia))as B4.
assert(HB4:forall j rr,0<=j<4 ->0<=rr<e1_min252 r ->
 -128<=rd_get MemData(input_pre+(rows_pre-r+rr)*input_stride_pre+(channels_pre-channels+4+j))<=127).
{ intros j rr Hj HR;apply HB;match goal with H:e1_inputs MemData input_pre rows_pre channels_pre input_stride_pre |- _=>apply H;lia end. }
specialize(B4 HB4);rewrite <- (e1_rows_step rows_pre r ltac:(lia))in B4;rewrite B4.
pose proof(neon_v32_batch MemData input_pre input_stride_pre(channels_pre-channels+8)(rows_pre-r)(e1_min252 r)
 ltac:(lia) ltac:(lia))as B8.
assert(HB8:forall j rr,0<=j<4 ->0<=rr<e1_min252 r ->
 -128<=rd_get MemData(input_pre+(rows_pre-r+rr)*input_stride_pre+(channels_pre-channels+8+j))<=127).
{ intros j rr Hj HR;apply HB;match goal with H:e1_inputs MemData input_pre rows_pre channels_pre input_stride_pre |- _=>apply H;lia end. }
specialize(B8 HB8);rewrite <- (e1_rows_step rows_pre r ltac:(lia))in B8;rewrite B8.
pose proof(neon_v32_batch MemData input_pre input_stride_pre(channels_pre-channels+12)(rows_pre-r)(e1_min252 r)
 ltac:(lia) ltac:(lia))as B12.
assert(HB12:forall j rr,0<=j<4 ->0<=rr<e1_min252 r ->
 -128<=rd_get MemData(input_pre+(rows_pre-r+rr)*input_stride_pre+(channels_pre-channels+12+j))<=127).
{ intros j rr Hj HR;apply HB;match goal with H:e1_inputs MemData input_pre rows_pre channels_pre input_stride_pre |- _=>apply H;lia end. }
specialize(B12 HB12);rewrite <- (e1_rows_step rows_pre r ltac:(lia))in B12;rewrite B12.
assert(Advance:forall j p,0<=j<=6 ->
 e1_inner_gate r current_batch p(e1_u64(input+(rows_pre-r+(e1_min252 r-current_batch)+j)*input_stride_pre)) ->
 e1_ptr_gate (Z.max 0(r-252)) p(e1_u64(input+(rows_pre-Z.max 0(r-252)+j)*input_stride_pre))).
{ intros j p Hj HP;destruct(Z_le_gt_dec r 252).
 - rewrite Z.max_l by lia;unfold e1_ptr_gate;left;reflexivity.
 - rewrite Z.max_r by lia.
   assert(CB:current_batch=0).
   { apply(full_batch_cb_zero r current_batch);[lia|lia|assumption]. }
   unfold e1_ptr_gate;right;unfold e1_inner_gate in HP;destruct HP as[[? ?]|HP];[lia|].
   unfold e1_min252 in HP;rewrite Z.min_r in HP by lia;rewrite CB in HP.
   replace(rows_pre-(r-252)+j)with(rows_pre-r+(252-0)+j)by ring;exact HP.
}
andp_assoc_change.
repeat(eapply coq_prop_andp_right;[|first[reflexivity|assumption|lia|apply Advance;[lia|assumption]]]).
sepcon_assoc_change;cancel;entailer_with ltac:(lia).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_12_2.
