From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From FloatIndirect Require Import InputMapping.
From C03Gemm Require Import VectorModel GemmModel PackedFacts PackedHeap.
Require Import IgemmModel.
Require Import C03IgemmSupport.PackedLoad C03IgemmSupport.InputBroadcastTotal.
Local Open Scope Z_scope.
Lemma packed_single_fma n depth b idx K zero off entries refs blocks e d W M C Y R:
 0<n ->0<K ->depth=K*Zlength refs ->input_mapping K zero off entries refs blocks ->
 0<=e<Zlength refs ->0<=d<K ->0<=b<panel_count n ->0<=idx ->idx+4<=8 ->
 packed_wf n depth W M ->
 acc_vec n depth (e*K+d) (8*b+idx) (flat_inputs blocks refs K) W C ->
 n_vld1q_f32_part_rel idx (Znth(b*(depth+1)+1+(e*K+d))M 0)
 (sublist(8*(b*(depth+1)+1+(e*K+d)))(8*(b*(depth+1)+1+(e*K+d))+Znth(b*(depth+1)+1+(e*K+d))M 0)W) Y ->
 n_vfmaq_f32_rel C (n_vld1q_dup_f32(win_get d 1(input_window blocks refs K e))) Y R ->
 acc_vec n depth (e*K+d+1)(8*b+idx)(flat_inputs blocks refs K)W R.
Proof.
 intros HN HK HD HM HE Hdd HB HI HI4 HW HA HL HF.
 assert(Hindex:0<=e*K+d<depth)by nia.
 pose proof(packed_weight_vec n depth b (e*K+d) idx W M Y HN ltac:(nia) HB Hindex HI HI4 HW HL)as HY.
 pose proof(loaded_single_broadcast_total(input_window blocks refs K e)d ltac:(lia))as HX.
 rewrite <-(flat_input_bits K zero off entries refs blocks e d HK HM HE Hdd)in HX.
 eapply vfma_acc_vec;[lia|exact HA|exact HX|exact HY|exact HF].
Qed.
Lemma quotient_advance total todo width:
 0<=total-todo ->0<width ->
 (total-(todo-width))÷width=(total-todo)÷width+1.
Proof.
 intros;rewrite !Z.quot_div_nonneg by lia.
 replace(total-(todo-width))with(total-todo+1*width)by ring.
 rewrite Z.div_add by lia;lia.
Qed.
