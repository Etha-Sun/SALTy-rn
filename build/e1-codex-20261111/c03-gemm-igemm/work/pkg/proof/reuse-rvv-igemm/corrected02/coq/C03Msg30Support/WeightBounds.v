From Coq Require Import ZArith Lia List.
From AUXLib Require Import ListLib.
From C03Gemm Require Import GemmModel PackedHeap.
Require Import C03Msg29bLoadSupport.IgemmLoadBounds.
Local Open Scope Z_scope.
Lemma group_offset_bounds : forall n c j depth t,
 0<c<=n ->0<=j ->8*j<c ->(n-c) mod 8=0 ->0<=depth ->0<=t<=depth ->
 0<=((n-c)÷8+j)*(depth+1)+t<((n+7)÷8)*(depth+1).
Proof.
 intros n c j depth t HC HJ HW HA HD HT.
 pose proof(aligned_remaining_group_bounds n c j depth HC HJ HW HA HD)as HG.
 rewrite(Z.quot_div_nonneg(n-c)8)in * by lia.
 rewrite(Z.quot_div_nonneg(n+7)8)in * by lia.
 pose proof(Z.div_mod(n-c)8 ltac:(lia))as EC.
 pose proof(Z.div_mod(n+7)8 ltac:(lia))as EN.
 pose proof(Z.mod_pos_bound(n+7)8 ltac:(lia))as RN.
 assert((n-c)/8+j<(n+7)/8)by nia. nia.
Qed.
Lemma group_offset_prefix : forall n c j depth t W M vl,
 0<c<=n ->0<=j ->8*j<c ->(n-c) mod 8=0 ->0<=depth ->0<=t<=depth ->
 packed_wf n depth W M ->0<=vl<=8 ->8*j+vl<=c ->
 vl<=Znth(((n-c)÷8+j)*(depth+1)+t) M 0.
Proof.
 intros n c j depth t W M vl HC HJ HW HA HD HT [_ [_ HM]] HV HWidth.
 pose proof(group_offset_bounds n c j depth t HC HJ HW HA HD HT)as HG.
 assert(HG':0<=((n-c)÷8+j)*(depth+1)+t<group_count n depth).
 { unfold group_count,GemmModel.panel_count. rewrite <-(Z.quot_div_nonneg(n+7)8)by lia. exact HG. }
 specialize(HM _ HG'). unfold group_active in HM.
 replace((((n-c)÷8+j)*(depth+1)+t)/(depth+1))with((n-c)÷8+j)in HM.
 2:{ symmetry. rewrite Z.div_add_l by lia. rewrite Z.div_small by lia. lia. }
 rewrite(Z.quot_div_nonneg(n-c)8)in HM by lia.
 rewrite(Z.quot_div_nonneg(n-c)8)by lia.
 pose proof(Z.div_mod(n-c)8 ltac:(lia))as EP.
 assert(vl<=Z.min 8(n-8*((n-c)/8+j)))by(apply Z.min_glb;lia).
 lia.
Qed.
Print Assumptions group_offset_bounds.
Print Assumptions group_offset_prefix.
