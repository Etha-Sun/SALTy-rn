From Coq Require Import ZArith Lia List.
From AUXLib Require Import ListLib.
From C03Gemm Require Import GemmModel PackedHeap.
Local Open Scope Z_scope.
Lemma aligned_remaining_group_bounds : forall n c j depth,
 0<c<=n ->0<=j ->8*j<c ->(n-c) mod 8=0 ->0<=depth ->
 0<=((n-c)÷8+j)*(depth+1)<((n+7)÷8)*(depth+1).
Proof.
 intros n c j depth HC HJ HW HA HD.
 rewrite (Z.quot_div_nonneg (n-c) 8) by lia.
 rewrite (Z.quot_div_nonneg (n+7) 8) by lia.
 pose proof(Z.div_pos(n-c)8 ltac:(lia)ltac:(lia))as HP.
 pose proof(Z.div_mod(n-c)8 ltac:(lia))as EP.
 pose proof(Z.div_mod(n+7)8 ltac:(lia))as EN.
 pose proof(Z.mod_pos_bound(n+7)8 ltac:(lia))as RN.
 assert((n-c)/8+j<(n+7)/8)by nia. nia.
Qed.
Lemma aligned_remaining_prefix : forall n c j depth W M vl,
 0<c<=n ->0<=j ->8*j<c ->(n-c) mod 8=0 ->0<=depth ->
 packed_wf n depth W M ->0<=vl<=8 ->8*j+vl<=c ->
 vl<=Znth(((n-c)÷8+j)*(depth+1)) M 0.
Proof.
 intros n c j depth W M vl HC HJ HW HA HD [_ [_ HM]] HV HWidth.
 pose proof(aligned_remaining_group_bounds n c j depth HC HJ HW HA HD)as HG.
 assert(HG':0<=((n-c)÷8+j)*(depth+1)<group_count n depth).
 { unfold group_count,GemmModel.panel_count. rewrite <-(Z.quot_div_nonneg(n+7)8)by lia. exact HG. }
 specialize(HM _ HG'). unfold group_active in HM.
 rewrite Z.div_mul in HM by lia.
 rewrite(Z.quot_div_nonneg(n-c)8)in HM by lia.
 pose proof(Z.div_mod(n-c)8 ltac:(lia))as EP.
 assert(vl<=Z.min 8(n-8*((n-c)/8+j))).
 { apply Z.min_glb;lia. }
 rewrite(Z.quot_div_nonneg(n-c)8)by lia. lia.
Qed.
Print Assumptions aligned_remaining_group_bounds.
Print Assumptions aligned_remaining_prefix.
