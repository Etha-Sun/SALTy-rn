From Coq Require Import ZArith Lia.
From C03GemmGeometry Require Import FullModel.
Local Open Scope Z_scope.
Lemma padded_panel_interval : forall p K b inner width,
 0<=b<p ->0<=K ->0<=inner ->0<=width ->inner+width<=8*(K+1) ->
 0<=8*(K+1)*b+inner /\
 8*(K+1)*b+inner+width<=8*p*(K+1).
Proof.
 intros p K b inner width HB HK HI HW HE.
 assert(HP:0<=8*(K+1)) by lia.
 assert(HB0:0<=8*(K+1)*b) by (apply Z.mul_nonneg_nonneg;lia).
 assert(HS:8*(K+1)*(b+1)<=8*(K+1)*p).
 { apply Z.mul_le_mono_nonneg_l;lia. }
 replace (8*(K+1)*(b+1)) with (8*(K+1)*b+8*(K+1)) in HS by ring.
 replace (8*p*(K+1)) with (8*(K+1)*p) by ring.
 split;lia.
Qed.
Lemma active_panel_C : forall n nc,
 0<nc ->nc<=n ->
 0<=Z.quot(n-nc)8<Z.quot(n+7)8.
Proof.
 intros n nc Hnc Hn.
 repeat rewrite Z.quot_div_nonneg by lia.
 pose proof(column_to_panel n (n-nc) ltac:(lia) ltac:(lia)) as [HB _].
 exact HB.
Qed.
Lemma depth_cursor_C : forall total todo steps,
 0<=todo ->todo<=total ->Z.rem total 4=0 ->Z.rem todo 4=0 ->4*steps<=todo ->
 0<=Z.quot(total-todo)4 /\
 Z.quot(total-todo)4+steps<=Z.quot total 4 /\
 total-todo=4*Z.quot(total-todo)4.
Proof.
 intros total todo steps Hr Hrt Ht Hrem HS.
 rewrite Z.rem_mod_nonneg in Ht,Hrem by lia.
 repeat rewrite Z.quot_div_nonneg by lia.
 assert(HD:(total-todo) mod 4=0) by (rewrite Zminus_mod,Ht,Hrem;reflexivity).
 pose proof(Z.div_mod total 4 ltac:(lia)) as ET.
 pose proof(Z.div_mod (total-todo) 4 ltac:(lia)) as ED.
 rewrite Ht in ET. rewrite HD in ED. repeat split;lia.
Qed.
Lemma packed_pointer_interval_C : forall base p K b inner width,
 0<=b<p ->0<=K ->0<=inner ->0<=width ->inner+width<=8*(K+1) ->
 let idx:=8*(K+1)*b+inner in
 0<=Z.quot(base+4*idx-base)4 /\
 Z.quot(base+4*idx-base)4+width<=8*p*(K+1) /\
 base+4*idx=base+Z.quot(base+4*idx-base)4*4.
Proof.
 intros base p K b inner width HB HK HI HW HE idx.
 pose proof(padded_panel_interval p K b inner width HB HK HI HW HE) as [HL HU].
 change (0<=idx) in HL. change (idx+width<=8*p*(K+1)) in HU.
 replace (base+4*idx-base) with (idx*4) by ring.
 rewrite Z.quot_div_nonneg by lia. rewrite Z.div_mul by lia.
 repeat split;lia.
Qed.
Set Printing All.
Print Assumptions padded_panel_interval.
Print Assumptions active_panel_C.
Print Assumptions depth_cursor_C.
Print Assumptions packed_pointer_interval_C.

From AUXLib Require Import ListLib.
From C03Gemm Require Import PackedHeap.
Require Import C03Msg30Support.WeightBounds.
Lemma rem16_mod8 : forall x, 0<=x -> Z.rem x 16=0 -> x mod 8=0.
Proof. intros x HX HR;pose proof(Z.quot_rem x 16 ltac:(lia))as E;rewrite HR in E.
 replace x with ((2*(x÷16))*8) by lia;apply Z.mod_mul;lia. Qed.
Lemma gemm_group_read_bounds : forall n c kc k j off,
 0<c<=n ->0<=j ->8*j<c ->Z.rem(n-c)16=0 ->
 0<=k<=kc ->Z.rem kc 4=0 ->Z.rem k 4=0 ->0<=off ->4*(off+1)<=k ->
 0<=((n-c)÷8+j)*(kc÷4+1)+1+(kc-k)÷4+off<((n+7)÷8)*(kc÷4+1).
Proof.
 intros n c kc k j off HC HJ HJC HA HK HKA HKR HO HS.
 pose proof(depth_cursor_C kc k (off+1) ltac:(lia) ltac:(lia) HKA HKR HS)as[HD[HU HE]].
 pose proof(group_offset_bounds n c j (kc÷4) (1+(kc-k)÷4+off) HC HJ HJC (rem16_mod8 (n-c) ltac:(lia) HA) ltac:(apply Z.quot_pos;lia) ltac:(lia))as HG.
 replace (((n-c)÷8+j)*(kc÷4+1)+1+(kc-k)÷4+off) with (((n-c)÷8+j)*(kc÷4+1)+(1+(kc-k)÷4+off)) by ring;exact HG.
Qed.
Lemma gemm_group_read_prefix : forall n c kc k j off W M vl,
 0<c<=n ->0<=j ->8*j<c ->Z.rem(n-c)16=0 ->
 0<=k<=kc ->Z.rem kc 4=0 ->Z.rem k 4=0 ->0<=off ->4*(off+1)<=k ->
 packed_wf n (kc÷4) W M ->0<=vl<=8 ->8*j+vl<=c ->
 vl<=Znth(((n-c)÷8+j)*(kc÷4+1)+1+(kc-k)÷4+off) M 0.
Proof.
 intros n c kc k j off W M vl HC HJ HJC HA HK HKA HKR HO HS WF HV HW.
 pose proof(depth_cursor_C kc k (off+1) ltac:(lia) ltac:(lia) HKA HKR HS)as[HD[HU HE]].
 pose proof(group_offset_prefix n c j (kc÷4) (1+(kc-k)÷4+off) W M vl HC HJ HJC (rem16_mod8 (n-c) ltac:(lia) HA) ltac:(apply Z.quot_pos;lia) ltac:(lia) WF HV HW)as HG.
 replace (((n-c)÷8+j)*(kc÷4+1)+1+(kc-k)÷4+off) with (((n-c)÷8+j)*(kc÷4+1)+(1+(kc-k)÷4+off)) by ring;exact HG.
Qed.
Print Assumptions rem16_mod8.
Print Assumptions gemm_group_read_bounds.
Print Assumptions gemm_group_read_prefix.
