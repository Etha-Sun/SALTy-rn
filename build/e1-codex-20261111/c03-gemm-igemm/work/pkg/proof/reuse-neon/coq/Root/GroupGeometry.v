From Coq Require Import ZArith Lia.
Require Import PackedGeometry.
Local Open Scope Z_scope.
Lemma positive_scale_interval : forall b p scale,
 0<=b<p ->0<scale ->0<=b*scale<p*scale.
Proof.
 intros b p scale HB HS.
 assert(HL:0<=b*scale) by (apply Z.mul_nonneg_nonneg;lia).
 assert(HG:0<(p-b)*scale) by (apply Z.mul_pos_pos;lia).
 split;nia.
Qed.
Lemma bias_group_C : forall n nc total,
 0<nc ->nc<=n ->0<=total ->
 0<=Z.quot(n-nc)8*(Z.quot total 4+1)<Z.quot(n+7)8*(Z.quot total 4+1).
Proof.
 intros n nc total Hnc HN HK.
 pose proof(active_panel_C n nc Hnc HN) as HB.
 assert(HKQ:0<=Z.quot total 4).
 { rewrite Z.quot_div_nonneg by lia. apply Z.div_pos;lia. }
 apply positive_scale_interval;[exact HB|lia].
Qed.
Lemma group_count_positive_C : forall n total,
 0<n ->4<=total ->0<Z.quot(n+7)8*(Z.quot total 4+1).
Proof.
 intros n total HN HK. pose proof(bias_group_C n n total HN (Z.le_refl n) ltac:(lia)) as HB.
 rewrite Z.sub_diag,Z.quot_0_l,Z.mul_0_l in HB by lia. exact(proj2 HB).
Qed.
Lemma panel_group_item : forall p K b d step,
 0<=b<p ->0<=d ->0<=step ->d+step+1<=K ->
 0<=b*(K+1)+1+d+step<p*(K+1).
Proof.
 intros p K b d step HB HD HS HK.
 pose proof(padded_panel_interval p K b (8*(1+d+step)) 8 HB
  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [HL HU].
 split;nia.
Qed.
Lemma weight_group_C : forall n nc total todo step,
 0<nc ->nc<=n ->0<=todo ->todo<=total ->
 Z.rem total 4=0 ->Z.rem todo 4=0 ->0<=step ->4*(step+1)<=todo ->
 0<=Z.quot(n-nc)8*(Z.quot total 4+1)+1+Z.quot(total-todo)4+step<
 Z.quot(n+7)8*(Z.quot total 4+1).
Proof.
 intros n nc total todo step Hnc HN HR HRT HT HRM HS HB.
 pose proof(active_panel_C n nc Hnc HN) as HP.
 pose proof(depth_cursor_C total todo (step+1) HR HRT HT HRM HB) as [HD [HK HE]].
 apply panel_group_item;[exact HP|exact HD|exact HS|lia].
Qed.
Lemma byte_delta_C : forall total todo,
 0<=todo ->todo<=total ->Z.rem total 4=0 ->Z.rem todo 4=0 ->
 total-todo=4*Z.quot(total-todo)4.
Proof.
 intros total todo HR HT HTM HRM.
 exact(proj2(proj2(depth_cursor_C total todo 0 HR HT HTM HRM HR))).
Qed.
Lemma weight_address_C : forall base total todo b step idx,
 0<=todo ->todo<=total ->Z.rem total 4=0 ->Z.rem todo 4=0 ->
 base+32*(Z.quot total 4+1)*b+32+8*(total-todo)+4*(8*step+idx)=
 base+32*(b*(Z.quot total 4+1)+1+Z.quot(total-todo)4+step)+4*idx.
Proof.
 intros base total todo b step idx HR HT HTM HRM.
 pose proof(byte_delta_C total todo HR HT HTM HRM) as ED.
 remember (Z.quot(total-todo)4) as d eqn:HD in *.
 clear HD. rewrite ED. ring.
Qed.
Set Printing All.
Print Assumptions positive_scale_interval.
Print Assumptions bias_group_C.
Print Assumptions group_count_positive_C.
Print Assumptions panel_group_item.
Print Assumptions weight_group_C.
Print Assumptions byte_delta_C.
Print Assumptions weight_address_C.
