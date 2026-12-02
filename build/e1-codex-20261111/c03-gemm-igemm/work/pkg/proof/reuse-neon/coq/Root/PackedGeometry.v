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
