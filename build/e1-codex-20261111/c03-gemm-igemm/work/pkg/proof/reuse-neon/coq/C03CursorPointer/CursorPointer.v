From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import IntLib Mem SeparationLogic.
From C03DetArith Require Import CArithmetic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Lemma row_cursor_capacity : forall base stride rows capacity off width i,
 0<base ->0<=stride ->0<=off ->0<=width ->off+width<=capacity ->0<=i<rows ->
 base+(rows-1)*stride+capacity<=18446744073709551615 ->
 0<=base+i*stride+off /\base+i*stride+off+width<=18446744073709551615.
Proof. intros. nia. Qed.
Lemma u64_input_back : forall ptr base bytes,
 ptr=base+bytes ->0<=base ->0<=bytes ->ptr<=18446744073709551615 ->
 unsigned_last_nbits (unsigned_last_nbits ptr 64-bytes) 64=base.
Proof. intros;rewrite(u64_small ptr) by lia;rewrite u64_small by lia;lia. Qed.
Lemma u64_output_next : forall base off step,
 0<=base ->0<=off ->0<=step ->base+off+step<=18446744073709551615 ->
 unsigned_last_nbits (unsigned_last_nbits(base+off)64+step)64=base+off+step.
Proof. intros;rewrite(u64_small(base+off)) by lia;apply u64_small;lia. Qed.
Lemma panel_next_C : forall n nc,8<=nc ->nc<=n ->Z.rem(n-nc)8=0 ->
 (n-(nc-8))/8=Z.quot(n-nc)8+1 /\(n-(nc-8)) mod 8=0.
Proof.
 intros. rewrite Z.rem_mod_nonneg in H1 by lia.
 rewrite Z.quot_div_nonneg by lia.
 replace(n-(nc-8)) with(1*8+(n-nc)) by ring.
 split.
 - rewrite Z.div_add_l by lia. lia.
 - rewrite Z.add_mod by lia. rewrite H1;reflexivity.
Qed.
Set Printing All.
Print Assumptions row_cursor_capacity.
Print Assumptions u64_input_back.
Print Assumptions u64_output_next.
Print Assumptions panel_next_C.
