From Coq Require Import ZArith Lia List.
From Qs8Rdsum Require Import NeonState.
Require Import KernelMemoryFacts NeonControlFacts.
Local Open Scope Z_scope.
Definition e1_group_row(M:RDMap)(base stride col start cb j:Z):Z :=
 if Z.ltb j cb then rd_get M(e1_row_address(base+start*stride)stride j col)else 0.
Definition e1_group7(M:RDMap)(base stride col start cb:Z):Z :=
 e1_group_row M base stride col start cb 0+
 e1_group_row M base stride col start cb 1+
 e1_group_row M base stride col start cb 2+
 e1_group_row M base stride col start cb 3+
 e1_group_row M base stride col start cb 4+
 e1_group_row M base stride col start cb 5+
 e1_group_row M base stride col start cb 6.
Lemma e1_group7_column : forall M base stride col start cb,0<=cb ->
 e1_group7 M base stride col start cb=
 e1_range M base stride col start(Z.min cb 7).
Proof.
 intros M base stride col start cb Hcb;destruct(Z_le_gt_dec cb 7).
 - rewrite Z.min_l by lia;assert(cb=0 \/ cb=1 \/ cb=2 \/ cb=3 \/ cb=4 \/ cb=5 \/ cb=6 \/ cb=7)by lia.
   destruct H as[ ->|[->|[->|[->|[->|[->|[->| ->]]]]]]];
   cbv [e1_group7 e1_group_row e1_range e1_sum_rows e1_row_address Z.to_nat Z.of_nat Z.ltb Z.compare Pos.compare Pos.compare_cont Pos.to_nat Pos.of_succ_nat Pos.iter_op Nat.add Pos.succ];ring.
 - unfold e1_group7,e1_group_row;rewrite Z.min_r by lia.
   repeat match goal with |- context[Z.ltb ?j cb]=>replace(Z.ltb j cb)with true by(symmetry;apply Z.ltb_lt;lia)end.
   cbv [e1_range e1_sum_rows e1_row_address Z.to_nat Z.of_nat Pos.to_nat Pos.of_succ_nat Pos.iter_op Nat.add Pos.succ];ring.
Qed.
Lemma e1_done_step7 : forall r cb,0<cb<=e1_min252 r ->
 e1_done r(cb-7)=e1_done r cb+Z.min cb 7.
Proof.
 intros r cb H;unfold e1_done;rewrite(Z.min_r(e1_min252 r)(e1_min252 r-cb))by lia.
 destruct(Z_le_gt_dec cb 7).
 - rewrite(Z.min_l cb 7)by lia;rewrite Z.min_l by lia;lia.
 - rewrite(Z.min_r cb 7)by lia;rewrite Z.min_r by lia;lia.
Qed.
Print Assumptions e1_group7_column.
Print Assumptions e1_done_step7.
