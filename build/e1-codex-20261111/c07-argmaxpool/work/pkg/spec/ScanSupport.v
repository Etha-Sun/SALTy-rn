From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Export FrameSupport.
From VektoRvv Require Import RvvModel.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma row_window_sublist : forall E pix row ch vl,0<=vl ->sublist 0 vl(row_window E pix row ch vl)=row_window E pix row ch vl.
Proof. intros;apply sublist_self;symmetry;apply row_window_length;assumption. Qed.
Ltac simplify_load_windows :=
 rewrite ?Z.sub_diag;
 repeat match goal with |-context[0 ÷4]=>change(0 ÷4)with 0 end;
 repeat match goal with |-context[sublist 0 ?vl (row_window ?E ?pix ?row ?ch ?vl)]=>
 rewrite(row_window_sublist E pix row ch vl ltac:(lia))end.
Ltac prove_row_match :=
 first[assumption|apply loaded_window_row_match;lia].
Ltac prove_reg_match :=
 first[assumption|
 match goal with
 | |-regs_match ?E ?pix ?ch ?r ?vl
   (rv_vmerge_vvm_list ?vl ?V ?X (rv_vmfgt_vv_list ?vl ?X ?V++?Tm)++?Tv)
   (rv_vmerge_vxm_list ?vl ?I ?idx (rv_vmfgt_vv_list ?vl ?X ?V++?Tm)++?Ti)=>
   lazymatch X with rv_vle_f32_list _ (row_window _ _ ?row _ _)++_=>
   replace r with(row+1) at 1 by lia;
   eapply rvv_register_update;[lia|prove_reg_match|prove_row_match|first[assumption|reflexivity|f_equal;lia]]
 end end].

Ltac close_scan_pure_and_frame :=
 lazymatch goal with
 | |- _ |-- ?P && ?Q=>apply _derivable1_andp_intros;[close_scan_pure_and_frame|close_scan_pure_and_frame]
 | |- _ |-- “ ?P ”=>apply pure_right;first[assumption|reflexivity|prove_reg_match|lia]
 | |- _ =>cancel_left_associated
 end.
