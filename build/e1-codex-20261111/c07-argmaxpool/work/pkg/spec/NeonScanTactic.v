From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Export NeonPoolEnv NeonScan NeonFrame.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Ltac prove_a_regs :=first[assumption|
 lazymatch goal with
 | |-a_regs ?E ?pix ?base ?ch ?count ?active
 (N.n_vbslq_f32(N.n_vcgtq_f32 ?X ?V)?X ?V)
 (N.n_vbslq_u32(N.n_vcgtq_f32 ?X ?V)(a_rep ?idx)?I)=>
 lazymatch goal with H:row_match E pix(a_row E base ?n)ch active X|-_=>
 replace count with(n+1)at 1 by lia;
 replace idx with(base+n)by lia;
 apply a_register_update;[lia|lia|lia|prove_a_regs|exact H]
 end end].
Ltac close_neon_pure_and_frame :=
 lazymatch goal with
 | |-_|--?P && ?Q=>apply _derivable1_andp_intros;[close_neon_pure_and_frame|close_neon_pure_and_frame]
 | |-_|-- “ ?P ”=>apply pure_right;first[assumption|reflexivity|prove_a_regs|f_equal;lia|lia]
 | |- _=>cancel_left_associated
 end.
