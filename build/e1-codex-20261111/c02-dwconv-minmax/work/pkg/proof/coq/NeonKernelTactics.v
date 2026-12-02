From Coq Require Import ZArith Lia List Ring.
From NeonLib Require Import NeonLib.
From Dwconv Require Export KernelTactics NeonProgress.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Ltac neon_addresses D base :=
 replace(4*base*4)with(16*base)in * by ring;
 try change(4*4)with 16 in *;try change((4+4)*4)with 32 in *;
 try change((4+4+4)*4)with 48 in *;try change((4+4+4+4)*4)with 64 in *.
Ltac neon_block_fact R0 R1 R2 R3 := lazymatch goal with
| Hr:dw_result_related ?W ?D ?O(dw_A_progress ?F ?P ?D ?pixel ?base ?lo ?hi ?O)?ST |- _=>
 neon_addresses D base;
 let Hmod:=fresh "Hmod"in assert(Hmod:base mod 4=0)by(apply dw_rem4_to_mod;assumption);
 let Hstep:=fresh "Hstep"in assert(Hstep:dw_result_related W D O(dw_A_progress F P D pixel(base+4)lo hi O)
 (dw_write_span ST(dw_output_at D pixel+4*base)
 (n_vst1q_f32(n_vminq_f32(n_vmaxq_f32 R3(n_vdupq_n_f32 lo))(n_vdupq_n_f32 hi)))))
 by(eapply(dw_neon_block_step F P W D pixel base lo hi O ST R0 R1 R2 R3);try eassumption;lia)
end.
