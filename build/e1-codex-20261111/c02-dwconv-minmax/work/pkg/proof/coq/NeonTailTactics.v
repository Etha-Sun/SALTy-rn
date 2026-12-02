From Coq Require Import ZArith Lia List Ring.
From NeonLib Require Import NeonLib.
From Dwconv Require Export NeonKernelTactics NeonTailProgress KernelAddresses.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Ltac neon_tail_observed ra rb rc rd count :=
 cbn[seq map];
 repeat(constructor;[eapply dw_neon_word_observed with(R0:=ra)(R1:=rb)(R2:=rc)(R3:=rd);try eassumption;lia|]);constructor.
Ltac neon_tail_relation R0 R1 R2 R3 count p :=
 lazymatch goal with
 | |- dw_result_related ?W ?D ?O(dw_A_progress ?F ?P ?D ?pixel 0 ?lo ?hi ?O)_=>
 replace pixel with(p+1)by lia;
 eapply(dw_A_finish_span F P W D p(dw_channels D-count)count lo hi O);
 [lia|lia|lia|lia|assumption|neon_tail_observed R0 R1 R2 R3 count]
 end.
Ltac neon_next_address D pixel :=
 rewrite ?dw_unsigned64,?dw_word64_add_l;
 lazymatch goal with
 | |- word64 _=dw_output_at D ?p=>
 replace p with(pixel+1)by lia;
 rewrite <-dw_output_step_address by lia;f_equal;ring
 | |- word64 _=dw_offset_at D ?p=>
 replace p with(pixel+1)by lia;
 apply dw_offset_next;lia
 | _=>f_equal;lia end.
Ltac neon_tail_pure ra rb rc rd count D pixel := first[assumption|
 lazymatch goal with
 | |-dw_result_related _ _ _ _ _=>first[
   neon_tail_relation ra rb rc rd count pixel
   |lazymatch goal with |-dw_result_related _ _ _(dw_A_progress _ _ _ ?p _ _ _ _) _=>replace p with(pixel+1)by lia end;
    rewrite dw_A_next_pixel by lia;rewrite ?Z.sub_0_r in *;assumption]
 | |-?A/\?B=>split;neon_tail_pure ra rb rc rd count D pixel
 | _=>neon_next_address D pixel end].
