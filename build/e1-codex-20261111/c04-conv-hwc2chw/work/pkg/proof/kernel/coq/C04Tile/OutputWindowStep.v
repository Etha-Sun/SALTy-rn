(* The suffix window after a two-output store. *)
From Coq Require Import ZArith List Lia.
From C04Join Require Import OutputWindowsAll.
Local Open Scope Z_scope.
Lemma output_window_step_two : forall W p r,
 4<=r ->output_window W p ((r+1)/2) ->
 output_window W (p+8) ((r-4+1)/2).
Proof.
 intros W p r Hr [Hnd HW];split;[exact Hnd|];intros j Hj.
 assert (HD:(r-4+1)/2=(r+1)/2-2).
 { replace (r-4+1) with (r+1+(-2)*2) by ring;rewrite Z.div_add by lia;lia. }
 replace (p+8+4*j) with (p+4*(j+2)) by ring;apply HW;rewrite HD in Hj;lia.
Qed.
Print Assumptions output_window_step_two.
