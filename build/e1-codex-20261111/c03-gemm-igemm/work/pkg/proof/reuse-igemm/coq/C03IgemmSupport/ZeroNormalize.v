From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Lemma address_offset_cancel : forall base off,base+off-base=off.
Proof. intros;ring. Qed.
Lemma address_delta_cancel : forall base total left,base+total-left-base=total-left.
Proof. intros;ring. Qed.
Ltac closed_positive p := lazymatch p with
 | xH => idtac | xO ?q => closed_positive q | xI ?q => closed_positive q end.
Ltac closed_Z t := let v:=eval cbn in t in lazymatch v with
 | Z0 => idtac | Zpos ?p => closed_positive p | Zneg ?p => closed_positive p end.
Ltac ground_integer_normalize := repeat multimatch goal with
 | H:context[Z.quot ?x ?b] |- _ => closed_Z x;closed_Z b;
   let v:=eval vm_compute in (Z.quot x b) in progress change (Z.quot x b) with v in H
 | |-context[Z.quot ?x ?b] => closed_Z x;closed_Z b;
   let v:=eval vm_compute in (Z.quot x b) in progress change (Z.quot x b) with v
 | H:context[Z.rem ?x ?b] |- _ => closed_Z x;closed_Z b;
   let v:=eval vm_compute in (Z.rem x b) in progress change (Z.rem x b) with v in H
 | |-context[Z.rem ?x ?b] => closed_Z x;closed_Z b;
   let v:=eval vm_compute in (Z.rem x b) in progress change (Z.rem x b) with v
 | H:context[Z.land ?x ?b] |- _ => closed_Z x;closed_Z b;
   let v:=eval vm_compute in (Z.land x b) in progress change (Z.land x b) with v in H
 | |-context[Z.land ?x ?b] => closed_Z x;closed_Z b;
   let v:=eval vm_compute in (Z.land x b) in progress change (Z.land x b) with v
 end.
Ltac qcp_zero_normalize :=
 repeat rewrite Z.sub_diag in *;
 repeat rewrite Z.quot_0_l in * by lia;
 repeat rewrite Z.rem_0_l in * by lia;
 repeat rewrite Z.div_0_l in * by lia;
 repeat rewrite Z.mod_0_l in * by lia;
 repeat rewrite Z.mul_0_l in *;repeat rewrite Z.mul_0_r in *;
 repeat rewrite Z.add_0_l in *;repeat rewrite Z.add_0_r in *;
 repeat rewrite address_offset_cancel in *;
 repeat rewrite address_delta_cancel in *;
 ground_integer_normalize.
Set Printing All.
Print Assumptions address_offset_cancel.
Print Assumptions address_delta_cancel.
