From Coq Require Import ZArith Lia.
From Dwconv Require Export KernelTactics.
Local Open Scope Z_scope.
Lemma dw_offset_next : forall D p,0<=p ->
 word64(dw_offset_at D p+dw_pixel_stride D)=dw_offset_at D(p+1).
Proof. intros. unfold dw_offset_at,dw_pixel_stride.
 rewrite <-dw_word64_add_l,<-dw_word64_add_r. apply dw_address_next;assumption. Qed.
Ltac kernel_pointer_facts F P W D pixel :=
 let Hv:=fresh in assert(Hv:dw_valid F P W D)by assumption;
 let H0:=fresh in let H1:=fresh in let H2:=fresh in
 pose proof(dw_valid_pointer F P W D pixel 0 Hv ltac:(lia) ltac:(lia))as H0;
 pose proof(dw_valid_pointer F P W D pixel 1 Hv ltac:(lia) ltac:(lia))as H1;
 pose proof(dw_valid_pointer F P W D pixel 2 Hv ltac:(lia) ltac:(lia))as H2;
 rewrite Z.mul_0_r,Z.add_0_r in H0;kernel_ground;
 destruct H0;destruct H1;destruct H2.
