From Coq Require Import ZArith Lia.
Require Import PackedGeometry.
Local Open Scope Z_scope.
Lemma step_depth_parity_C : forall total todo,
 0<=todo ->todo<=total ->8<=todo ->Z.rem total 4=0 ->Z.rem todo 4=0 ->
 Z.rem (Z.quot(total-todo)4) 2=0 ->
 0<=Z.quot(total-todo)4 /\
 Z.quot(total-todo)4+2<=Z.quot total 4 /\
 Z.quot(total-(todo-8))4=Z.quot(total-todo)4+2 /\
 Z.rem (Z.quot(total-(todo-8))4) 2=0 /\
 Z.rem(todo-8)4=0.
Proof.
 intros total todo HT HTT H8 HR HRT HE.
 pose proof(depth_cursor_C total todo 2 HT HTT HR HRT ltac:(lia)) as [HD [HU E]].
 assert(ES:Z.quot(total-(todo-8))4=Z.quot(total-todo)4+2).
 { repeat rewrite Z.quot_div_nonneg by lia.
   replace(total-(todo-8)) with(2*4+(total-todo)) by ring.
   rewrite Z.div_add_l by lia. lia. }
 repeat split;try assumption.
 - rewrite ES. rewrite Z.rem_mod_nonneg in HE by lia.
   rewrite Z.rem_mod_nonneg by lia. rewrite Z.add_mod by lia. rewrite HE;reflexivity.
 - rewrite Z.rem_mod_nonneg in HRT by lia.
   rewrite Z.rem_mod_nonneg by lia. rewrite Zminus_mod,HRT;reflexivity.
Qed.
Set Printing All.
Print Assumptions step_depth_parity_C.
