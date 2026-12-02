From Coq Require Import ZArith List Lia FunctionalExtensionality.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From C03Gemm Require Import RowsHeap.
From C03Gemm Require Import OutputState.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Definition fill_rows (mr:Z) (P:Z->Z) (finish:Z) :=
 advance (advance (advance (advance P (row_alias mr 0) finish)
   (row_alias mr 1) finish) (row_alias mr 2) finish) (row_alias mr 3) finish.
Lemma advance_twice : forall P i mid finish, mid<=finish ->
 advance (advance P i mid) i finish=advance P i finish.
Proof.
 intros. apply functional_extensionality. intro j. unfold advance.
 destruct (Z.eqb_spec j i);subst;rewrite ?Z.eqb_refl;try reflexivity.
 destruct (Z.eqb_spec i i); [lia|contradiction].
Qed.
Lemma fill_rows_pointwise : forall mr P finish i,
 1<=mr<=4 -> 0<=i<mr -> fill_rows mr P finish i=Z.max (P i) finish.
Proof.
 intros mr P finish i Hmr Hi.
 assert (M:mr=1 \/ mr=2 \/ mr=3 \/ mr=4) by lia.
 destruct M as [E|[E|[E|E]]];subst mr;
 assert (I:i=0 \/ i=1 \/ i=2 \/ i=3) by lia;
 destruct I as [E|[E|[E|E]]];subst i;try lia;
 unfold fill_rows;
 repeat lazymatch goal with
 | |- context [row_alias ?m ?r] =>
   let v:=eval vm_compute in (row_alias m r) in change (row_alias m r) with v
 end;
 unfold advance;cbn [Z.eqb Pos.eqb];lia.
Qed.
Lemma active_cell_progress : forall mr c cm n k A W lo hi P Q i,
 0<=i -> (forall j,0<=j<mr -> P j=Q j) ->
 active_cell mr c cm n k A W lo hi P i |-- active_cell mr c cm n k A W lo hi Q i.
Proof.
 intros. unfold active_cell. destruct (Z.ltb_spec i mr); [rewrite H0 by lia|];reflexivity.
Qed.
Theorem out_state_progress : forall mr c cm n k A W lo hi P Q,
 (forall j,0<=j<mr -> P j=Q j) ->
 out_state mr c cm n k A W lo hi P |-- out_state mr c cm n k A W lo hi Q.
Proof.
 intros. unfold out_state. repeat apply derivable1_sepcon_mono;apply active_cell_progress;auto;lia.
Qed.
Theorem fill_uniform : forall mr c cm n k A W lo hi p finish,
 1<=mr<=4 -> p<=finish ->
 out_state mr c cm n k A W lo hi (fill_rows mr (uniform p) finish) |--
 out_state mr c cm n k A W lo hi (uniform finish).
Proof.
 intros. apply out_state_progress. intros j Hj. rewrite fill_rows_pointwise by assumption.
 unfold uniform. apply Z.max_r;assumption.
Qed.
Set Printing All.
Print Assumptions advance_twice.
Print Assumptions fill_rows_pointwise.
Print Assumptions out_state_progress.
Print Assumptions fill_uniform.
