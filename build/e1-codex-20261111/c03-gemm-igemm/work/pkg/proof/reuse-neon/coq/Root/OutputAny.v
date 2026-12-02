(* Reuses OutputState's exact proof bodies, replacing MR<=4 by the target
   index i<4 actually used in their four-cell case split. Standalone which VCs
   may omit the enclosing C path's MR bound; no new input condition is needed. *)
From Coq Require Import ZArith List Lia Bool.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From C03Gemm Require Import RowsHeap GemmModel OutputState OutputLogic OutputMemory.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Theorem out_state_open_any : forall mr c cm n k A W lo hi P i off width,
 i<4 -> 0<=i<mr -> 0<=off -> 0<=width -> off+width<=n ->
 out_state mr c cm n k A W lo hi P |--
 FloatArray.undef_full (c+i*cm+4*off) width ** out_frame mr c cm n k A W lo hi P i off width.
Proof.
 intros mr c cm n k A W lo hi P i off width Hmr Hi Ho Hw Hn.
 assert (Active:(i <? mr)=true) by (apply Z.ltb_lt;lia).
 pose proof (row_state_open (c+i*cm) n k (P i) off width (Znth i A []) W lo hi Ho Hw Hn) as Open.
 assert (Cases:i=0 \/ i=1 \/ i=2 \/ i=3) by lia.
 destruct Cases as [E|[E|[E|E]]];subst i;
 unfold out_state,out_frame,outside_cell;cbn [Z.eqb Pos.eqb];unfold active_cell;
 rewrite Active;
 sep_apply Open;entailer!.
Qed.
Theorem out_state_close_any : forall mr c cm n k A W lo hi P i off width Y,
 i<4 -> 0<=i<mr -> 0<=off<=P i -> 0<=width -> off+width<=n ->
 window_good k off width (Znth i A []) W Y lo hi ->
 FloatArray.full (c+i*cm+4*off) width Y ** out_frame mr c cm n k A W lo hi P i off width |--
 out_state mr c cm n k A W lo hi (advance P i (off+width)).
Proof.
 intros mr c cm n k A W lo hi P i off width Y Hmr Hi Ho Hw Hn HY.
 assert (Active:(i <? mr)=true) by (apply Z.ltb_lt;lia).
 pose proof (row_state_close (c+i*cm) n k (P i) off width (Znth i A []) W lo hi Y Ho Hw Hn HY) as Close.
 assert (Cases:i=0 \/ i=1 \/ i=2 \/ i=3) by lia.
 destruct Cases as [E|[E|[E|E]]];subst i;
 unfold out_state,out_frame,outside_cell,active_cell,advance;cbn [Z.eqb Pos.eqb];
 rewrite Active;
 sep_apply Close;entailer!.
Qed.

Lemma row_alias_le_row : forall mr r,row_alias mr r<=r.
Proof. intros;unfold row_alias;apply Z.le_min_l. Qed.
Lemma advance_lower : forall P i finish j,P j<=advance P i finish j.
Proof. intros;unfold advance;destruct(Z.eqb_spec j i);[subst;apply Z.le_max_l|apply Z.le_refl]. Qed.
Lemma advance_hit : forall P i finish,finish<=advance P i finish i.
Proof. intros;unfold advance;rewrite Z.eqb_refl;apply Z.le_max_r. Qed.
Set Printing All.
Print Assumptions out_state_open_any.
Print Assumptions out_state_close_any.
Print Assumptions row_alias_le_row.
Print Assumptions advance_lower.
Print Assumptions advance_hit.
