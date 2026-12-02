From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From C03Gemm Require Import RowsHeap GemmModel.
From C03Gemm Require Import OutputMemory OutputLogic.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Definition uniform (p:Z) : Z -> Z := fun _ => p.
Definition progress_at (P:Z->Z) (i:Z) := P i.
Definition advance (P:Z->Z) (i finish:Z) : Z -> Z :=
 fun j => if j =? i then Z.max (P i) finish else P j.
Definition row_state (p n k done:Z) (A W:list fp32) (lo hi:fp32) : Assertion :=
 EX L, (“ (0<=done<=n /\ mixed_good n k A W L lo hi /\ prefix_defined done L) ”) &&
 FloatArray.mixed_full p n L.
Definition row_frame (p n k done off width:Z) (A W:list fp32) (lo hi:fp32) : Assertion :=
 EX L, (“ (0<=done<=n /\ mixed_good n k A W L lo hi /\ prefix_defined done L) ”) &&
 row_window_frame p n off width L.
Theorem row_state_open : forall p n k done off width A W lo hi,
 0<=off -> 0<=width -> off+width<=n ->
 row_state p n k done A W lo hi |--
 FloatArray.undef_full (p+4*off) width ** row_frame p n k done off width A W lo hi.
Proof.
 intros p n k done off width A W lo hi Ho Hw Hn.
 unfold row_state,row_frame. left_intro Cells. Intros_p Good.
 sep_apply (row_window_open p n off width Cells); try assumption.
 Exists Cells. entailer!.
Qed.
Theorem row_state_close : forall p n k done off width A W lo hi Y,
 0<=off<=done -> 0<=width -> off+width<=n ->
 window_good k off width A W Y lo hi ->
 FloatArray.full (p+4*off) width Y ** row_frame p n k done off width A W lo hi |--
 row_state p n k (Z.max done (off+width)) A W lo hi.
Proof.
 intros p n k done off width A W lo hi Y Ho Hw Hn HY.
 unfold row_state,row_frame. left_intro Cells. Intros_p Good.
 destruct Good as [Hd [HG HP]].
 sep_apply (row_window_close p n off width Cells Y); try lia.
 Exists (row_write n off width Cells Y). entailer!.
 - exact (write_preserves_good n k off width A W Cells Y lo hi HG HY (proj1 Ho) Hw Hn).
 - exact (write_preserves_prefix n done off width Cells Y (proj1 HG) (proj1 HY) Hd HP Ho Hw Hn).
Qed.
Definition active_cell (mr c cm n k:Z) (A:list (list fp32)) (W:list fp32)
 (lo hi:fp32) (P:Z->Z) (i:Z) : Assertion :=
 if i <? mr then row_state (c+i*cm) n k (P i) (Znth i A []) W lo hi else emp.
Definition out_state (mr c cm n k:Z) (A:list (list fp32)) (W:list fp32)
 (lo hi:fp32) (P:Z->Z) : Assertion :=
 active_cell mr c cm n k A W lo hi P 0 ** active_cell mr c cm n k A W lo hi P 1 **
 active_cell mr c cm n k A W lo hi P 2 ** active_cell mr c cm n k A W lo hi P 3.
Definition outside_cell (mr c cm n k:Z) (A:list (list fp32)) (W:list fp32)
 (lo hi:fp32) (P:Z->Z) (i j:Z) : Assertion :=
 if j =? i then emp else active_cell mr c cm n k A W lo hi P j.
Definition out_frame (mr c cm n k:Z) (A:list (list fp32)) (W:list fp32)
 (lo hi:fp32) (P:Z->Z) (i off width:Z) : Assertion :=
 row_frame (c+i*cm) n k (P i) off width (Znth i A []) W lo hi **
 outside_cell mr c cm n k A W lo hi P i 0 ** outside_cell mr c cm n k A W lo hi P i 1 **
 outside_cell mr c cm n k A W lo hi P i 2 ** outside_cell mr c cm n k A W lo hi P i 3.
Theorem out_state_open : forall mr c cm n k A W lo hi P i off width,
 1<=mr<=4 -> 0<=i<mr -> 0<=off -> 0<=width -> off+width<=n ->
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
Theorem out_state_close : forall mr c cm n k A W lo hi P i off width Y,
 1<=mr<=4 -> 0<=i<mr -> 0<=off<=P i -> 0<=width -> off+width<=n ->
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
Set Printing All.
Print Assumptions row_state_open.
Print Assumptions row_state_close.
Print Assumptions out_state_open.
Print Assumptions out_state_close.
