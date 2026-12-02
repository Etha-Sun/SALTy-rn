From Coq Require Import ZArith Lia.
From NeonReuse Require Import NeonLaneStep.
Local Open Scope Z_scope.

Lemma rd_selected_window : forall M base rows channels stride col r cb j zero off width,
 (forall q,rd_present M q ->0<=q<=18446744073709551615) ->
 rd_inputs M base rows channels stride -> rd_zero_condition M zero rows channels ->
 0<=col -> 0<r -> r<=rows -> 0<cb<=rd_min252 r ->
 Z.rem(rd_min252 r-cb)7=0 ->rd_mod252(rows-r)=0 ->0<=j<7 ->
 0<=off ->0<width ->col+off+width<=channels+8 ->off+width<=rd_zero_size channels ->
 rd_window M
 (rd_select_ptr cb j(rd_u64(base+col+(rows-r+(rd_min252 r-cb)+j)*stride))zero+off) width.
Proof.
 intros M base rows channels stride col r cb j zero off width HA Hin Hz Hcol Hr Hrows Hcb Hstep Hprogress Hj Hoff Hw Hspan Hzero.
 unfold rd_select_ptr;destruct(Z.ltb_spec j cb).
 - assert(Hrow:0<=rows-r+(rd_min252 r-cb)+j<rows)
    by(pose proof(rd_min252_range r ltac:(lia));lia).
   assert(HP:rd_present M(base+col+(rows-r+(rd_min252 r-cb)+j)*stride)).
   { replace(base+col+(rows-r+(rd_min252 r-cb)+j)*stride)
     with(rd_row_address base stride(rows-r+(rd_min252 r-cb)+j)col)
     by(unfold rd_row_address;ring);apply Hin;lia. }
   pose proof(HA _ HP)as Haddr;rewrite rd_u64_in_range by exact Haddr.
   unfold rd_window;intros i Hi.
   replace(base+col+(rows-r+(rd_min252 r-cb)+j)*stride+off+i)
    with(rd_row_address base stride(rows-r+(rd_min252 r-cb)+j)(col+off+i))
    by(unfold rd_row_address;ring);apply Hin;lia.
 - assert(Hmod:rows mod 7<>0).
   { apply(rd_small_batch_needs_zero rows r cb);try lia;try assumption.
     rewrite <-Z.rem_mod_nonneg by lia;exact Hstep. }
   destruct Hz as[Hbad|[Hpositive[Hwindow Hvalues]]];[contradiction|].
   unfold rd_window in *;intros i Hi.
   replace(zero+off+i)with(zero+(off+i))by ring;apply Hwindow;lia.
Qed.

Print Assumptions rd_selected_window.

Lemma rd_zero_window_needed : forall M zero rows channels r cb off width,
 rd_zero_condition M zero rows channels ->0<r<=rows ->0<cb<=6 ->
 cb<=rd_min252 r ->Z.rem(rd_min252 r-cb)7=0 ->rd_mod252(rows-r)=0 ->
 0<=off ->0<=width ->off+width<=rd_zero_size channels ->
 rd_window M(zero+off)width.
Proof.
 intros M zero rows channels r cb off width Hz Hr Hcb Hmin Hstep Hprogress Hoff Hw Hsize.
 assert(Hmod:rows mod 7<>0).
 { apply(rd_small_batch_needs_zero rows r cb);try lia;try assumption.
   rewrite <-Z.rem_mod_nonneg by lia;exact Hstep. }
 destruct Hz as[Hbad|[Hpositive[Hwindow Hvalues]]];[contradiction|].
 unfold rd_window in *;intros i Hi.
 replace(zero+off+i)with(zero+(off+i))by ring;apply Hwindow;lia.
Qed.

Lemma rd_first_window : forall M base rows channels stride col r cb zero off width,
 (forall q,rd_present M q ->0<=q<=18446744073709551615) ->
 rd_inputs M base rows channels stride ->rd_zero_condition M zero rows channels ->
 0<=col ->0<r ->r<=rows ->0<cb<=rd_min252 r ->
 Z.rem(rd_min252 r-cb)7=0 ->rd_mod252(rows-r)=0 ->
 0<=off ->0<width ->col+off+width<=channels+8 ->off+width<=rd_zero_size channels ->
 rd_window M(rd_u64(base+col+(rows-r+(rd_min252 r-cb))*stride)+off)width.
Proof.
 intros M base rows channels stride col r cb zero off width HA Hin Hz Hcol Hr Hrows Hcb Hstep Hprogress Hoff Hw Hspan Hsize.
 pose proof(rd_selected_window M base rows channels stride col r cb 0 zero off width
  HA Hin Hz Hcol Hr Hrows Hcb Hstep Hprogress ltac:(lia) Hoff Hw Hspan Hsize)as HS.
 rewrite rd_select_live in HS by lia;rewrite Z.add_0_r in HS;exact HS.
Qed.

Print Assumptions rd_zero_window_needed.
Print Assumptions rd_first_window.
