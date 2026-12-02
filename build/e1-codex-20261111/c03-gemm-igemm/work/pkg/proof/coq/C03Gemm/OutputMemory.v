(* Exact ghost-state memory updates: written values are retained. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From C03Gemm Require Import RowsHeap.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Definition mixed_row (c cm n:Z) (Rows:list (list (option fp32))) (i:Z) :=
  FloatArray.mixed_full (c+i*cm) n (Znth i Rows []).
Definition mixed_rows (mr c cm n:Z) (Rows:list (list (option fp32))) :=
  iter_sepcon (map (mixed_row c cm n Rows) (row_indices mr)).
Definition mixed_except (mr c cm n:Z) (Rows:list (list (option fp32))) (i:Z) :=
  iter_sepcon (map (mixed_row c cm n Rows) (CharPtrArray2.remove_Znth i (row_indices mr))).
Theorem mixed_open : forall mr c cm n Rows i, 0<=i<mr ->
  mixed_rows mr c cm n Rows |-- mixed_row c cm n Rows i ** mixed_except mr c cm n Rows i.
Proof.
  intros. unfold mixed_rows,mixed_except.
  pose proof (CharPtrArray2.iter_sepcon_split_remove_Znth (mixed_row c cm n Rows)
    i (row_indices mr) 0 ltac:(rewrite row_indices_length;lia)) as Hs.
  rewrite row_indices_nth in Hs by assumption. exact Hs.
Qed.
Definition row_window_frame (p n off width:Z) (L:list (option fp32)) :=
 FloatArray.mixed_full p off (sublist 0 off L) **
 FloatArray.mixed_full (p+4*(off+width)) (n-off-width) (sublist (off+width) n L).
Definition row_write (n off width:Z) (L:list (option fp32)) (Y:list fp32) :=
 sublist 0 off L ++ map (@Some fp32) Y ++ sublist (off+width) n L.
Theorem row_window_open : forall p n off width L,
 0<=off -> 0<=width -> off+width<=n ->
 FloatArray.mixed_full p n L |-- FloatArray.undef_full (p+4*off) width **
 row_window_frame p n off width L.
Proof.
 intros p n off width L Hoff Hwidth Hn. unfold row_window_frame.
 sep_apply (FloatArray.mixed_full_split_to_mixed_full p off n L); [|lia].
 rewrite sizeof_float.
 sep_apply (FloatArray.mixed_full_split_to_mixed_full (p+off*4) width (n-off) (sublist off n L)); [|lia].
 rewrite sizeof_float.
 replace (p+off*4+width*4) with (p+4*(off+width)) by ring.
 replace (p+off*4) with (p+4*off) by ring.
 rewrite !Zsublist_Zsublist by lia.
 replace (0+off) with off by ring. replace (n-off+off) with n by ring.
 replace (width+off) with (off+width) by ring.
 sep_apply (FloatArray.mixed_full_to_undef_full (p+4*off) width (sublist off (off+width) L)).
 entailer!.
Qed.
Theorem row_window_close : forall p n off width L Y,
 0<=off -> 0<=width -> off+width<=n ->
 FloatArray.full (p+4*off) width Y ** row_window_frame p n off width L |--
 FloatArray.mixed_full p n (row_write n off width L Y).
Proof.
 intros p n off width L Y Hoff Hwidth Hn. unfold row_window_frame,row_write.
 sep_apply (FloatArray.full_to_mixed_full (p+4*off) width Y).
 pose proof (FloatArray.mixed_full_merge_to_mixed_full (p+4*off) width (n-off)
   (map (@Some fp32) Y) (sublist (off+width) n L) ltac:(lia)) as M1.
 rewrite sizeof_float in M1. replace (p+4*off+width*4) with (p+4*(off+width)) in M1 by ring.
 sep_apply M1.
 pose proof (FloatArray.mixed_full_merge_to_mixed_full p off n
   (sublist 0 off L) (map (@Some fp32) Y ++ sublist (off+width) n L) ltac:(lia)) as M2.
 rewrite sizeof_float in M2. replace (p+off*4) with (p+4*off) in M2 by ring.
 sep_apply M2. entailer!.
Qed.
Set Printing All.
Print Assumptions mixed_open.
Print Assumptions row_window_open.
Print Assumptions row_window_close.
