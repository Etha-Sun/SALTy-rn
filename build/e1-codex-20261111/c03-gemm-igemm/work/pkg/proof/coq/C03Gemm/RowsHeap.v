(* Active rows own their resources once; inactive NEON cursors select the
   last active row. Scalar snapshots avoid anonymous disjunctive @pre paths. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From AUXLib Require Import ListLib.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Definition row_indices (mr:Z) := Zseq 0 (Z.to_nat mr).
Lemma row_indices_length : forall mr, 0<=mr -> Zlength (row_indices mr)=mr.
Proof. intros. unfold row_indices. rewrite Zlength_correct,Zseq_length,Z2Nat.id; lia. Qed.
Lemma row_indices_nth : forall mr i, 0<=i<mr -> Znth i (row_indices mr) 0=i.
Proof.
  intros. unfold row_indices,Znth. rewrite Zseq_nth by lia.
  rewrite Z2Nat.id by lia. lia.
Qed.
Definition row_alias (mr r:Z) := Z.min r (mr-1).
Definition row_data (mr r:Z) (A:list (list fp32)) := Znth (row_alias mr r) A [].
Lemma row_alias_range : forall mr r, 1<=mr<=4 -> 0<=r<4 -> 0<=row_alias mr r<mr.
Proof. intros. unfold row_alias. pose proof (Z.le_min_l r (mr-1)). pose proof (Z.le_min_r r (mr-1)). assert (0<=Z.min r (mr-1)) by (apply Z.min_glb;lia). lia. Qed.
Definition input_cell (a sa k:Z) (A:list (list fp32)) (i:Z) : Assertion :=
  FloatArray.full (a+i*sa) k (Znth i A []).
Definition input_rows (mr a sa k:Z) (A:list (list fp32)) : Assertion :=
  iter_sepcon (map (input_cell a sa k A) (row_indices mr)).
Definition input_except (mr a sa k:Z) (A:list (list fp32)) (i:Z) : Assertion :=
  iter_sepcon (map (input_cell a sa k A) (CharPtrArray2.remove_Znth i (row_indices mr))).
Theorem input_open : forall mr a sa k A i, 0<=i<mr ->
  input_rows mr a sa k A |-- input_cell a sa k A i ** input_except mr a sa k A i.
Proof.
  intros. unfold input_rows,input_except.
  pose proof (CharPtrArray2.iter_sepcon_split_remove_Znth (input_cell a sa k A)
    i (row_indices mr) 0 ltac:(rewrite row_indices_length;lia)) as Hs.
  rewrite row_indices_nth in Hs by assumption. exact Hs.
Qed.
Theorem input_close : forall mr a sa k A i, 0<=i<mr ->
  input_cell a sa k A i ** input_except mr a sa k A i |-- input_rows mr a sa k A.
Proof.
  intros. unfold input_rows,input_except.
  pose proof (CharPtrArray2.iter_sepcon_merge_remove_Znth (input_cell a sa k A)
    i (row_indices mr) (Znth i (row_indices mr) 0) ltac:(rewrite row_indices_length;lia)) as Hs.
  rewrite replace_Znth_Znth in Hs by (rewrite row_indices_length;lia).
  rewrite row_indices_nth in Hs by assumption. exact Hs.
Qed.
Definition output_cell (c sc n i:Z) : Assertion := FloatArray.undef_full (c+i*sc) n.
Definition output_rows (mr c sc n:Z) : Assertion :=
  iter_sepcon (map (output_cell c sc n) (row_indices mr)).
Definition output_except (mr c sc n i:Z) : Assertion :=
  iter_sepcon (map (output_cell c sc n) (CharPtrArray2.remove_Znth i (row_indices mr))).
Theorem output_open : forall mr c sc n i, 0<=i<mr ->
  output_rows mr c sc n |-- output_cell c sc n i ** output_except mr c sc n i.
Proof.
  intros. unfold output_rows,output_except.
  pose proof (CharPtrArray2.iter_sepcon_split_remove_Znth (output_cell c sc n)
    i (row_indices mr) 0 ltac:(rewrite row_indices_length;lia)) as Hs.
  rewrite row_indices_nth in Hs by assumption. exact Hs.
Qed.
Theorem output_close : forall mr c sc n i, 0<=i<mr ->
  output_cell c sc n i ** output_except mr c sc n i |-- output_rows mr c sc n.
Proof.
  intros. unfold output_rows,output_except.
  pose proof (CharPtrArray2.iter_sepcon_merge_remove_Znth (output_cell c sc n)
    i (row_indices mr) (Znth i (row_indices mr) 0) ltac:(rewrite row_indices_length;lia)) as Hs.
  rewrite replace_Znth_Znth in Hs by (rewrite row_indices_length;lia).
  rewrite row_indices_nth in Hs by assumption. exact Hs.
Qed.
Definition output_window_frame (mr c sc n i off len:Z) : Assertion :=
  FloatArray.undef_full (c+i*sc) off **
  FloatArray.undef_full (c+i*sc+(off+len)*4) (n-off-len) **
  output_except mr c sc n i.
Theorem output_window_open : forall mr c sc n i off len,
  0<=i<mr -> 0<=off -> 0<=len -> off+len<=n ->
  output_rows mr c sc n |-- FloatArray.undef_full (c+i*sc+off*4) len **
                           output_window_frame mr c sc n i off len.
Proof.
  intros. sep_apply (output_open mr c sc n i); [|assumption].
  unfold output_cell,output_window_frame.
  sep_apply (FloatArray.undef_full_split_to_undef_full (c+i*sc) off n); [|lia].
  rewrite sizeof_float.
  sep_apply (FloatArray.undef_full_split_to_undef_full (c+i*sc+off*4) len (n-off)); [|lia].
  rewrite sizeof_float. replace (c+i*sc+off*4+len*4) with (c+i*sc+(off+len)*4) by ring.
  entailer!.
Qed.
Theorem output_window_close : forall mr c sc n i off len (Y:list fp32),
  0<=i<mr -> 0<=off -> 0<=len -> off+len<=n ->
  FloatArray.full (c+i*sc+off*4) len Y ** output_window_frame mr c sc n i off len
  |-- output_rows mr c sc n.
Proof.
  intros. sep_apply (FloatArray.full_to_undef_full (c+i*sc+off*4) len Y).
  unfold output_window_frame.
  replace (c+i*sc+(off+len)*4) with (c+i*sc+off*4+len*4) by ring.
  replace (n-off-len) with ((n-off)-len) by ring.
  pose proof (FloatArray.undef_full_merge_to_undef_full (c+i*sc+off*4) len (n-off) ltac:(lia)) as M1.
  rewrite sizeof_float in M1. sep_apply M1.
  pose proof (FloatArray.undef_full_merge_to_undef_full (c+i*sc) off n ltac:(lia)) as M2.
  rewrite sizeof_float in M2. sep_apply M2.
  apply output_close;assumption.
Qed.
Set Printing All.
Print Assumptions input_open.
Print Assumptions input_close.
Print Assumptions output_open.
Print Assumptions output_close.
Print Assumptions output_window_open.
Print Assumptions output_window_close.
