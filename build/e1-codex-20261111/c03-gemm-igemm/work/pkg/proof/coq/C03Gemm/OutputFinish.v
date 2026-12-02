From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib.
From C03Gemm Require Import GemmModel KernelSpec.
From C03Gemm Require Import OutputMemory OutputLogic OutputState.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Definition extract_values (Cells:list (option fp32)) :=
 map (fun v => match v with Some x => x | None => of32 0 end) Cells.
Lemma extract_length : forall Cells, Zlength (extract_values Cells)=Zlength Cells.
Proof. intros. unfold extract_values. now rewrite !Zlength_correct,length_map. Qed.
Lemma extract_all_defined : forall Cells,
 prefix_defined (Zlength Cells) Cells -> map (@Some fp32) (extract_values Cells)=Cells.
Proof.
 intros Cells Def. unfold extract_values. rewrite map_map.
 apply (nth_ext _ _ None None); [now rewrite length_map|].
 intros j Hj. rewrite length_map in Hj. rewrite (map_nth_len _ _ _ _ _ None None) by assumption.
 destruct (Def (Z.of_nat j) ltac:(rewrite Zlength_correct;lia)) as [x E].
 unfold Znth in E. rewrite Nat2Z.id in E. rewrite E. reflexivity.
Qed.
Lemma extract_nth : forall Cells col x,
 0<=col<Zlength Cells -> Znth col Cells None=Some x ->
 Znth col (extract_values Cells) (of32 0)=x.
Proof.
 intros Cells col x H E. unfold extract_values,Znth in *.
 rewrite (map_nth_len _ _ _ _ _ (of32 0) None) by (rewrite Zlength_correct in H;lia).
 rewrite E. reflexivity.
Qed.
Lemma extract_row_ok : forall n k A W Cells lo hi,
 mixed_good n k A W Cells lo hi -> prefix_defined n Cells ->
 row_ok n k A W (extract_values Cells) lo hi.
Proof.
 intros n k A W Cells lo hi [HL OL] Def. split; [now rewrite extract_length|].
 intros col Hcol. destruct (Def col Hcol) as [x E].
 change (DomainAudit.observed_bits (bits32 (Znth col (extract_values Cells) (of32 0))) (result k col A W lo hi)).
 rewrite (extract_nth Cells col x ltac:(lia) E). now apply OL.
Qed.
Lemma empty_mixed_good : forall n k A W lo hi, 0<=n ->
 mixed_good n k A W (repeat None (Z.to_nat n)) lo hi.
Proof.
 intros. split; [rewrite Zlength_correct,repeat_length,Z2Nat.id;lia|].
 intros col x Hcol E. rewrite Znth_repeat in E. discriminate.
Qed.
Theorem row_state_init : forall p n k A W lo hi, 0<=n ->
 FloatArray.undef_full p n |-- row_state p n k 0 A W lo hi.
Proof.
 intros. sep_apply (FloatArray.undef_full_to_mixed_full p n).
 unfold row_state. Exists (repeat None (Z.to_nat n)).
 assert (G:mixed_good n k A W (repeat None (Z.to_nat n)) lo hi) by (apply empty_mixed_good;assumption).
 assert (D:prefix_defined 0 (repeat None (Z.to_nat n))) by (unfold prefix_defined;intros;lia).
 entailer!.
Qed.
Theorem row_state_finish : forall p n k A W lo hi,
 row_state p n k n A W lo hi |--
 EX Y, (“ row_ok n k A W Y lo hi ”) && FloatArray.full p n Y.
Proof.
 intros. unfold row_state. left_intro Cells. Intros_p Good.
 destruct Good as [Hn [HG Def]].
 pose proof (extract_all_defined Cells ltac:(rewrite (proj1 HG);exact Def)) as E.
 pose proof (FloatArray.mixed_full_to_full p n (extract_values Cells)) as M0.
 rewrite E in M0. sep_apply M0. Exists (extract_values Cells).
 assert (G:row_ok n k A W (extract_values Cells) lo hi) by (apply extract_row_ok;assumption).
 entailer!.
Qed.
Set Printing All.
Print Assumptions extract_all_defined.
Print Assumptions extract_row_ok.
Print Assumptions row_state_init.
Print Assumptions row_state_finish.

Theorem out_state_init : forall mr c cm n k A W lo hi,
 1<=mr<=4 -> 0<=n ->
 RowsHeap.output_rows mr c cm n |-- out_state mr c cm n k A W lo hi (uniform 0).
Proof.
 intros mr c cm n k A W lo hi Hmr Hn.
 assert (Cases:mr=1 \/ mr=2 \/ mr=3 \/ mr=4) by lia.
 destruct Cases as [E|[E|[E|E]]];subst mr;
 unfold RowsHeap.output_rows,RowsHeap.output_cell,out_state,active_cell,uniform;
 lazymatch goal with
 | |- context [RowsHeap.row_indices ?m] =>
   let xs:=eval vm_compute in (RowsHeap.row_indices m) in
   change (RowsHeap.row_indices m) with xs
 end;
 rewrite derivable1_iter_sepcon_l;
 cbn [map fold_left Z.ltb Z.compare Pos.compare Pos.compare_cont];
 repeat first [progress (sep_apply (row_state_init (c+0*cm) n k (Znth 0 A []) W lo hi Hn))
              |progress (sep_apply (row_state_init (c+1*cm) n k (Znth 1 A []) W lo hi Hn))
              |progress (sep_apply (row_state_init (c+2*cm) n k (Znth 2 A []) W lo hi Hn))
              |progress (sep_apply (row_state_init (c+3*cm) n k (Znth 3 A []) W lo hi Hn))];
 entailer!.
Qed.
Print Assumptions out_state_init.

Theorem out_state_finish : forall mr c cm n k A W lo hi,
 1<=mr<=4 -> out_state mr c cm n k A W lo hi (uniform n) |--
 KernelSpec.output_done mr c cm n k A W lo hi.
Proof.
 intros mr c cm n k A W lo hi Hmr.
 assert (Cases:mr=1 \/ mr=2 \/ mr=3 \/ mr=4) by lia.
 destruct Cases as [E|[E|[E|E]]];subst mr;
 unfold out_state,active_cell,uniform;
 cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont].
 - sep_apply (row_state_finish (c+0*cm) n k (Znth 0 A []) W lo hi).
   Intros Y0.
   assert (Rel:rows_ok 1 n k A W [Y0] lo hi).
   { split; [reflexivity|]. intros r Hr.
     assert (R:r=0) by lia.
     subst r. cbn [Znth]. assumption. }
   unfold KernelSpec.output_done. Exists [Y0]. split_pure_spatial.
   + unfold RowsHeap.input_rows,RowsHeap.input_cell. change (RowsHeap.row_indices 1) with [0].
     eapply derivable1_trans; [|apply derivable1_iter_sepcon_r].
     cbn [map fold_left]. repeat first [progress (rewrite Znth0_cons)|progress (rewrite Znth_cons by lia)]; entailer!.
   + entailer!.
 - sep_apply (row_state_finish (c+0*cm) n k (Znth 0 A []) W lo hi).
   Intros Y0.
   sep_apply (row_state_finish (c+1*cm) n k (Znth 1 A []) W lo hi).
   Intros Y1.
   assert (Rel:rows_ok 2 n k A W [Y0;Y1] lo hi).
   { split; [reflexivity|]. intros r Hr.
     assert (R:r=0 \/ r=1) by lia.
     destruct R as [E|E];subst r;cbn [Znth];assumption. }
   unfold KernelSpec.output_done. Exists [Y0;Y1]. split_pure_spatial.
   + unfold RowsHeap.input_rows,RowsHeap.input_cell. change (RowsHeap.row_indices 2) with [0;1].
     eapply derivable1_trans; [|apply derivable1_iter_sepcon_r].
     cbn [map fold_left]. repeat first [progress (rewrite Znth0_cons)|progress (rewrite Znth_cons by lia)]; entailer!.
   + entailer!.
 - sep_apply (row_state_finish (c+0*cm) n k (Znth 0 A []) W lo hi).
   Intros Y0.
   sep_apply (row_state_finish (c+1*cm) n k (Znth 1 A []) W lo hi).
   Intros Y1.
   sep_apply (row_state_finish (c+2*cm) n k (Znth 2 A []) W lo hi).
   Intros Y2.
   assert (Rel:rows_ok 3 n k A W [Y0;Y1;Y2] lo hi).
   { split; [reflexivity|]. intros r Hr.
     assert (R:r=0 \/ r=1 \/ r=2) by lia.
     destruct R as [E|[E|E]];subst r;cbn [Znth];assumption. }
   unfold KernelSpec.output_done. Exists [Y0;Y1;Y2]. split_pure_spatial.
   + unfold RowsHeap.input_rows,RowsHeap.input_cell. change (RowsHeap.row_indices 3) with [0;1;2].
     eapply derivable1_trans; [|apply derivable1_iter_sepcon_r].
     cbn [map fold_left]. repeat first [progress (rewrite Znth0_cons)|progress (rewrite Znth_cons by lia)]; entailer!.
   + entailer!.
 - sep_apply (row_state_finish (c+0*cm) n k (Znth 0 A []) W lo hi).
   Intros Y0.
   sep_apply (row_state_finish (c+1*cm) n k (Znth 1 A []) W lo hi).
   Intros Y1.
   sep_apply (row_state_finish (c+2*cm) n k (Znth 2 A []) W lo hi).
   Intros Y2.
   sep_apply (row_state_finish (c+3*cm) n k (Znth 3 A []) W lo hi).
   Intros Y3.
   assert (Rel:rows_ok 4 n k A W [Y0;Y1;Y2;Y3] lo hi).
   { split; [reflexivity|]. intros r Hr.
     assert (R:r=0 \/ r=1 \/ r=2 \/ r=3) by lia.
     destruct R as [E|[E|[E|E]]];subst r;cbn [Znth];assumption. }
   unfold KernelSpec.output_done. Exists [Y0;Y1;Y2;Y3]. split_pure_spatial.
   + unfold RowsHeap.input_rows,RowsHeap.input_cell. change (RowsHeap.row_indices 4) with [0;1;2;3].
     eapply derivable1_trans; [|apply derivable1_iter_sepcon_r].
     cbn [map fold_left]. repeat first [progress (rewrite Znth0_cons)|progress (rewrite Znth_cons by lia)]; entailer!.
   + entailer!.
Qed.
Print Assumptions out_state_finish.
