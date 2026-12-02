From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Model Require Import MemoryModel BorrowWindow RvvFacts KernelModel.
From VektoRvv Require Import RvvModel.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma qs8_read_length : forall n M p, 0<=n -> Zlength(qs8_rd_values n M p)=n.
Proof.
 intros. unfold qs8_rd_values. rewrite Zlength_correct,length_map,seq_length,Z2Nat.id by lia. reflexivity.
Qed.
Lemma qs8_read_nth : forall n M p j, 0<=j<n ->
 Znth j (qs8_rd_values n M p) 0=rd_get M(p+j).
Proof.
 intros n MM p j Hj. unfold qs8_rd_values,Znth.
 rewrite (nth_indep _ 0 (rd_get MM p)) by (rewrite length_map,seq_length;lia).
 replace (rd_get MM p) with ((fun i:nat=>rd_get MM(p+Z.of_nat i)) 0%nat) by (simpl;f_equal;lia).
 rewrite (map_nth (fun i:nat=>rd_get MM(p+Z.of_nat i)) (seq 0 (Z.to_nat n)) 0%nat (Z.to_nat j)). rewrite seq_nth by lia. simpl. rewrite Z2Nat.id by lia. reflexivity.
Qed.
Lemma qs8_read_range : forall n MM p j,
 rd_window MM p n -> rd_typed MM -> 0<=j<n ->
 -128<=Znth j (qs8_rd_values n MM p) 0<=127.
Proof.
 intros n MM p j Hw Ht Hj. rewrite qs8_read_nth by assumption.
 apply Ht. apply Hw;assumption.
Qed.
Lemma qs8_read_slice : forall n MM p lo hi,
 0<=lo<=hi -> hi<=n ->
 sublist lo hi (qs8_rd_values n MM p)=vgen (hi-lo) (fun j=>rd_get MM(p+lo+j)).
Proof.
 intros n MM p lo hi Hlh Hhn. symmetry. apply qs8_vgen_eq.
 - lia.
 - rewrite Zlength_sublist; [lia|]. rewrite qs8_read_length by lia. lia.
 - intros j Hj. rewrite Znth_sublist by lia. rewrite qs8_read_nth by lia. f_equal;lia.
Qed.
Print Assumptions qs8_read_range.
Print Assumptions qs8_read_slice.
Lemma qs8_combine_map : forall {A B C:Type} (xs:list A) (f:A->B) (g:A->C),
 combine (map f xs) (map g xs)=map (fun x=>(f x,g x)) xs.
Proof. intros A B C xs f g. induction xs; simpl; [reflexivity|now rewrite IHxs]. Qed.
Lemma qs8_model_vgen : forall n f g az bz sc oz lo hi,
 qs8_rvv_list az bz sc oz lo hi (vgen n f) (vgen n g)=
 vgen n (fun j=>rvv_byte (f j) (g j) az bz sc oz lo hi).
Proof.
 intros. unfold qs8_rvv_list,vgen. rewrite qs8_combine_map,map_map. reflexivity.
Qed.
Lemma qs8_model_slice : forall n MM pa pb k e az bz sc oz lo hi,
 0<=k<=e -> e<=n ->
 qs8_rvv_list az bz sc oz lo hi
 (sublist k e (qs8_rd_values n MM pa)) (sublist k e (qs8_rd_values n MM pb)) =
 vgen (e-k) (fun j=>rvv_byte (rd_get MM(pa+k+j)) (rd_get MM(pb+k+j)) az bz sc oz lo hi).
Proof. intros. rewrite !qs8_read_slice by lia. apply qs8_model_vgen. Qed.
Print Assumptions qs8_model_slice.

Lemma qs8_vgen_append : forall n m (f:Z->Z),0<=n -> 0<=m ->
 vgen n f ++ vgen m (fun j=>f(n+j))=vgen(n+m)f.
Proof.
 intros n m f Hn Hm. apply (proj2 (list_eq_ext _ _ 0)). split.
 - rewrite Zlength_app,!Zlength_vgen by lia. reflexivity.
 - intros j Hj. rewrite Zlength_app,!Zlength_vgen in Hj by lia.
   destruct (Z_lt_dec j n).
   + rewrite app_Znth1 by (rewrite Zlength_vgen;lia). rewrite !Znth_vgen by lia. reflexivity.
   + rewrite app_Znth2 by (rewrite Zlength_vgen;lia). rewrite Zlength_vgen by lia.
     rewrite !Znth_vgen by lia. f_equal;lia.
Qed.
Print Assumptions qs8_vgen_append.
Lemma qs8_pipeline_read : forall n N pad MM pa pb k az bz sc oz lo hi,
 0<=n<=N -> 0<=k -> k+n<=pad -> rd_typed MM ->
 rd_window MM pa pad -> rd_window MM pb pad ->
 -128<=az<=127 -> -128<=bz<=127 -> -32768<=oz<=32767 -> -128<=lo<=127 -> -128<=hi<=127 ->
 qs8_pipeline n N (sublist k pad(qs8_rd_values pad MM pa))
  (sublist k pad(qs8_rd_values pad MM pb)) az bz sc oz lo hi =
 vgen n (fun j=>rvv_byte (rd_get MM(pa+k+j)) (rd_get MM(pb+k+j)) az bz sc oz lo hi).
Proof.
 intros n N pad MM pa pb k az bz sc oz lo hi Hn Hk Hpad Ht Hwa Hwb Haz Hbz Hoz Hlo Hhi.
 rewrite qs8_pipeline_lanes;try assumption.
 - apply qs8_vgen_ext. intros j Hj. rewrite !Znth_sublist by lia.
   rewrite !qs8_read_nth by lia. f_equal;f_equal;lia.
 - intros j Hj. rewrite Znth_sublist by lia. apply qs8_read_range;auto;lia.
 - intros j Hj. rewrite Znth_sublist by lia. apply qs8_read_range;auto;lia.
Qed.
Print Assumptions qs8_pipeline_read.
Definition qs8_segment MM pa pb az bz sc oz lo hi k n :=
 vgen n (fun j=>rvv_byte (rd_get MM(pa+k+j)) (rd_get MM(pb+k+j)) az bz sc oz lo hi).
Lemma qs8_segment_app : forall MM pa pb az bz sc oz lo hi k n m,
 0<=n -> 0<=m ->
 qs8_segment MM pa pb az bz sc oz lo hi k n ++
 qs8_segment MM pa pb az bz sc oz lo hi (k+n) m =
 qs8_segment MM pa pb az bz sc oz lo hi k (n+m).
Proof.
 intros. unfold qs8_segment.
 replace (vgen m (fun j=>rvv_byte (rd_get MM(pa+(k+n)+j)) (rd_get MM(pb+(k+n)+j)) az bz sc oz lo hi))
 with (vgen m (fun j=>rvv_byte (rd_get MM(pa+k+(n+j))) (rd_get MM(pb+k+(n+j))) az bz sc oz lo hi)).
 - apply qs8_vgen_append;assumption.
 - apply qs8_vgen_ext. intros j Hj. f_equal;f_equal;lia.
Qed.
Lemma qs8_array_merge : forall p n m A B,
 0<=n -> 0<=m ->
 CharArray.full p n A ** CharArray.full (p+n) m B |--
 CharArray.full p (n+m) (A++B).
Proof.
 intros p n m A B Hn Hm.
 pose proof (CharArray.full_merge_to_full p n (n+m) A B ltac:(lia)) as S.
 cbn [StoreCharAsElement.sizeA sizeof_front_end_type] in S.
 rewrite ?Z.mul_1_r in S. replace (n+m-n) with m in S by lia. exact S.
Qed.
Print Assumptions qs8_segment_app.
Print Assumptions qs8_array_merge.
Lemma qs8_typed_remove : forall MM p,rd_typed MM -> rd_typed(rd_remove MM p).
Proof.
 unfold rd_typed,rd_present. intros MM p H q [v Hv].
 unfold rd_remove in Hv. destruct (q =? p) eqn:E;[discriminate|].
 unfold rd_get,rd_remove. rewrite E. apply H. exists v;assumption.
Qed.
Lemma qs8_typed_erase : forall n MM p,rd_typed MM -> rd_typed(rd_erase_z n MM p).
Proof.
 intros n. unfold rd_erase_z. generalize (Z.to_nat n). intro k.
 induction k as [|k IH];intros MM p H;[exact H|].
 simpl rd_erase_n. apply IH. apply qs8_typed_remove;assumption.
Qed.
Print Assumptions qs8_typed_erase.
