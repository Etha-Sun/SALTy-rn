From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From Qs8Model Require Import KernelModel MemoryModel BorrowWindow RvvFacts ReadFacts NeonPipeline NeonVectorFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Definition qs8_neon_segment MM pa pb az bz sc oz lo hi k n :=
 vgen n(fun j=>neon_byte(rd_get MM(pa+k+j))(rd_get MM(pb+k+j))az bz sc oz lo hi).
Lemma qs8_neon_model_slice : forall n MM pa pb k e az bz sc oz lo hi,
 0<=k<=e ->e<=n ->
 qs8_neon_list az bz sc oz lo hi (sublist k e(qs8_rd_values n MM pa))(sublist k e(qs8_rd_values n MM pb))=
 qs8_neon_segment MM pa pb az bz sc oz lo hi k(e-k).
Proof.
 intros. rewrite !qs8_read_slice by lia.
 unfold qs8_neon_list,qs8_neon_segment,vgen. rewrite qs8_combine_map,map_map. reflexivity.
Qed.
Lemma qs8_neon_segment_app : forall MM pa pb az bz sc oz lo hi k n m,
 0<=n ->0<=m ->
 qs8_neon_segment MM pa pb az bz sc oz lo hi k n ++
 qs8_neon_segment MM pa pb az bz sc oz lo hi(k+n)m=
 qs8_neon_segment MM pa pb az bz sc oz lo hi k(n+m).
Proof.
 intros. unfold qs8_neon_segment.
 replace (vgen m(fun j=>neon_byte(rd_get MM(pa+(k+n)+j))(rd_get MM(pb+(k+n)+j))az bz sc oz lo hi))
 with (vgen m(fun j=>neon_byte(rd_get MM(pa+k+(n+j)))(rd_get MM(pb+k+(n+j)))az bz sc oz lo hi)).
 - apply qs8_vgen_append;assumption.
 - apply qs8_vgen_ext. intros j Hj. f_equal;f_equal;lia.
Qed.
Lemma qs8_neon_read_output : forall pad MM pa pb k az bz sc oz lo hi,
 0<=k ->k+8<=pad ->rd_typed MM ->rd_window MM pa pad ->rd_window MM pb pad ->
 -128<=az<128 ->-128<=bz<128 ->-32768<=oz<=32767 ->-128<=lo<128 ->-128<=hi<128 ->
 n_vst1_s8(qs8_neon_words(win_get k 8(qs8_rd_values pad MM pa))(win_get k 8(qs8_rd_values pad MM pb))az bz sc oz lo hi)=
 qs8_neon_segment MM pa pb az bz sc oz lo hi k 8.
Proof.
 intros pad MM pa pb k az bz sc oz lo hi Hk Hpad Ht Hwa Hwb Haz Hbz Hoz Hlo Hhi.
 apply(proj2(list_eq_ext _ _ 0)). split.
 - unfold n_vst1_s8,qs8_neon_segment. rewrite qs8_ngen_length,Zlength_vgen by lia. reflexivity.
 - intros j Hj. change(0<=j<8) in Hj. unfold qs8_neon_segment.
   change(NeonLib.lane j(n_vst1_s8(qs8_neon_words
    (win_get k 8(qs8_rd_values pad MM pa))(win_get k 8(qs8_rd_values pad MM pb)) az bz sc oz lo hi))=
    Znth j(vgen 8(fun j=>neon_byte(rd_get MM(pa+k+j))(rd_get MM(pb+k+j))az bz sc oz lo hi))0).
   rewrite qs8_neon_out_lane;try assumption.
   + rewrite Znth_vgen by lia. unfold win_get. rewrite !Znth_sublist by lia.
     rewrite !qs8_read_nth by lia. f_equal;f_equal;lia.
   + intros i Hi. unfold win_get. rewrite Znth_sublist by lia. pose proof(qs8_read_range pad MM pa(i+k) Hwa Ht ltac:(lia));lia.
   + intros i Hi. unfold win_get. rewrite Znth_sublist by lia. pose proof(qs8_read_range pad MM pb(i+k) Hwb Ht ltac:(lia));lia.
Qed.
Print Assumptions qs8_neon_read_output.
Lemma qs8_neon_segment_slice : forall MM pa pb az bz sc oz lo hi k n a b,
 0<=a<=b ->b<=n ->
 sublist a b(qs8_neon_segment MM pa pb az bz sc oz lo hi k n)=
 qs8_neon_segment MM pa pb az bz sc oz lo hi(k+a)(b-a).
Proof.
 intros. unfold qs8_neon_segment. symmetry. apply qs8_vgen_eq.
 - lia.
 - rewrite Zlength_sublist;[reflexivity|]. rewrite Zlength_vgen by lia. lia.
 - intros j Hj. rewrite Znth_sublist by lia. rewrite Znth_vgen by lia. f_equal;f_equal;lia.
Qed.
Lemma qs8_neon_model_all : forall n MM pa pb az bz sc oz lo hi,0<=n ->
 qs8_neon_list az bz sc oz lo hi(qs8_rd_values n MM pa)(qs8_rd_values n MM pb)=
 qs8_neon_segment MM pa pb az bz sc oz lo hi 0 n.
Proof.
 intros. pose proof(qs8_neon_model_slice n MM pa pb 0 n az bz sc oz lo hi ltac:(lia) ltac:(lia)) as E.
 rewrite !sublist_self in E by (rewrite qs8_read_length by lia;reflexivity).
 rewrite Z.sub_0_r in E. exact E.
Qed.
Print Assumptions qs8_neon_segment_slice.
