From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Public Require Import Auto NewAuto ArrayAuto.
From Qs8Model Require Import MemoryModel BorrowWindow KernelModel RvvFacts ReadFacts VectorViews.
From VektoRvv Require Import RvvModel.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Ltac c18_vec_length :=
 unfold rv_vmin_s8_list,rv_vmax_s8_list,rv_vnclip_16_8_general_list,vmap1;
 rewrite Zlength_vgen by lia;lia.
Ltac c18_complete_clamps :=
 repeat first [
 match goal with |- context [rv_vse_s8_list ?n (?A++?T)] =>
   rewrite(qs8_store_tail n A T ltac:(c18_vec_length)) end |
 match goal with |- context [rv_vse_s8_list ?n (rv_vmin_s8_list ?n ?A ?hi)] =>
   tryif (match A with context [rv_vmax_s8_list _ _ _] => idtac end)
   then fail else rewrite <- (qs8_store_min_max_id n A hi ltac:(lia)) end |
 match goal with |- context [rv_vse_s8_list ?n (rv_vmax_s8_list ?n ?A ?lo)] =>
   rewrite <- (qs8_store_min_id n (rv_vmax_s8_list n A lo) ltac:(lia)) end |
 match goal with |- context [rv_vse_s8_list ?n (rv_vnclip_16_8_general_list ?n ?A ?sh ?rm)] =>
   rewrite <- (qs8_store_min_id n (rv_vnclip_16_8_general_list n A sh rm) ltac:(lia)) end].
Ltac c18_vec_read :=
 match goal with |- context [rv_vse_s8_list ?n ?W] =>
 let V := constr:(rv_vse_s8_list n W) in
 match W with context [rv_vmin_s8_list n ?YY ?hi] =>
 match YY with context [rv_vmax_s8_list n ?X ?lo] =>
 match X with context [rv_vwmul16_32_list n ?XA ?XB] =>
 match XA with context [rv_vwsub8_16_list n ?LA ?az] =>
 match XB with context [rv_vwsub8_16_list n ?LB ?bz] =>
 match LA with context [rv_vle_s8_list n (sublist ?k ?pad (qs8_rd_values ?pad ?MM ?pa))] =>
 match LB with context [rv_vle_s8_list n (sublist ?k ?pad (qs8_rd_values ?pad ?MM ?pb))] =>
 match X with context [rv_vfmv_v_f_list ?N (bits32 (Z_to_fp32 ?oz))] =>
 match X with context [rv_vfmadd_vf_list n ?D ?A (bits32 ?sc)] =>
 let E:=fresh "Evec" in
 assert (E: V=qs8_segment MM pa pb az bz sc oz lo hi k n) by
   (unfold qs8_segment,rv_vse_s8_list,rv_vmin_s8_list,rv_vmax_s8_list,
    rv_vnclip_16_8_general_list,rv_vfncvt_x_f_16_list,rv_vfmadd_vf_list,
    rv_vfcvt_f_x_list,rv_vwmul16_32_list,rv_vwsub8_16_list,rv_vle_s8_list,
    rv_vfmv_v_f_list,vmap1,vmap2;
    apply qs8_vgen_ext;intros j Hj;
    repeat first [rewrite app_Znth1 by (rewrite Zlength_vgen;lia) | rewrite Znth_vgen by lia];
    rewrite !Znth_sublist by lia;rewrite !qs8_read_nth by lia;
    replace (j+k) with (k+j) by lia;
    replace (pa+(k+j)) with (pa+k+j) by lia;
    replace (pb+(k+j)) with (pb+k+j) by lia;
    apply qs8_lane_pipeline;try lia;
    match goal with |- -128<=rd_get ?MM ?p<=127 =>
      multimatch goal with Ht:rd_typed MM, Hw:rd_window MM ?b ?len |- _ =>
        apply Ht;replace p with (b+(p-b)) by lia;apply Hw;lia
      end
    end);
 rewrite E;clear E
 end end end end end end end end end end.
Ltac c18_segment_fold :=
 repeat match goal with |- context [vgen ?n (fun j=>rvv_byte (rd_get ?MM (?pa+?k+j)) (rd_get ?MM (?pb+?k+j)) ?az ?bz ?sc ?oz ?lo ?hi)] =>
 change (vgen n (fun j=>rvv_byte (rd_get MM(pa+k+j)) (rd_get MM(pb+k+j)) az bz sc oz lo hi))
 with (qs8_segment MM pa pb az bz sc oz lo hi k n)
 end.
Lemma c18_merge_segment : forall MM pa pb az bz sc oz lo hi k n m p,
 0<=n ->0<=m ->
 CharArray.full p n (qs8_segment MM pa pb az bz sc oz lo hi k n) **
 CharArray.full (p+n) m (qs8_segment MM pa pb az bz sc oz lo hi (k+n) m) |--
 CharArray.full p (n+m) (qs8_segment MM pa pb az bz sc oz lo hi k (n+m)).
Proof.
 intros. sep_apply (qs8_array_merge p n m (qs8_segment MM pa pb az bz sc oz lo hi k n) (qs8_segment MM pa pb az bz sc oz lo hi (k+n) m) ltac:(lia) ltac:(lia)).
 rewrite qs8_segment_app by lia. cancel.
Qed.
Lemma c18_merge_segment_at : forall MM pa pb az bz sc oz lo hi k s n m p q,
 0<=n ->0<=m -> q=p+n -> s=k+n ->
 CharArray.full p n (qs8_segment MM pa pb az bz sc oz lo hi k n) **
 CharArray.full q m (qs8_segment MM pa pb az bz sc oz lo hi s m) |--
 CharArray.full p (n+m) (qs8_segment MM pa pb az bz sc oz lo hi k (n+m)).
Proof. intros;subst q s. apply c18_merge_segment;assumption. Qed.
Ltac c18_merge_segments :=
 multimatch goal with |- ?LH |-- _ =>
 multimatch LH with context [CharArray.full ?p ?n (qs8_segment ?MM ?pa ?pb ?az ?bz ?sc ?oz ?lo ?hi ?k ?n)] =>
 multimatch LH with context [CharArray.full ?q ?m (qs8_segment MM pa pb az bz sc oz lo hi ?s ?m)] =>
 sep_apply(c18_merge_segment_at MM pa pb az bz sc oz lo hi k s n m p q ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
 end end end.
Print Assumptions c18_merge_segment.
Lemma c18_model_all : forall n MM pa pb az bz sc oz lo hi,0<=n ->
 qs8_rvv_list az bz sc oz lo hi (qs8_rd_values n MM pa) (qs8_rd_values n MM pb)=
 qs8_segment MM pa pb az bz sc oz lo hi 0 n.
Proof.
 intros. pose proof (qs8_model_slice n MM pa pb 0 n az bz sc oz lo hi ltac:(lia) ltac:(lia)) as E.
 rewrite !sublist_self in E by (rewrite qs8_read_length by lia;reflexivity).
 unfold qs8_segment. rewrite Z.sub_0_r in E. exact E.
Qed.
Ltac c18_loop :=
 intros;subst;c18_norm;subst;c18_layout;entailer!;c18_norm;subst;
 try (solve [c18_skip_cases;congruence]);
 c18_skip_cases; try congruence; try lia; try reflexivity;
 repeat match goal with
 | |- context [?p+?k-?p] => replace (p+k-p) with k by lia
 | |- context [?p+?k+?v-?p] => replace(p+k+v-p) with(k+v) by lia
 end;
 c18_complete_clamps;repeat c18_vec_read;
 repeat rewrite qs8_model_slice by lia;
 repeat rewrite c18_model_all by lia;
 c18_segment_fold;rewrite ?Z.sub_0_r;
 repeat c18_merge_segments;
 try match goal with |- CharArray.full ?p ?n ?A |-- CharArray.full ?p ?m ?B =>
  replace m with n by lia;cancel end;
 try solve [rewrite qs8_segment_app by lia;f_equal;lia]; try solve [f_equal;lia].
