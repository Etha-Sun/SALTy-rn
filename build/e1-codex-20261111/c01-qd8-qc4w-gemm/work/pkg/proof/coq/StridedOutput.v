From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Require Import Observation ObservationBridge.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Definition columns_per_tile := 16.
Definition panel_count N := (N+15)/16.
Definition final_width N := N-16*(panel_count N-1).
Definition output_extent N stride :=
 if N<=?16 then N else
 Z.max ((stride/4)*(panel_count N-2)+16)
       ((stride/4)*(panel_count N-1)+final_width N).
Definition output_layout N stride := N<=16 \/ stride mod 4=0.
Definition output_cell := option fp32.
Definition cell_related (a b:option fp32) := match a,b with
 |None,None=>True
 |Some x,Some y=>ObservationFacts.fp_observed x y
 |_,_=>False end.
Definition output_related := Forall2 cell_related.
Definition overlay (n off r:Z) (O:list(option fp32)) (V:list fp32) :=
 sublist 0 off O ++ map (@Some fp32) V ++
 sublist r (n-off) (sublist off n O).
Definition output_frame c n off r O :=
 FloatArray.mixed_seg c 0 off (sublist 0 off O) **
 FloatArray.mixed_seg c (off+r) n (sublist r (n-off) (sublist off n O)).
Lemma open_output_window : forall c n off r O,
 0<=off ->0<=r ->off+r<=n ->
 FloatArray.mixed_full c n O |--
 output_frame c n off r O ** FloatArray.undef_full (c+4*off) r.
Proof.
 intros c n off r O Ho Hr Hn.
 sep_apply (FloatArray.mixed_full_split_to_mixed_seg c off n O);[|lia].
 sep_apply (FloatArray.mixed_seg_split_to_mixed_seg c off (off+r) n (sublist off n O));[|lia].
 replace (off+r-off) with r by lia.
 sep_apply (FloatArray.mixed_seg_to_undef_full c off (off+r) (sublist 0 r (sublist off n O))).
 unfold StoreFloatAsElement.sizeA;rewrite sizeof_float.
 replace (off+r-off) with r by lia.
 replace (c+off*4) with (c+4*off) by ring.
 unfold output_frame. entailer!.
Qed.
Lemma close_output_window : forall c n off r O V,
 0<=off ->0<=r ->off+r<=n ->
 output_frame c n off r O ** FloatArray.full (c+4*off) r V |--
 FloatArray.mixed_full c n (overlay n off r O V).
Proof.
 intros c n off r O V Ho Hr Hn.
 unfold output_frame,overlay.
 sep_apply (FloatArray.full_to_mixed_seg (c+4*off) r V).
 replace (c+4*off) with (c+off*StoreFloatAsElement.sizeA) by (unfold StoreFloatAsElement.sizeA;rewrite sizeof_float;ring).
 rewrite <-FloatArray.mixed_seg_shift.
 replace (off+0) with off by lia;replace (off+r) with (off+r) by reflexivity.
 sep_apply (FloatArray.mixed_seg_merge_to_mixed_seg c 0 off (off+r));[|lia].
 sep_apply (FloatArray.mixed_seg_merge_to_mixed_full c 0 (off+r) n);[|lia].
 rewrite app_assoc.
 rewrite Z.mul_0_l,Z.add_0_r,Z.sub_0_r. entailer!.
Qed.
Lemma related_sublist : forall lo hi X Y,
 output_related X Y ->output_related (sublist lo hi X) (sublist lo hi Y).
Proof.
 intros lo hi X Y H. unfold sublist.
 pose proof (Forall2_split cell_related (Z.to_nat hi) X Y H) as [Ht _].
 exact (proj2 (Forall2_split cell_related (Z.to_nat lo) _ _ Ht)).
Qed.
Lemma overlay_related : forall n off r X Y V W,
 output_related X Y ->Forall2 ObservationFacts.fp_observed V W ->
 output_related (overlay n off r X V) (overlay n off r Y W).
Proof.
 intros n off r X Y V W Hxy Hvw;unfold overlay.
 apply Forall2_app;[apply related_sublist;assumption|].
 apply Forall2_app;[|apply related_sublist,related_sublist;assumption].
 induction Hvw;cbn;constructor;assumption.
Qed.
Print Assumptions open_output_window.
Print Assumptions close_output_window.
Print Assumptions overlay_related.
Lemma output_bounds : forall N stride tile width,
 0<N ->0<=stride ->0<=tile<panel_count N ->
 0<=width<=16 ->width<=N-16*tile ->
 0<=tile*(stride/4) /\ tile*(stride/4)+width<=output_extent N stride.
Proof.
 intros N stride tile width HN HS HT HW HL.
 pose proof (Z.div_mod (N+15) 16 ltac:(lia)) as D.
 pose proof (Z.mod_pos_bound (N+15) 16 ltac:(lia)) as M.
 assert (HH:0<=stride/4) by (apply Z.div_pos;lia).
 unfold panel_count in HT;unfold output_extent,final_width,panel_count.
 destruct (Z.leb_spec N 16).
 - assert (tile=0) by nia;subst;split;nia.
 - split;[nia|]. destruct (Z.eq_dec tile ((N+15)/16-1)).
   + subst tile;eapply Z.le_trans;[|apply Z.le_max_r];nia.
   + eapply Z.le_trans;[|apply Z.le_max_l];nia.
Qed.
Lemma stride_bytes_are_cells : forall stride,
 stride mod 4=0 ->4*(stride/4)=stride.
Proof. intros;pose proof (Z.div_mod stride 4 ltac:(lia));lia. Qed.
Lemma cell_related_sym : forall a b,cell_related a b ->cell_related b a.
Proof.
 intros [a|] [b|];cbn [cell_related];try tauto.
 intros [H|[Ha Hb]];[left;apply ObservationFacts.numeric_eq_symmetric;assumption|right;auto].
Qed.
Lemma cell_related_trans : forall a b c,
 cell_related a b ->cell_related b c ->cell_related a c.
Proof.
 intros [a|] [b|] [c|];cbn [cell_related];try tauto.
 apply ObservationFacts.fp_observed_transitive.
Qed.
Lemma output_related_sym : forall X Y,output_related X Y ->output_related Y X.
Proof. intros X Y H;induction H;constructor;[apply cell_related_sym;assumption|assumption]. Qed.
Lemma output_related_trans : forall X Y Z,
 output_related X Y ->output_related Y Z ->output_related X Z.
Proof.
 intros X Y Z H;revert Z;induction H;intros Z HR;inversion HR;subst;constructor.
 - eapply cell_related_trans;eassumption.
 - eapply IHForall2;eassumption.
Qed.
Definition output_ref (c n:Z) (reference:list(option fp32)) :=
 EX O, “output_related O reference” && FloatArray.mixed_full c n O.
Lemma common_reference_outputs : forall left right n R,
 output_ref left n R ** output_ref right n R |--
 EX L, EX T, “output_related L T” &&
 (FloatArray.mixed_full left n L ** FloatArray.mixed_full right n T).
Proof.
 intros;unfold output_ref;Intros L T;Exists L T.
 assert (Hrel:output_related L T).
 { eapply output_related_trans;[eassumption|apply output_related_sym;eassumption]. }
 entailer!.
Qed.
Print Assumptions output_bounds.
Print Assumptions common_reference_outputs.
