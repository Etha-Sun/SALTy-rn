From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From ArgmaxPool Require Import EncodingOrder BitPool MemoryWindows VectorLanes PoolEnv.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma list_eq_Znth : forall A (L R:list A) d,
 Zlength L=Zlength R -> (forall j,0<=j<Zlength L ->Znth j L d=Znth j R d)->L=R.
Proof.
 intros A L R d Hlen H. apply nth_ext with (d:=d)(d':=d).
 - rewrite !Zlength_correct in Hlen;lia.
 - intros n Hn. specialize(H (Z.of_nat n) ltac:(rewrite Zlength_correct;lia)).
   unfold Znth in H. rewrite !Nat2Z.id in H. exact H.
Qed.
Lemma pool_valid_row : forall E pix row,
 pool_valid E ->0<=pix<env_pixels E ->0<=row<env_rows E ->
 row_at E pix row=env_fbase E+4*row_ix E pix row /\
 0<=row_ix E pix row /\ row_ix E pix row+env_channels E+3<=Zlength(env_F E) /\
 forall ch,0<=ch<env_channels E ->exists f,Znth(row_ix E pix row+ch)(env_F E)None=Some f.
Proof.
 intros E pix row HV HP HR. unfold pool_valid in HV.
 destruct HV as (_&_&_&_&_&_&_&H). specialize(H pix HP).
 destruct H as (_&_&_&_&_&_&_&_&_&H). apply H;assumption.
Qed.
Lemma row_window_length : forall E pix row ch vl,0<=vl->Zlength(row_window E pix row ch vl)=vl.
Proof.
 intros;unfold row_window;rewrite Zlength_correct,length_map,Zseq_length;lia.
Qed.
Lemma row_window_some : forall E pix row ch vl,
 pool_valid E ->0<=pix<env_pixels E ->0<=row<env_rows E ->0<=ch->0<=vl->ch+vl<=env_channels E ->
 sublist (row_ix E pix row+ch) (row_ix E pix row+ch+vl) (env_F E)=map Some (row_window E pix row ch vl).
Proof.
 intros E pix row ch vl HV HP HR HC HL HB.
 destruct (pool_valid_row E pix row HV HP HR) as [HA [HI [HE HS]]].
 apply list_eq_Znth with (d:=None).
 - rewrite Zlength_sublist by lia. rewrite Zlength_correct,length_map,<-Zlength_correct,row_window_length by lia. lia.
 - intros j Hj. rewrite Zlength_sublist in Hj by lia.
   rewrite Znth_sublist by lia.
   rewrite Znth_map_poly with (d':=N.of32 0) by (rewrite row_window_length by lia;lia).
   unfold row_window. rewrite nth_zgen by lia.
   unfold row_float. destruct (HS (ch+j) ltac:(lia)) as [f Hf].
   replace (j+(row_ix E pix row+ch)) with (row_ix E pix row+(ch+j)) by lia.
   rewrite Hf. reflexivity.
Qed.
Lemma pool_valid_table : forall E pix,
 pool_valid E ->0<=pix<env_pixels E ->
 table_at E pix=env_pbase E+8*table_ix E pix /\
 0<=table_ix E pix /\table_ix E pix+env_rows E<=Zlength(env_P E).
Proof.
 intros E pix HV HP. unfold pool_valid in HV.
 destruct HV as (_&_&_&_&_&_&_&H). specialize(H pix HP). tauto.
Qed.
Lemma env_window_read : forall E pix row ch vl,
 pool_valid E ->0<=pix<env_pixels E ->0<=row<env_rows E ->0<=ch->0<=vl->ch+vl<=env_channels E ->
 FloatArray.mixed_full (env_fbase E) (Zlength(env_F E)) (env_F E) |--
 FloatArray.full (row_at E pix row+4*ch) vl (row_window E pix row ch vl) **
 float_window_frame (env_fbase E) (Zlength(env_F E)) (env_F E) (row_ix E pix row+ch) vl.
Proof.
 intros E pix row ch vl HV HP HR HC HL HB.
 destruct (pool_valid_row E pix row HV HP HR) as [HA [HI [HE HS]]].
 rewrite HA. replace (env_fbase E+4*row_ix E pix row+4*ch) with (env_fbase E+(row_ix E pix row+ch)*4) by lia.
 apply float_window_read;try lia. apply row_window_some;assumption.
Qed.
Lemma env_window_restore : forall E pix row ch vl,
 pool_valid E ->0<=pix<env_pixels E ->0<=row<env_rows E ->0<=ch->0<=vl->ch+vl<=env_channels E ->
 FloatArray.full (row_at E pix row+4*ch) vl (row_window E pix row ch vl) **
 float_window_frame (env_fbase E) (Zlength(env_F E)) (env_F E) (row_ix E pix row+ch) vl |--
 FloatArray.mixed_full (env_fbase E) (Zlength(env_F E)) (env_F E).
Proof.
 intros E pix row ch vl HV HP HR HC HL HB.
 destruct (pool_valid_row E pix row HV HP HR) as [HA [HI [HE HS]]].
 rewrite HA. replace (env_fbase E+4*row_ix E pix row+4*ch) with (env_fbase E+(row_ix E pix row+ch)*4) by lia.
 sep_apply (FloatArray.full_to_mixed_full (env_fbase E+(row_ix E pix row+ch)*4) vl (row_window E pix row ch vl)).
 rewrite <- (row_window_some E pix row ch vl HV HP HR HC HL HB).
 apply float_window_restore;try lia.
Qed.
Lemma pool_scan_app_nonempty : forall a xs ys,
 pool_scan ((a::xs)++ys)=bit_scan ys (pool_scan (a::xs)).
Proof. intros;change(bit_scan (xs++ys) (initial_cell a)=bit_scan ys(bit_scan xs(initial_cell a)));apply bit_scan_app. Qed.
Lemma pool_value_step : forall E pix ch r,0<r ->
 pool_value E pix ch (r+1)=bit_step (pool_value E pix ch r) (row_candidate E pix ch r).
Proof.
 intros E pix ch r Hr. unfold pool_value,row_candidates.
 assert(Hlen:Z.to_nat(r+1)=(Z.to_nat r+1)%nat)by lia.
 rewrite Hlen,Zseq_app,map_app. rewrite Z2Nat.id by lia. cbn [Zseq map].
 assert(Hn:exists n,Z.to_nat r=S n)by(destruct(Z.to_nat r)eqn:H;[lia|eauto]).
 destruct Hn as [n Hn];rewrite Hn. cbn [Zseq map].
 rewrite pool_scan_app_nonempty. cbn [bit_scan].
 replace (0+r) with r by lia. reflexivity.
Qed.
Lemma env_table_read : forall E pix row,
 pool_valid E ->0<=pix<env_pixels E ->0<=row<env_rows E ->
 PtrArray.full (env_pbase E) (Zlength(env_P E)) (env_P E) |--
 PtrArray.missing_i (env_pbase E) (table_ix E pix+row) 0 (Zlength(env_P E)) (env_P E) **
 (env_pbase E+8*(table_ix E pix+row)) # Ptr |-> row_ptr E pix row.
Proof.
 intros E pix row HV HP HR. destruct(pool_valid_table E pix HV HP)as[HA[HI HE]].
 pose proof(PtrArray.full_split_to_missing_i (env_pbase E) (table_ix E pix+row) (Zlength(env_P E)) (env_P E) 0 ltac:(lia))as H.
 unfold StorePtrAsElement.storeA in H. change ptr_size_Z with 8 in H.
 replace(env_pbase E+(table_ix E pix+row)*8)with(env_pbase E+8*(table_ix E pix+row))in H by lia.
 unfold row_ptr. sep_apply H. entailer!.
Qed.
Lemma env_table_restore : forall E pix row,
 pool_valid E ->0<=pix<env_pixels E ->0<=row<env_rows E ->
 PtrArray.missing_i (env_pbase E) (table_ix E pix+row) 0 (Zlength(env_P E)) (env_P E) **
 (env_pbase E+8*(table_ix E pix+row)) # Ptr |-> row_ptr E pix row |--
 PtrArray.full (env_pbase E) (Zlength(env_P E)) (env_P E).
Proof.
 intros E pix row HV HP HR. destruct(pool_valid_table E pix HV HP)as[HA[HI HE]].
 pose proof(PtrArray.missing_i_merge_to_full (env_pbase E) (table_ix E pix+row) (Zlength(env_P E)) (row_ptr E pix row) (env_P E) ltac:(lia))as H.
 unfold StorePtrAsElement.storeA in H. change ptr_size_Z with 8 in H.
 replace(env_pbase E+(table_ix E pix+row)*8)with(env_pbase E+8*(table_ix E pix+row))in H by lia.
 unfold row_ptr in H. rewrite replace_Znth_Znth in H by(rewrite Zlength_correct;lia).
 eapply derivable1_trans;[apply derivable1_sepcon_comm|exact H].
Qed.
Lemma pool_valid_output : forall E pix,
 pool_valid E ->0<=pix<env_pixels E ->
 output_at E pix=env_obase E+4*output_ix E pix /\
 0<=output_ix E pix /\output_ix E pix+env_channels E+3<=Zlength(env_O E) /\
 index_at E pix=env_ibase E+4*index_ix E pix /\
 0<=index_ix E pix /\index_ix E pix+env_channels E+3<=Zlength(env_I E).
Proof.
 intros E pix HV HP. unfold pool_valid in HV.
 destruct HV as (_&_&_&_&_&_&_&H). specialize(H pix HP). tauto.
Qed.
Lemma patch_cells_length : forall A (S X:list A) i k,
 0<=i->0<=k->i+k<=Zlength S->Zlength X=k->Zlength(patch_cells S i k X)=Zlength S.
Proof.
 intros;unfold patch_cells;rewrite !Zlength_app,!Zlength_sublist by lia;lia.
Qed.
Lemma result_values_length : forall E pix rows first count,0<=count->Zlength(result_values E pix rows first count)=count.
Proof. intros;unfold result_values;rewrite Zlength_correct,length_map,Zseq_length;lia. Qed.
Lemma result_indices_length : forall E pix rows first count,0<=count->Zlength(result_indices E pix rows first count)=count.
Proof. intros;unfold result_indices;rewrite Zlength_correct,length_map,Zseq_length;lia. Qed.
Lemma completed_lengths : forall E n,
 pool_valid E ->Z.of_nat n<=env_pixels E ->
 Zlength(fst(completed_pixels E n))=Zlength(env_O E) /\ Zlength(snd(completed_pixels E n))=Zlength(env_I E).
Proof.
 intros E n HV;induction n as[|n IH];intros Hn;[split;reflexivity|].
 destruct(IH ltac:(lia))as[HO HI].
 destruct(pool_valid_output E (Z.of_nat n) HV ltac:(lia))as[HA[HB[HC[HD[HE HF]]]]].
 assert(Hchannels:0<env_channels E)by(unfold pool_valid in HV;tauto).
 cbn [completed_pixels]. unfold pixel_write;cbn [fst snd].
 split;rewrite patch_cells_length;try assumption;try lia.
 all: first [rewrite Zlength_correct,length_map,<-Zlength_correct,result_values_length by lia;reflexivity
             |rewrite Zlength_correct,length_map,<-Zlength_correct,result_indices_length by lia;reflexivity].
Qed.
Lemma prefix_lengths : forall E pix done,
 pool_valid E ->0<=pix<env_pixels E ->0<=done<=env_channels E ->
 Zlength(prefix_output E pix done)=Zlength(env_O E) /\ Zlength(prefix_index E pix done)=Zlength(env_I E).
Proof.
 intros E pix done HV HP HD.
 destruct(completed_lengths E (Z.to_nat pix) HV ltac:(rewrite Z2Nat.id by lia;lia))as[HO HI].
 destruct(pool_valid_output E pix HV HP)as[HA[HB[HC[HG[HE HF]]]]].
 unfold prefix_output,prefix_index,channel_prefix,pixel_write;cbn [fst snd].
 split;rewrite patch_cells_length;try assumption;try lia.
 all: first [rewrite Zlength_correct,length_map,<-Zlength_correct,result_values_length by lia;reflexivity
             |rewrite Zlength_correct,length_map,<-Zlength_correct,result_indices_length by lia;reflexivity].
Qed.
Lemma loaded_window_row_match : forall E pix row ch vl T,
 0<=vl ->row_match E pix row ch vl (R.rv_vle_f32_list vl (row_window E pix row ch vl)++T).
Proof.
 intros E pix row ch vl T HV j Hj.
 rewrite lane_app_prefix with(n:=vl)by(try assumption;unfold R.rv_vle_f32_list;apply length_rvv_vgen;lia).
 unfold R.rv_vle_f32_list. rewrite nth_rvv_vgen by assumption.
 unfold row_window. rewrite nth_zgen by assumption. reflexivity.
Qed.
Lemma pool_value_one : forall E pix ch,pool_value E pix ch 1=(row_bits E pix 0 ch,0).
Proof. reflexivity. Qed.
Lemma initialized_registers : forall E pix ch vl V T,
 row_match E pix 0 ch vl V ->
 regs_match E pix ch 1 vl V (R.rv_vmv_v_x_u32_list vl 0++T).
Proof.
 intros E pix ch vl V T HX j Hj.
 rewrite lane_app_prefix with(n:=vl)by(try assumption;unfold R.rv_vmv_v_x_u32_list;apply length_rvv_vgen;lia).
 unfold R.rv_vmv_v_x_u32_list. rewrite nth_rvv_vgen by assumption.
 rewrite HX by assumption. rewrite pool_value_one. reflexivity.
Qed.
Lemma rvv_register_update : forall E pix ch r vl V I X idx Tm Tv Ti,
 0<r ->regs_match E pix ch r vl V I ->row_match E pix r ch vl X ->idx=pool_u32 r ->
 let M:=R.rv_vmfgt_vv_list vl X V++Tm in
 regs_match E pix ch (r+1) vl
   (R.rv_vmerge_vvm_list vl V X M++Tv) (R.rv_vmerge_vxm_list vl I idx M++Ti).
Proof.
 intros E pix ch r vl V I X idx Tm Tv Ti Hr HR HX Hidx;cbv zeta.
 intros j Hj.
 rewrite !lane_app_prefix with(n:=vl)by(try assumption;first[apply length_rvv_vgen|unfold R.rv_vmerge_vvm_list,R.vmap3;apply length_rvv_vgen|unfold R.rv_vmerge_vxm_list,R.vmap2;apply length_rvv_vgen];lia).
 change((N.lane j (R.rv_vmerge_vvm_list vl V X (R.rv_vmfgt_vv_list vl X V++Tm)),N.lane j (R.rv_vmerge_vxm_list vl I idx (R.rv_vmfgt_vv_list vl X V++Tm)))=pool_value E pix (ch+j) (r+1)).
 assert(HV:0<=N.lane j V<4294967296).
 { pose proof(pool_value_valid E pix (ch+j) r Hr)as Hvalid. specialize(HR j Hj). apply(f_equal fst)in HR. cbn [fst]in HR. rewrite HR. exact(proj1 Hvalid). }
 assert(HXr:0<=N.lane j X<4294967296)by(rewrite HX by assumption;apply row_bits_range).
 pose proof(rvv_update_lane vl V I X idx Tm j Hj HV HXr)as HU.
 unfold rvv_update_lists in HU. cbn [fst snd]in HU. rewrite HU.
 rewrite (HR j Hj),(HX j Hj),Hidx. unfold pool_u32.
 rewrite pool_value_step by assumption. reflexivity.
Qed.
