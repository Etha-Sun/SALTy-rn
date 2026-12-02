From Coq Require Import ZArith List Lia Ring FunctionalExtensionality.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From Dwconv Require Export RvvRegisterBridge OutputProgress.
From Dwconv Require Import Schedules.
Local Open Scope Z_scope.
Definition rb_loaded F P D base vl pixel lo hi T0 T1 T2 T3 T4 T5 T6 U0 U1 U2 U3 U4 :=
 rb_vector vl
 (app(dw_vload F(dw_weights D+16*base)vl)T0)
 (app(dw_vload F(dw_input_row P D pixel 0+4*base)vl)T4)
 (app(dw_vload F(dw_weights D+16*base+4*vl)vl)T1)
 (app(dw_vload F(dw_input_row P D pixel 1+4*base)vl)T5)
 (app(dw_vload F(dw_weights D+16*base+8*vl)vl)T2)
 (app(dw_vload F(dw_input_row P D pixel 2+4*base)vl)T6)
 (app(dw_vload F(dw_weights D+16*base+12*vl)vl)T3)
 (bits_of_fp32 lo)(bits_of_fp32 hi)U0 U1 U2 U3 U4.
Lemma rb_loaded_lane : forall F P D base vl pixel lo hi T0 T1 T2 T3 T4 T5 T6 U0 U1 U2 U3 U4 j,
 0<=j<vl -> fp32_of_bits(Znth j(rb_loaded F P D base vl pixel lo hi T0 T1 T2 T3 T4 T5 T6 U0 U1 U2 U3 U4)0)=
 dw_b_value F P D base vl pixel j lo hi.
Proof.
 intros. unfold rb_loaded. rewrite rb_vector_lane by lia.
 repeat rewrite dw_rvv_load_lane by lia.
 unfold dw_b_value,b_value,bopt_lane,dw_bitmem,dw_weights,dw_input_row.
 replace(weights D+16*base+4*j)with(weights D+4*(4*base+0*vl+j))by ring.
 replace(weights D+16*base+4*vl+4*j)with(weights D+4*(4*base+1*vl+j))by ring.
 replace(weights D+16*base+8*vl+4*j)with(weights D+4*(4*base+2*vl+j))by ring.
 replace(weights D+16*base+12*vl+4*j)with(weights D+4*(4*base+3*vl+j))by ring.
 replace(input_row(dw_ptr_get P)D pixel 0+4*base+4*j)with(input_row(dw_ptr_get P)D pixel 0+4*(base+j))by ring.
 replace(input_row(dw_ptr_get P)D pixel 1+4*base+4*j)with(input_row(dw_ptr_get P)D pixel 1+4*(base+j))by ring.
 replace(input_row(dw_ptr_get P)D pixel 2+4*base+4*j)with(input_row(dw_ptr_get P)D pixel 2+4*(base+j))by ring.
 reflexivity.
Qed.
Print Assumptions rb_loaded_lane.
Lemma rb_Zseq_map : forall n start,
 Zseq(Z.of_nat start)n=map Z.of_nat(seq start n).
Proof. induction n;intros;cbn[Zseq seq map];[reflexivity|].
 f_equal. replace(Z.succ(Z.of_nat start))with(Z.of_nat(S start))by lia. apply IHn. Qed.
Lemma rb_store_values : forall F P D base vl pixel lo hi T0 T1 T2 T3 T4 T5 T6 U0 U1 U2 U3 U4,
 0<=vl ->
 rv_vse_f32_list vl(rb_loaded F P D base vl pixel lo hi T0 T1 T2 T3 T4 T5 T6 U0 U1 U2 U3 U4)=
 map(fun i=>dw_b_value F P D base vl pixel(Z.of_nat i)lo hi)(seq 0(Z.to_nat vl)).
Proof.
 intros. unfold rv_vse_f32_list,vgen.
 pose proof(rb_Zseq_map (Z.to_nat vl) 0)as Hseq.
 change(Zseq 0 (Z.to_nat vl)=map Z.of_nat(seq 0(Z.to_nat vl)))in Hseq.
 rewrite Hseq,map_map.
 apply map_ext_in. intros i Hi. apply rb_loaded_lane.
 apply in_seq in Hi. rewrite <- (Z2Nat.id vl) by lia. lia.
Qed.
Lemma rb_pixel_span : forall F P D base vl pixel lo hi O,
 dw_B_pixel F P D base vl pixel lo hi O=
 dw_write_span O(dw_output_at D pixel+4*base)
 (map(fun i=>dw_b_value F P D base vl pixel(Z.of_nat i)lo hi)(seq 0(Z.to_nat vl))).
Proof.
 intros. unfold dw_B_pixel.
 replace (fun(s:DwOutput)(lane:nat)=>dw_output_put s(dw_output_at D pixel+4*(base+Z.of_nat lane))
 (dw_b_value F P D base vl pixel(Z.of_nat lane)lo hi))with
 (fun(s:DwOutput)(lane:nat)=>dw_output_put s((dw_output_at D pixel+4*base)+4*Z.of_nat lane)
 (dw_b_value F P D base vl pixel(Z.of_nat lane)lo hi))by
 (apply functional_extensionality;intro s;apply functional_extensionality;intro lane;f_equal;ring).
 rewrite dw_fold_seq_span. rewrite Z.mul_0_r,Z.add_0_r. reflexivity.
Qed.
Lemma rb_pixel_step : forall vf F P W D base vl pixel lo hi O ST T0 T1 T2 T3 T4 T5 T6 U0 U1 U2 U3 U4,
 0<=pixel<dw_width D ->0<=base ->0<=vl ->base+vl<=dw_channels D ->
 dw_result_related W D O(dw_B_inner_progress vf F P D base vl pixel lo hi O)ST ->
 dw_result_related W D O(dw_B_inner_progress vf F P D base vl(pixel+1)lo hi O)
 (dw_write_span ST(dw_output_at D pixel+4*base)
 (rv_vse_f32_list vl(rb_loaded F P D base vl pixel lo hi T0 T1 T2 T3 T4 T5 T6 U0 U1 U2 U3 U4))).
Proof.
 intros vf F P W D base vl pixel lo hi O ST T0 T1 T2 T3 T4 T5 T6 U0 U1 U2 U3 U4 Hp Hb Hv Hend Hr.
 unfold dw_B_inner_progress. rewrite dw_B_pixels_step by lia.
 rewrite rb_pixel_span,rb_store_values by lia.
 eapply dw_related_span;[|exact Hr|].
 - assert(Hrefl:forall L:list fp32,Forall2 dw_observe L L).
   { induction L;constructor;auto. apply dw_observe_refl. }
   apply Hrefl.
 - intros i Hi. rewrite Zlength_correct,length_map,seq_length in Hi.
   rewrite Z2Nat.id in Hi by lia. unfold dw_written.
   unfold dw_width in Hp. unfold dw_channels in Hend.
   exists pixel,(base+i). repeat split;try assumption;lia.
Qed.
Print Assumptions rb_pixel_step.
