From Coq Require Import ZArith Lia.
From VektoRvv Require Import RvvModel.
From Dwconv Require Export RvvStoreBridge ChunkProgress.
Local Open Scope Z_scope.
Lemma rb_chunk_finish : forall N vf F P W D base vl lo hi O ST T0 T1 T2 T3 T4 T5 T6 U0 U1 U2 U3 U4,
 0<N ->vsl_ok N vf ->0<dw_channels D ->0<dw_width D ->
 dw_B_cursor vf(dw_channels D)base ->0<=base<dw_channels D ->vl=vf(dw_channels D-base) ->
 dw_result_related W D O(dw_B_inner_progress vf F P D base vl(dw_width D-1)lo hi O)ST ->
 dw_result_related W D O(dw_B_progress vf F P D(base+vl)lo hi O)
 (dw_write_span ST(dw_output_at D(dw_width D-1)+4*base)
 (rv_vse_f32_list vl(rb_loaded F P D base vl(dw_width D-1)lo hi T0 T1 T2 T3 T4 T5 T6 U0 U1 U2 U3 U4))).
Proof.
 intros N vf F P W D base vl lo hi O ST T0 T1 T2 T3 T4 T5 T6 U0 U1 U2 U3 U4 Hn Hvs Hc Hw Hcursor Hb Hvl Hr.
 pose proof(dw_vf_bounds N vf(dw_channels D-base)Hn Hvs ltac:(lia))as Hv.
 assert(Hvl0:0<=vl)by lia.
 assert(Hend:base+vl<=dw_channels D)by lia.
 pose proof(rb_pixel_step vf F P W D base vl(dw_width D-1)lo hi O ST
  T0 T1 T2 T3 T4 T5 T6 U0 U1 U2 U3 U4 ltac:(lia) ltac:(lia) Hvl0 Hend Hr)as Hstep.
 replace(dw_width D-1+1)with(dw_width D)in Hstep by lia.
 assert(Hmodel:dw_B_progress vf F P D(base+vl)lo hi O=
  dw_B_inner_progress vf F P D base vl(dw_width D)lo hi O).
 { unfold dw_channels in *. subst vl.
   rewrite(dw_B_progress_step N vf F P D base lo hi O)by(try assumption;lia).
   reflexivity. }
 rewrite Hmodel. exact Hstep.
Qed.
Print Assumptions rb_chunk_finish.
