From Coq Require Import ZArith Lia Ring.
From Dwconv Require Export SourceAddresses HeapBounds.
Local Open Scope Z_scope.
Lemma dw_output_step_address : forall D pixel,0<=pixel ->
 word64(dw_output_at D pixel+(4*dw_channels D+dw_out_increment D))=
 dw_output_at D(pixel+1).
Proof. intros. unfold dw_output_at,dw_channels,dw_out_increment.
 pose proof(dw_address_next (output D)(4*channels D+output_increment D)pixel H)as Hnext.
 rewrite dw_word64_add in Hnext. exact Hnext. Qed.
Lemma dw_output_chunk_address : forall F P W D pixel base,
 dw_output_addresses W -> dw_valid F P W D ->
 0<=pixel<dw_width D -> 0<=base<dw_channels D ->
 word64(dw_output_at D pixel+4*base)=dw_output_at D pixel+4*base.
Proof.
 intros F P W D pixel base Hb Hv Hp Hbase.
 pose proof(dw_valid_output_window F P W D pixel base 1 Hv Hp ltac:(lia) ltac:(lia) ltac:(lia))as Hw.
 pose proof(dw_write_window_bounds W _ 1 Hb Hw ltac:(lia))as Hrange.
 unfold word64. apply Z.mod_small. lia.
Qed.
Lemma dw_output_chunk_next : forall F P W D pixel base,
 dw_output_addresses W ->dw_valid F P W D ->
 0<=pixel ->pixel+1<dw_width D ->0<=base<dw_channels D ->
 word64((dw_output_at D pixel+4*base)+word64(4*dw_channels D+dw_out_increment D))=
 dw_output_at D(pixel+1)+4*base.
Proof.
 intros F P W D pixel base Hb Hv Hp Hnext Hbase.
 rewrite dw_word64_add_r.
 replace(dw_output_at D pixel+4*base+(4*dw_channels D+dw_out_increment D))with
 ((dw_output_at D pixel+(4*dw_channels D+dw_out_increment D))+4*base)by ring.
 rewrite <-(dw_word64_add_l (dw_output_at D pixel+(4*dw_channels D+dw_out_increment D))(4*base)).
 rewrite dw_output_step_address by assumption.
 eapply dw_output_chunk_address;eauto;lia.
Qed.
Print Assumptions dw_output_chunk_next.
