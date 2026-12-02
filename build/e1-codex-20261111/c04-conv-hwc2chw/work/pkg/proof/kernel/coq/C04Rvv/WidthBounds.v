(* Derived arithmetic facts used by the original B width-loop annotations. *)
From Coq Require Import ZArith Lia.
From C04Spec Require Import Model Memory.
From C04Rvv Require Import RowPrefixFacts.
Local Open Scope Z_scope.
Lemma rvv_width_bounds : forall n,0<n ->
 1<=(n+1)/2 /\6*((n+1)/2)<=3*n+3.
Proof.
 intros n HN;pose proof(Z.div_mod(n+1)2 ltac:(lia))as HD;
 pose proof(Z.mod_pos_bound(n+1)2 ltac:(lia))as HM.
 split;[apply Z.div_le_lower_bound;lia|lia].
Qed.
Lemma rvv_read_margin : forall n x ow,
 0<n ->ow=(n+1)/2-x ->6*ow+3<=3*n+6-6*x.
Proof. intros;pose proof(rvv_width_bounds n H);lia. Qed.
Lemma rvv_row_suffix_window : forall F input zero h n row x,
 0<h ->0<n ->b_prefix_domain F input zero h n ->0<=x<=(n+1)/2 ->
 window F(row_base input zero h n row-12+24*x)(3*n+6-6*x).
Proof.
 intros F input zero h n row x HH HN HP HX.
 pose proof(b_row_prefix_window F input zero h n row HH HN HP)as HW.
 pose proof(rvv_width_bounds n HN)as HB.
 eapply window_sub;[exact HW|lia|lia| |].
 - replace(row_base input zero h n row-12+24*x-(row_base input zero h n row-12))with((6*x)*4)by ring;apply Z.mod_mul;lia.
 - replace(row_base input zero h n row-12+24*x-(row_base input zero h n row-12))with((6*x)*4)by ring;rewrite Z.div_mul by lia;lia.
Qed.
Lemma rvv_weights_block_window : forall F input zero weights params h n top start finish cn block,
 input_domain F input zero weights params h n top start finish cn ->0<=block ->block<(cn+3)/4 ->
 window F(weights+448*block)112.
Proof.
 intros F input zero weights params h n top start finish cn block HD HB HE.
 assert(HW:window F weights(112*((cn+3)/4)))by(unfold input_domain in HD;tauto).
 eapply window_sub;[exact HW|lia|lia| |].
 - replace(weights+448*block-weights)with((112*block)*4)by ring;apply Z.mod_mul;lia.
 - replace(weights+448*block-weights)with((112*block)*4)by ring;rewrite Z.div_mul by lia;lia.
Qed.
Print Assumptions rvv_width_bounds.
Print Assumptions rvv_read_margin.
Print Assumptions rvv_row_suffix_window.
Print Assumptions rvv_weights_block_window.
