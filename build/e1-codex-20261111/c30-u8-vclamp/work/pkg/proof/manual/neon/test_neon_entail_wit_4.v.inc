Proof.
 unfold test_neon_entail_wit_4;right;intros.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 subst input output;rewrite ?Z.quot_1_r in *.
 c30_models.
 replace (batch_pre - (batch_pre-k_2)) with k_2 by lia.
 replace (batch_pre - ((batch_pre-k_2)-8)) with (k_2+8) by lia.
 rewrite <-c30_prefix_append by lia.
 entailer!.
 f_equal.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite !RvvModel.Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite RvvModel.Zlength_vgen in Hj by lia;rewrite !RvvModel.Znth_vgen by lia;c30_small.
Qed.
