From KernelRvv Require Import kernel_goal Tactics.
From MaxPool Require Import WindowFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_rvv_entail_wit_7 : test_rvv_entail_wit_7.
Proof.
 unfold test_rvv_entail_wit_7;left;k_intro.
 change sizeof(CHAR)with(1:Z)in *.
 rewrite Z.mul_1_r in PreH36.
 rewrite <-PreH21,<-PreH22,<-PreH28.
 rewrite Z.mul_1_r,PreH36,Z.sub_diag,Z.quot_0_l by lia.
 assert(Hwindow:mp_window F (mp_rvv_row_cursor PT input input_offset 0 channel_chunk_offset) vl).
 { pose proof PreH16 as[Hnd HG];specialize(HG(output_pixels_pre-output_pixels)ltac:(lia)).
   rewrite <-PreH21,<-PreH22 in HG;destruct HG as[[HP HR]HW].
   specialize(HR 0 ltac:(unfold mp_pointer_count;lia));destruct HR as[Hwin Hpad].
   unfold mp_rvv_row_cursor;rewrite Z.mul_0_r,Z.add_0_r in *.
   eapply mp_window_suffix;[exact Hwin|lia|lia|lia]. }
 pose proof(proj2(mp_read_view F (mp_rvv_row_cursor PT input input_offset 0 channel_chunk_offset) vl ltac:(lia) Hwindow)) as Hrestore.
 sepcon_assoc_change;set_String_name.
 lazymatch type of Hrestore with ?P |-- _=>let L:=(sepconlistasrts P)in sep_apply_L L Hrestore end.
 sepcon_assoc_change;subst_all_strings.
 Exists (app (rv_vle_f32_list vl (sublist 0 vl (mp_read_values F (mp_rvv_row_cursor PT input input_offset 0 channel_chunk_offset) vl))) T).
 unfold mp_input_mem.
 entailer_with ltac:(first[assumption|unfold mp_pointer_count;lia]).
 unfold mp_rvv_acc_rel;intros j Hj.
 rewrite app_Znth1 by(rewrite Zlength_vle_f32 by lia;lia).
 unfold rv_vle_f32_list;rewrite Znth_vgen by lia.
 rewrite Znth_sublist0 by lia.
 unfold mp_read_values;rewrite mp_values_n_Znth by(rewrite Z2Nat.id by lia;lia).
 rewrite mp_rvv_acc_one;unfold mp_rvv_input_word,mp_rvv_row_cursor.
 rewrite Z.mul_0_r,Z.add_0_r;f_equal;f_equal;lia.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_7.
