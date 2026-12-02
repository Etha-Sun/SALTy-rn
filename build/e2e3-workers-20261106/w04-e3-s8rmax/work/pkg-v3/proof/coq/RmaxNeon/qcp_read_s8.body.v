Lemma proof_of_qcp_read_s8_entail_wit_1 : qcp_read_s8_entail_wit_1.
Proof.
  unfold qcp_read_s8_entail_wit_1; right; intros i_pre p_pre LL idx count base H1 H2 H3 H4.
  subst p_pre.
  sep_apply_l_atomic (CharArray.full_split_to_missing_i base (idx + i_pre) count LL 0).
  - dump_pre_spatial.
    lia.
  - replace (base + idx + i_pre * sizeof (CHAR)) with (base + (idx + i_pre))
      by (rewrite sizeof_char; lia).
    rewrite sizeof_char.
    replace (base + (idx + i_pre) * 1) with (base + (idx + i_pre)) by lia.
    cancel.
Qed.
Lemma proof_of_qcp_read_s8_entail_wit_2 : qcp_read_s8_entail_wit_2.
Proof.
  unfold qcp_read_s8_entail_wit_2; right; intros i_pre p_pre LL idx count base H1 H2 H3 H4.
  subst p_pre.
  replace (base + idx + i_pre * sizeof (CHAR)) with (base + (idx + i_pre) * sizeof (CHAR))
    by (rewrite sizeof_char; lia).
  eapply derivable1_trans; [ apply derivable1_sepcon_comm | ].
  sep_apply_l_atomic (CharArray.missing_i_merge_to_full base (idx + i_pre) count (Znth (idx + i_pre) LL 0) LL).
  - dump_pre_spatial.
    lia.
  - rewrite replace_Znth_Znth by lia.
    cancel.
Qed.
Lemma proof_of_qcp_read_s8_return_wit_1 : qcp_read_s8_return_wit_1.
Proof. unfold qcp_read_s8_return_wit_1; intros; entailer!. Qed.
