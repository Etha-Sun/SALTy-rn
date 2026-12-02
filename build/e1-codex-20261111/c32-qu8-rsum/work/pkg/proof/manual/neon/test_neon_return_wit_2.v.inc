Proof. unfold test_neon_return_wit_2;right;pre_process.
assert (Hb:batch_2=0) by lia;subst batch_2;subst retval.
rewrite ?Z.sub_0_r in *. entailer!.
change (rs_mod(Init+n_vaddvq_u32(n_vpadalq_u16 C_2 W))=rs_mod(Init+rs_pref A batch_pre)).
rewrite neon_reduce_sum by apply neon_pair16_length.
rewrite neon_pair16_sum by assumption.
match goal with H:rs_mod(rs_sum C_2+rs_sum W)=rs_mod(rs_pref A batch_pre) |- _ => rewrite H end.
apply rs_mod_add_r.
Qed.
