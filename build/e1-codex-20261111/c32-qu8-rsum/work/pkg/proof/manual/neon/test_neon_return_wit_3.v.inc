Proof. unfold test_neon_return_wit_3; right; pre_process;subst.
rewrite Z.sub_0_r in *. entailer!.
change (rs_mod(Init+n_vaddvq_u32 C)=rs_mod(Init+rs_pref A batch_pre)).
rewrite neon_reduce_sum by assumption.
match goal with H:rs_mod(rs_sum C)=rs_mod(rs_pref A batch_pre) |- _ => rewrite H end.
apply rs_mod_add_r.
Qed.
