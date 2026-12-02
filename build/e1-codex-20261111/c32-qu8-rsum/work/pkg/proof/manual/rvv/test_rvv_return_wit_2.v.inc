Proof. unfold test_rvv_return_wit_2;right;pre_process.
assert (Hb:batch=0) by lia;subst batch;subst retval.
rewrite ?Z.sub_0_r in *. entailer!.
change (rs_mod(Init+rs_mod(Znth 0 C 0))=rs_mod(Init+rs_pref A batch_pre)).
match goal with H:rs_mod(Znth 0 C 0)=rs_mod(rs_pref A batch_pre) |- _ => rewrite H end.
apply rs_mod_add_r.
Qed.
