From Coq Require Import ZArith List Lia.
From VektoRvv Require Import RvvModel.
From Dwconv Require Export CallWitnessHeap FieldLayoutGap.
Local Open Scope Z_scope.
Lemma cw_param_cells_present : dw_present cw_F 512 /\ dw_present cw_F 516.
Proof.
 split;apply cex_address_present;unfold cw_F,cw_params;rewrite map_app,!hw_map_fst;
 apply in_or_app;right;cbn[hw_addresses];[left;reflexivity|right;left;reflexivity].
Qed.
Lemma cw_bound_values : dw_same cex_lo(dw_get cw_F 512) /\ dw_same cex_hi(dw_get cw_F 516).
Proof. split;vm_compute;reflexivity. Qed.
Lemma hw_addresses_lower : forall n p q,In q(hw_addresses p n) ->p<=q.
Proof.
 induction n;intros p q H;cbn[hw_addresses]in H;[contradiction|].
 destruct H as[He|H];[subst q;lia|pose proof(IHn(p+4)q H);lia].
Qed.
Lemma hw_addresses_nodup : forall n p,NoDup(hw_addresses p n).
Proof.
 induction n;intros p;cbn[hw_addresses];constructor.
 - intro H;pose proof(hw_addresses_lower n(p+4)p H);lia.
 - apply IHn.
Qed.
Lemma cw_distinct_A : dw_distinct cw_WA.
Proof. apply hw_addresses_nodup. Qed.
Lemma cw_distinct_B : dw_distinct cw_WB.
Proof. apply hw_addresses_nodup. Qed.
Definition cw_vf(N avl:Z):Z := Z.min avl N.
Lemma cw_vf_ok : forall N,0<N ->vsl_ok N(cw_vf N).
Proof.
 intros N HN a Ha. unfold cw_vf,vsetvl_rel.
 destruct(Z_le_dec a N)as[Hle|Hgt].
 - left;split;[assumption|apply Z.min_l;assumption].
 - rewrite Z.min_r by lia. destruct(Z_lt_dec a(2*N))as[Hlt|Hge];[right;left|right;right];lia.
Qed.
Print Assumptions cw_param_cells_present.
Print Assumptions cw_vf_ok.
