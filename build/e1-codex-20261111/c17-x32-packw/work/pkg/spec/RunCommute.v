From Coq Require Import ZArith List Lia Ring.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvStoreFacts RvvProgress.
Local Open Scope Z_scope.
Lemma c17_pair_put_nat : forall n F a b p O q v,
 q<p \/ p+8*Z.of_nat n<=q ->
 pw_pair_run_nat n F a b p(pw_output_put O q v)=
 pw_output_put(pw_pair_run_nat n F a b p O)q v.
Proof.
 induction n as [|n IH];intros F a b p O q v Hq;[reflexivity|].
 cbn[pw_pair_run_nat pw_write_pair]. rewrite IH by lia. unfold pw_write_pair.
 rewrite(c17_put_commute _ q (p+8*Z.of_nat n))by lia.
 rewrite(c17_put_commute _ q (p+8*Z.of_nat n+4))by lia. reflexivity.
Qed.
Lemma c17_pair_pair_nat : forall n m F a b c d p q O,
 p+8*Z.of_nat n<=q \/ q+8*Z.of_nat m<=p ->
 pw_pair_run_nat n F a b p(pw_pair_run_nat m F c d q O)=
 pw_pair_run_nat m F c d q(pw_pair_run_nat n F a b p O).
Proof.
 intros n m; induction m as[|m IH]; intros F a b c d p q O Hd;[reflexivity|].
 cbn[pw_pair_run_nat]. unfold pw_write_pair.
 rewrite c17_pair_put_nat by lia.
 rewrite c17_pair_put_nat by lia.
 rewrite IH by lia. reflexivity.
Qed.
Lemma c17_pair_pair : forall n m F a b c d p q O,
 0<=n ->0<=m ->p+8*n<=q \/ q+8*m<=p ->
 pw_pair_run n F a b p(pw_pair_run m F c d q O)=
 pw_pair_run m F c d q(pw_pair_run n F a b p O).
Proof.
 intros. unfold pw_pair_run. apply c17_pair_pair_nat.
 rewrite !Z2Nat.id by lia. assumption.
Qed.
Print Assumptions c17_pair_put_nat.
Print Assumptions c17_pair_pair.
Lemma c17_pair_pair_chunk : forall F a b c d p q done vl kc O,
 0<=done ->0<=vl ->done+vl<=kc ->p+8*kc<=q ->
 pw_pair_run vl F(c+4*done)(d+4*done)(q+8*done)
 (pw_pair_run vl F(a+4*done)(b+4*done)(p+8*done)
 (pw_pair_run done F c d q(pw_pair_run done F a b p O)))=
 pw_pair_run(done+vl)F c d q(pw_pair_run(done+vl)F a b p O).
Proof.
 intros F a b c d p q done vl kc O Hd Hv Hk Hsep.
 rewrite(c17_pair_pair vl done F(a+4*done)(b+4*done)c d(p+8*done)q
  (pw_pair_run done F a b p O))by lia.
 rewrite <- (pw_pair_run_chunk vl done F a b p O)by lia.
 rewrite <- (pw_pair_run_chunk vl done F c d q (pw_pair_run(done+vl)F a b p O))by lia.
 reflexivity.
Qed.
Print Assumptions c17_pair_pair_chunk.
Lemma c17_pair_put : forall n F a b p O q v,
 0<=n -> q<p \/ p+8*n<=q ->
 pw_pair_run n F a b p(pw_output_put O q v)=
 pw_output_put(pw_pair_run n F a b p O)q v.
Proof. intros. unfold pw_pair_run. apply c17_pair_put_nat. rewrite Z2Nat.id by lia;assumption. Qed.
Lemma c17_run_header : forall count F a b p G group tile O,
 0<=count ->p+8*count<=pw_tile_output G group tile ->
 pw_pair_run count F a b p(c17_header F G group tile O)=
 c17_header F G group tile(pw_pair_run count F a b p O).
Proof.
 intros count F a b p G group tile O Hn Hsep. unfold c17_header,pw_header.
 destruct(negb(Z.eqb(pw_bias G)0));destruct(Z.ltb(2*tile+1)(pw_channels G));
 unfold pw_write_pair;rewrite !c17_pair_put by lia;reflexivity.
Qed.
Print Assumptions c17_pair_put.
Print Assumptions c17_run_header.
