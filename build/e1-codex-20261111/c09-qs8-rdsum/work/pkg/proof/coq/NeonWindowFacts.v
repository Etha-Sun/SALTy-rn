From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From Qs8Rdsum Require Import NeonState.
Require Import KernelMemoryFacts.
Local Open Scope Z_scope.
Lemma rd_read_sublist : forall M p width off n,
 0<=off ->0<=n ->off+n<=width ->
 sublist off(off+n)(rd_read M p width)=rd_read M(p+off)n.
Proof.
 intros M p width off n Ho Hn Hw;apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite Zlength_sublist by(rewrite rd_read_length by lia;lia).
   rewrite rd_read_length by lia;lia.
 - intros j Hj;rewrite Zlength_sublist in Hj by(rewrite rd_read_length by lia;lia).
   rewrite Znth_sublist by lia;rewrite !rd_read_nth by lia;f_equal;ring.
Qed.
Print Assumptions rd_read_sublist.
