Require Import C03Msg35Support.GroupTail IgemmCursor.
From Coq Require Import ZArith Lia.
From C03Gemm Require Import GemmModel.
Local Open Scope Z_scope.
Lemma panel_bounds n c:
 0<c<=n ->0<=(n-c)÷8<panel_count n.
Proof.
 intros HC;pose proof(group_segment_bounds n c 0 0 HC ltac:(lia) ltac:(lia)).
 unfold panel_count;rewrite <-Z.quot_div_nonneg by lia;lia.
Qed.
Lemma panel_base n c:
 Z.rem(n-c)8=0 ->8*((n-c)÷8)=n-c.
Proof. intros HR;pose proof(Z.quot_rem(n-c)8 ltac:(lia));lia. Qed.
Lemma cursor_next n k e ba bw bc c:
 8<=c<=n ->Z.rem(n-c)8=0 ->
 ig_cursor n k e ba bw bc (c-8) ba
 (bw+32*(e*k+1)*((n-c)÷8+1))(bc+4*(n-c)+32).
Proof.
 intros HC HR;destruct(Z.eq_dec c 8)as[->|Hne];[left;lia|right].
 assert(HCpos:0<c-8)by lia.
 assert(HMod:(n-c) mod 8=0)by(rewrite <-Z.rem_mod_nonneg by lia;assumption).
 replace(n-(c-8))with(n-c+1*8)by ring.
 rewrite Z.mod_add by lia;rewrite HMod.
 rewrite Z.div_add by lia.
 rewrite Z.quot_div_nonneg by lia.
 repeat split;try lia;ring.
Qed.
