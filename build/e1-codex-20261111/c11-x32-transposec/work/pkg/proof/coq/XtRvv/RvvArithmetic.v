From Coq Require Import ZArith Lia.
From XtRvv Require Import NeonModel ObjectWindow RvvDomain.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.

Lemma xt_rinput_bounds : forall w h si r c nf,
 1<=w -> 1<=h -> 0<=si -> 0<=r<h -> 0<=c -> 0<=nf -> c+nf<=w ->
 0<=r*(si/4)+c /\ r*(si/4)+c+nf<=xt_nin w h si.
Proof.
 intros w h si r c nf Hw Hh Hs Hr Hc Hn Hcap.
 assert(Hd:0<=si/4) by (apply Z.div_pos;lia).
 pose proof(Z.div_mod (w+1) 2 ltac:(lia)).
 pose proof(Z.mod_pos_bound (w+1) 2 ltac:(lia)).
 unfold xt_nin. split;nia.
Qed.

Lemma xt_routput_bounds : forall w h so r vl c,
 1<=w -> 1<=h -> 0<=so -> 0<=c<w -> 0<=r -> 0<=vl -> r+vl<=h ->
 0<=r+c*(so/4) /\ r+c*(so/4)+vl<=xt_nout w h so.
Proof.
 intros w h so r vl c Hw Hh Hs Hc Hr Hv Hcap.
 assert(Hd:0<=so/4) by (apply Z.div_pos;lia).
 unfold xt_nout. split;nia.
Qed.

Lemma xt_rrow_offset_64 : forall w h si r,
 1<=w -> 1<=h -> 0<=si -> 0<=r<h ->
 4*xt_nin w h si<=9223372036854775807 ->
 unsigned_last_nbits (r*(si/4)) 64=r*(si/4).
Proof.
 intros w h si r Hw Hh Hs Hr Hspan.
 pose proof(xt_rinput_bounds w h si r 0 0 Hw Hh Hs Hr ltac:(lia) ltac:(lia) ltac:(lia)).
 unfold unsigned_last_nbits. change (2^64) with 18446744073709551616.
 apply Z.mod_small. lia.
Qed.

Lemma xt_rcolumn_offset_64 : forall w h so po c,
 1<=w -> 1<=h -> 0<=so -> 0<=po -> 0<=c<w ->
 po+4*xt_nout w h so<=18446744073709551615 ->
 unsigned_last_nbits (c*(so/4)) 64=c*(so/4).
Proof.
 intros w h so po c Hw Hh Hs Hp Hc Hspan.
 pose proof(xt_routput_bounds w h so 0 0 c Hw Hh Hs Hc ltac:(lia) ltac:(lia) ltac:(lia)).
 unfold unsigned_last_nbits. change (2^64) with 18446744073709551616.
 apply Z.mod_small. lia.
Qed.

Lemma xt_rload_span : forall w h si r vl c nf,
 1<=w -> 1<=h -> 0<=si -> si mod 4=0 ->
 4*xt_nin w h si<=9223372036854775807 ->
 0<=r -> 1<=vl -> r+vl<=h -> 0<=c -> 1<=nf -> c+nf<=w ->
 0<=4*(r*(si/4)+c) /\
 4*(r*(si/4)+c)+rv_stride_width nf vl<=4*xt_nin w h si /\
 0<=4*(r*(si/4)+c)+rv_stride_last vl (rv_decode_ustride si) /\
 4*(r*(si/4)+c)+rv_stride_last vl (rv_decode_ustride si)+
 rv_stride_width nf vl<=4*xt_nin w h si.
Proof.
 intros w h si r vl c nf Hw Hh Hs Hmod Hspan Hr Hv Hcap Hc Hnf Hcol.
 pose proof(xt_rinput_bounds w h si r c nf Hw Hh Hs ltac:(lia) Hc ltac:(lia) Hcol) as A.
 pose proof(xt_rinput_bounds w h si (r+vl-1) c nf Hw Hh Hs ltac:(lia) Hc ltac:(lia) Hcol) as B.
 pose proof(xt_effective_stride_row w h si (vl-1) Hw Hh Hs Hmod Hspan ltac:(lia)) as E.
 pose proof(Z.div_mod si 4 ltac:(lia)).
 unfold rv_stride_width,rv_stride_last.
 rewrite Z.max_r,Z.min_l by lia.
 rewrite E. repeat split;nia.
Qed.
Print Assumptions xt_rload_span.

Lemma xt_rwidth_bound : forall w h si,
 1<=w -> 1<=h -> 0<=si -> 4*xt_nin w h si<=9223372036854775807 ->
 w+8<18446744073709551616.
Proof.
 intros w h si Hw Hh Hs Hspan.
 pose proof(xt_rinput_bounds w h si 0 w 0 Hw Hh Hs ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.
