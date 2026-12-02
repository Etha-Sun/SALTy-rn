From Coq Require Import ZArith Lia.
From Qs8Rdsum Require Import NeonState.
Require Import KernelMemoryFacts NeonControlFacts.
Local Open Scope Z_scope.
Lemma e1_selected_row : forall M b rows ch s col r cb j p zero width,
 (forall q,rd_present M q ->0<=q<=18446744073709551615) ->
 e1_inputs M b rows ch s ->e1_zero M zero rows ch ->
 0<r<=rows ->0<cb<=e1_min252 r ->0<=j<=6 ->
 (rows-r)mod 252=0 ->(e1_min252 r-cb)mod 7=0 ->
 0<=col ->0<width ->col+width<=ch+7 ->width<=Z.max 8(Z.min 32 ch) ->
 e1_selected cb j p (e1_u64(b+col+(rows-r+(e1_min252 r-cb)+j)*s))zero ->
 rd_window M p width /\
 (forall off,0<=off<width ->rd_get M(p+off)=
   if j<?cb then rd_get M(b+(rows-r+(e1_min252 r-cb)+j)*s+(col+off))else 0).
Proof.
 intros M b rows ch s col r cb j p zero width HA Hin Hz Hr Hcb Hj Hprogress Hstep Hcol Hw Hspan Hzwidth Hsel.
 pose proof(e1_min252_range r ltac:(lia))as Hmin.
 destruct Hsel as[[Hlive Hp]|[Hdead Hp]];subst p.
 - assert(Hrow:0<=rows-r+(e1_min252 r-cb)+j<rows)by lia.
   assert(W:rd_window M (b+(rows-r+(e1_min252 r-cb)+j)*s+col)width).
   { apply e1_inputs_window with(rows:=rows)(ch:=ch);assumption. }
   replace(b+col+(rows-r+(e1_min252 r-cb)+j)*s)with
    (b+(rows-r+(e1_min252 r-cb)+j)*s+col)by ring.
   assert(P:rd_present M(b+(rows-r+(e1_min252 r-cb)+j)*s+col)).
   { pose proof(W 0 ltac:(lia))as P;rewrite Z.add_0_r in P;exact P. }
   rewrite e1_u64_in_range by(apply HA;exact P).
   split;[exact W|]. intros. assert(E:(j<?cb)=true)by(apply Z.ltb_lt;lia).
   rewrite E;f_equal;ring.
 - assert(N:rows mod 7<>0).
   { apply e1_small_batch_needs_zero with(r:=r)(cb:=cb);lia. }
   destruct Hz as[Zbad|[Hz [W V]]];[contradiction|].
   split;[intros off Ho;apply W;lia|].
   intros off Ho;assert(E:(j<?cb)=false)by(apply Z.ltb_ge;lia);rewrite E;apply V;lia.
Qed.
Print Assumptions e1_selected_row.
