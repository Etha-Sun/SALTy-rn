From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From XtRvv Require Import NeonModel.
Local Open Scope Z_scope.

Lemma xt_input_geometry : forall W H S w h P,
  1<=W -> 1<=H -> 0<=S -> S mod 4=0 ->
  1<=w<=W -> 1<=h<=H -> 0<=P ->
  P+4*xt_nin W H S<=18446744073709551615 ->
  let c:=2*((W+1)/2-(w+1)/2) in
  let idx:=c+(H-h)*(S/4) in
  0<=idx /\ idx+2<=xt_nin W H S /\
  unsigned_last_nbits (P+8*((W+1)/2-(w+1)/2)+(H-h)*S) 64 = P+4*idx.
Proof.
  intros W H S w h P HW HH HS Hmod Hw Hh HP Halloc c idx.
  assert (HS4:0<=S/4) by (apply Z.div_pos;lia).
  assert (Hmon:(w+1)/2<=(W+1)/2) by (apply Z.div_le_mono;lia).
  assert (Hmin:1<=(w+1)/2) by (apply Z.div_le_lower_bound;lia).
  assert (Hc:0<=c /\ c+2<=2*((W+1)/2)) by (unfold c;lia).
  assert (Hrow:0<=(H-h)*(S/4)<=(H-1)*(S/4)) by nia.
  assert (Hi:0<=idx /\ idx+2<=xt_nin W H S) by (unfold idx,xt_nin;lia).
  assert (ES:S=4*(S/4)) by (pose proof(Z.div_mod S 4 ltac:(lia));lia).
  assert (Emul:(H-h)*S=4*((H-h)*(S/4))) by (rewrite ES at 1;ring).
  split;[tauto|]. split;[tauto|].
  replace (P+8*((W+1)/2-(w+1)/2)+(H-h)*S) with (P+4*idx)
    by (unfold idx,c;rewrite Emul;ring).
  unfold unsigned_last_nbits. change (2^64) with 18446744073709551616.
  apply Z.mod_small. nia.
Qed.

Lemma xt_column_geometry : forall W H S j r m P,
  1<=W -> 0<=S -> S mod 4=0 -> 0<=j<W ->
  0<=r -> 0<=m -> r+m<=H -> 0<=P ->
  P+4*xt_nout W H S<=18446744073709551615 ->
  let idx:=j*(S/4)+r in
  0<=idx /\ idx+m<=xt_nout W H S /\
  unsigned_last_nbits (P+j*S+4*r) 64=P+4*idx.
Proof.
  intros W H S j r m P HW HS Hmod Hj Hr Hm Hcap HP Halloc idx.
  assert (HS4:0<=S/4) by (apply Z.div_pos;lia).
  assert (Hi:0<=idx /\ idx+m<=xt_nout W H S)
    by (unfold idx,xt_nout;nia).
  assert (ES:S=4*(S/4)) by (pose proof(Z.div_mod S 4 ltac:(lia));lia).
  assert (Em:j*S=4*(j*(S/4))) by (rewrite ES at 1;ring).
  split;[tauto|]. split;[tauto|].
  replace (P+j*S+4*r) with (P+4*idx) by (unfold idx;rewrite Em;ring).
  unfold unsigned_last_nbits. change (2^64) with 18446744073709551616.
  apply Z.mod_small. nia.
Qed.

Lemma xt_neon_store_geometry : forall W H S w h P lane m,
  1<=W -> 0<=S -> S mod 4=0 -> 0<w<=W ->
  w*(W-w-2*((W+1)/2-(w+1)/2))=0 ->
  0<=h<=H -> 0<=m<=h -> 0<=P ->
  P+4*xt_nout W H S<=18446744073709551615 ->
  lane=0 \/ lane=1 ->
  let c:=2*((W+1)/2-(w+1)/2) in
  let delta:=if lane =? 0 then 0 else xt_ok 1 w S in
  let idx:=c*(S/4)+(H-h)+delta/4 in
  0<=idx /\ idx+m<=xt_nout W H S /\
  unsigned_last_nbits (P+c*S+4*(H-h)+delta) 64=P+4*idx.
Proof.
  intros W H S w h P lane m HW HS Hmod Hw Hcol Hh Hm HP Halloc Hlane c delta idx.
  assert (Ec:c=W-w) by (unfold c;nia).
  assert (Hc:0<=c<W) by lia.
  unfold idx,delta. clear idx delta.
  destruct Hlane as [El|El];subst lane;unfold xt_ok;cbn [Z.eqb].
  - destruct (xt_column_geometry W H S c (H-h) m P HW HS Hmod Hc
      ltac:(lia) ltac:(lia) ltac:(lia) HP Halloc) as [Hlo [Hhi Hptr]].
    rewrite Zdiv_0_l,Z.add_0_r. split;[exact Hlo|].
    split;[exact Hhi|]. rewrite Z.add_0_r. exact Hptr.
  - destruct (Z.ltb_spec 1 w).
    + assert(Hj:0<=c+1<W) by lia.
      destruct (xt_column_geometry W H S (c+1) (H-h) m P HW HS Hmod Hj
        ltac:(lia) ltac:(lia) ltac:(lia) HP Halloc) as [Hlo [Hhi Hptr]].
      replace (1*S) with S in * by ring.
      replace (c*(S/4)+(H-h)+S/4) with ((c+1)*(S/4)+(H-h)) by ring. split;[exact Hlo|]. split;[exact Hhi|].
      replace (P+c*S+4*(H-h)+S) with (P+(c+1)*S+4*(H-h)) by ring.
      exact Hptr.
    + destruct (xt_column_geometry W H S c (H-h) m P HW HS Hmod Hc
        ltac:(lia) ltac:(lia) ltac:(lia) HP Halloc) as [Hlo [Hhi Hptr]].
      rewrite Zdiv_0_l,Z.add_0_r. split;[exact Hlo|].
      split;[exact Hhi|]. rewrite Z.add_0_r. exact Hptr.
Qed.
