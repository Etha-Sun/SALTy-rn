(* Word-index adaptation of W26 XtGeom: two columns, option-valued frame. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From XtRvv Require Import NeonModel Memory.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

Definition xt_grid_col w os k := if w=?1 then 0 else k/(os/4).
Definition xt_grid_row w os k := if w=?1 then k else k mod(os/4).
Definition xt_grid_value (I:list Z) is_ j r := Znth (r*(is_/4)+j) I 0.
Definition xt_grid_done c ir j r := (j<?c) || ((j<?c+2) && (r<?ir)).
Lemma xt_grid_part_read : forall I old w h is_ os c r k,
  0<=k<Zlength old ->
  Znth k (xt_mpart I old w h is_ os c r) None=
  (let j:=xt_grid_col w os k in let i:=xt_grid_row w os k in
   if (j<?w) && (i<?h) && xt_grid_done c r j i
   then Some(xt_grid_value I is_ j i) else Znth k old None).
Proof.
  intros. unfold xt_mpart,xt_grid_col,xt_grid_row,xt_grid_done,xt_grid_value.
  apply xt_mgen_nth. assumption.
Qed.
Lemma xt_grid_put_read : forall old k V i,0<=i<Zlength old ->
  Znth i (xt_mput old k V) None=
  if (k<=?i) && (i<?k+Zlength V) then Some(Znth (i-k) V 0) else Znth i old None.
Proof. intros. unfold xt_mput. apply xt_mgen_nth. assumption. Qed.
Lemma xt_grid_chain2 : forall old V0 V1 D0 D1 k,0<=k<Zlength old ->
  Znth k (xt_mput (xt_mput old D1 V1) D0 V0) None=
  if (D0<=?k) && (k<?D0+Zlength V0) then Some(Znth(k-D0) V0 0)
  else if (D1<=?k) && (k<?D1+Zlength V1) then Some(Znth(k-D1) V1 0)
  else Znth k old None.
Proof. intros. rewrite !xt_grid_put_read by (rewrite ?xt_mput_length;lia). reflexivity. Qed.
Lemma xt_grid_coords : forall w h os k,
  1<=w -> 1<=h -> (w=1 \/ 4*h<=os) -> 0<=k<xt_nout w h os ->
  0<=xt_grid_col w os k<w /\ 0<=xt_grid_row w os k /\
  k=xt_grid_col w os k*(os/4)+xt_grid_row w os k /\
  (w=1 -> xt_grid_col w os k=0 /\ xt_grid_row w os k=k) /\
  (w<>1 -> xt_grid_row w os k<os/4).
Proof.
  intros w h os k Hw Hh Hs Hk. unfold xt_grid_col,xt_grid_row,xt_nout in *.
  destruct (Z.eqb_spec w 1) as [E|E].
  - subst. repeat split;lia.
  - assert(Hs':h<=os/4) by (apply Z.div_le_lower_bound;lia).
    assert(Hpos:0<os/4) by lia.
    pose proof(Z.div_mod k (os/4) ltac:(lia)) as HD.
    pose proof(Z.mod_pos_bound k (os/4) Hpos) as HM.
    assert(Hlo:0<=k/(os/4)) by (apply Z.div_pos;lia).
    assert(Hhi:k/(os/4)<w) by (apply Z.div_lt_upper_bound;[lia|nia]).
    repeat split;intros;lia.
Qed.
Lemma xt_grid_locate : forall k s j ir nr,
  0<s -> 0<=ir -> 0<nr -> ir+nr<=s -> j*s+ir<=k -> k<j*s+ir+nr ->
  k/s=j /\ k mod s=k-j*s.
Proof.
  intros. split.
  - symmetry. apply Z.div_unique_pos with (r:=k-j*s);lia.
  - symmetry. apply Z.mod_unique_pos with (q:=j);lia.
Qed.
Lemma xt_grid_window : forall s k j r D c ir nr a,
  0<s -> 0<=ir -> 1<=nr -> ir+nr<=s ->
  D=(c+a)*s+ir -> k=j*s+r -> 0<=r<s ->
  ((D<=?k) && (k<?D+nr))=((j=?c+a) && (ir<=?r) && (r<?ir+nr)).
Proof.
  intros s k j r D c ir nr a Hs Hir Hnr Hcap HD Hk Hr.
  apply eq_true_iff_eq. rewrite !andb_true_iff,!Z.leb_le,!Z.ltb_lt,Z.eqb_eq.
  split.
  - intros [A B].
    pose proof(xt_grid_locate k s (c+a) ir nr Hs Hir ltac:(lia) Hcap ltac:(lia) ltac:(lia)) as [E1 E2].
    assert(Eq:k/s=j) by (symmetry;apply Z.div_unique_pos with (r:=r);lia).
    subst j. repeat split;lia.
  - intros [[E A] B]. subst j. split;lia.
Qed.
Lemma xt_grid_ok_lt : forall a w os,a<w -> xt_ok a w os=a*os.
Proof. intros. unfold xt_ok. rewrite (proj2(Z.ltb_lt a w)) by lia. reflexivity. Qed.
Lemma xt_grid_ok_ge : forall a w os,w<=a -> xt_ok a w os=0.
Proof. intros. unfold xt_ok. rewrite (proj2(Z.ltb_ge a w)) by lia. reflexivity. Qed.
Ltac xt_zb1 :=
  match goal with
  | |- context [?a<=? ?b] => let E:=fresh "E" in destruct(a<=?b) eqn:E;[apply Z.leb_le in E|apply Z.leb_gt in E]
  | |- context [?a<? ?b] => let E:=fresh "E" in destruct(a<?b) eqn:E;[apply Z.ltb_lt in E|apply Z.ltb_ge in E]
  | |- context [?a=? ?b] => let E:=fresh "E" in destruct(a=?b) eqn:E;[apply Z.eqb_eq in E|apply Z.eqb_neq in E]
  end.
Ltac xt_zb := repeat (xt_zb1;try(exfalso;lia);try cbn [andb orb]).
Ltac xt_grid_leaf HWn k ir r j :=
  try subst j;
  match goal with |- context [Znth (k-?D) _ 0] => rewrite(HWn _ (k-D)) by lia | _=>idtac end;
  first [reflexivity |
    (unfold xt_grid_value;
     match goal with |- context [ir+(k-?D)] => replace(ir+(k-D)) with r by lia | _=>idtac end;
     repeat f_equal;lia)].

Lemma xt_grid_phase2 : forall I old w h is_ os c ir nr D0 D1,
  1<=w -> 1<=h -> 0<=os -> (w=1 \/ 4*h<=os) -> Zlength old=xt_nout w h os ->
  0<=c -> c<w -> 0<=ir -> 1<=nr -> ir+nr<=h ->
  D0=c*(os/4)+ir -> D1=D0+xt_ok 1 (w-c) os/4 ->
  xt_mput (xt_mput (xt_mpart I old w h is_ os c ir)
    D1 (ngen nr (fun m=>xt_grid_value I is_ (c+1) (ir+m))))
    D0 (ngen nr (fun m=>xt_grid_value I is_ (c+0) (ir+m)))
  =xt_mpart I old w h is_ os c (ir+nr).
Proof.
  intros I old w h is_ os c ir nr D0 D1 Hw Hh Hs Hos HN Hc Hcw Hir Hnr Hcap HD0 HD1.
  set (V:=fun a=>ngen nr(fun m=>xt_grid_value I is_ (c+a) (ir+m))).
  assert(HV:forall a,Zlength(V a)=nr) by (intros;unfold V;apply Zlength_ngen;lia).
  assert(HVn:forall a m,0<=m<nr -> Znth m (V a) 0=xt_grid_value I is_ (c+a) (ir+m))
    by (intros a m Hm;unfold V;apply (Znth_ngen nr (fun t=>xt_grid_value I is_ (c+a) (ir+t)) m 0);lia).
  change (ngen nr(fun m=>xt_grid_value I is_ (c+1) (ir+m))) with (V 1).
  change (ngen nr(fun m=>xt_grid_value I is_ (c+0) (ir+m))) with (V 0).
  set (P:=xt_mpart I old w h is_ os c ir).
  assert(HP:Zlength P=Zlength old) by apply xt_mpart_length.
  apply xt_opt_ext.
  { rewrite !xt_mput_length,HP,xt_mpart_length. reflexivity. }
  rewrite !xt_mput_length,HP. intros k Hk.
  rewrite xt_grid_chain2 by lia. rewrite !HV.
  rewrite xt_grid_part_read by lia. unfold P. rewrite xt_grid_part_read by lia.
  pose proof(xt_grid_coords w h os k Hw Hh Hos ltac:(lia)) as (Hj & Hr & Hkr & H1 & H2).
  cbv zeta. set(j:=xt_grid_col w os k) in *. set(r:=xt_grid_row w os k) in *.
  clearbody j r. unfold xt_grid_done.
  destruct(Z.eq_dec w 1) as [E|E].
  - destruct(H1 E) as [Hj0 Hrk]. subst w.
    assert(Ec:c=0) by lia. subst c.
    rewrite(xt_grid_ok_ge 1 (1-0) os) in HD1 by lia.
    assert(Ealias:D1=D0) by (rewrite HD1;change (D0+0=D0);ring).
    rewrite Ealias. xt_zb. all: xt_grid_leaf HVn k ir r j.
  - assert(HD:h<=os/4) by (apply Z.div_le_lower_bound;lia).
    assert(HDpos:0<os/4) by lia.
    assert(Hr2:r<os/4) by (apply H2;exact E).
    assert(Hwindow:forall D a,D=(c+a)*(os/4)+ir ->
      ((D<=?k) && (k<?D+nr))=((j=?c+a) && (ir<=?r) && (r<?ir+nr)))
      by (intros D a HDa;apply(xt_grid_window (os/4) k j r D c ir nr a);lia).
    assert(Hrem:w-c=1 \/ 2<=w-c) by lia. destruct Hrem as [R|R].
    + rewrite(xt_grid_ok_ge 1 (w-c) os) in HD1 by lia.
      assert(Ealias:D1=D0) by (rewrite HD1;change(D0+0=D0);ring).
      rewrite Ealias.
      rewrite(Hwindow D0 0 ltac:(lia)).
      xt_zb. all: xt_grid_leaf HVn k ir r j.
    + rewrite(xt_grid_ok_lt 1 (w-c) os) in HD1 by lia.
      rewrite Z.mul_1_l in HD1.
      rewrite(Hwindow D0 0 ltac:(lia)),(Hwindow D1 1 ltac:(lia)).
      xt_zb. all: xt_grid_leaf HVn k ir r j.
Qed.
Print Assumptions xt_grid_phase2.
