From Coq Require Import ZArith Lia.
From C04Spec Require Import Model.
From C04Join Require Import JoinModel.
Local Open Scope Z_scope.
Definition Z_min := Z.min.
(* Before row padding, the first row derives i1..i4 from the raw input
   address. Later rows derive them from the preceding padded i4. *)
Definition row_origin (input zero h n top start y:Z) :=
 if y =? start then input+12*n*(2*y-top)
 else row_base input zero h n (2*y-top).

Lemma row_origin_first : forall input zero h n top start,
 row_origin input zero h n top start start=input+12*n*(2*start-top).
Proof. intros; unfold row_origin; rewrite Z.eqb_refl; reflexivity. Qed.
Lemma row_origin_later : forall input zero h n top start y,
 start<y -> row_origin input zero h n top start y=row_base input zero h n (2*y-top).
Proof. intros; unfold row_origin; assert (y =? start = false) as E by (apply Z.eqb_neq; lia); rewrite E; reflexivity. Qed.
Lemma row_next_index : forall y top, 2*(y-2)-top+4=2*y-top.
Proof. intros; ring. Qed.
Lemma channel_counter : forall cn b,
 0<cn -> 0<=b -> 4*b<cn ->
 c_doz (cn-4*b) 4=c_doz cn (4*(b+1)) /\
 1<=b+1 /\ 4*((b+1)-1)<cn /\ 4*(b+1)<=cn+3.
Proof. intros; unfold c_doz; replace (cn-4*b-4) with (cn-4*(b+1)) by ring; repeat split; lia. Qed.
Lemma row_origin_live : forall input zero h n top start finish y,
 0<=start -> start<=y<finish -> 0<=top<=1 ->
 2*(finish-1)+1-top<h ->
 row_origin input zero h n top start y=input+12*n*(2*y-top).
Proof.
 intros; unfold row_origin; destruct (Z.eqb_spec y start); [reflexivity|].
 unfold row_base.
 assert (2*y-top <? 0 = false) as E1 by (apply Z.ltb_ge; lia).
 assert (h <=? 2*y-top = false) as E2 by (apply Z.leb_gt; lia).
 rewrite E1,E2; change (input+12*(2*y-top)*n=input+12*n*(2*y-top)); ring.
Qed.
Lemma pad_raw_row : forall input zero h n row,
 0<input -> 0<n -> 0<=row -> input+12*n*h+12<=2^64 ->
 (if h <=? row then zero else c04_u64(input+12*n*row))=
 row_base input zero h n row.
Proof.
 intros; unfold row_base.
 assert (row <? 0 = false) as E by (apply Z.ltb_ge; lia).
 rewrite E; change ((if h <=? row then zero else c04_u64(input+12*n*row))=(if h <=? row then zero else input+12*row*n)); destruct (Z.leb_spec h row); [reflexivity|].
 unfold c04_u64; rewrite Z.mod_small; [ring|]; split; nia.
Qed.
Lemma pad_third_test : forall h row, (h <? row+1)=(h <=? row).
Proof. intros; destruct (Z.ltb_spec h (row+1)); destruct (Z.leb_spec h row); try reflexivity; lia. Qed.
Lemma row_scalar_bounds : forall F input zero weights params h n top start finish cn y,
 input_domain F input zero weights params h n top start finish cn ->
 start<=y<finish ->
 0<=2*y<2^64 /\ 0<=2*y+2<2^64 /\
 0<=2*y+2-top<2^64 /\ 0<=2*y+4-top<2^64 /\
 0<=y+2<2^64 /\ input+12*n*h+12<=2^64.
Proof.
 intros; unfold input_domain,footprint in H; decompose [and] H;
 repeat split; nia.
Qed.
Lemma row_output_address : forall output hs cs h n cn finish y,
 output_layout output hs cs h n cn finish -> 0<n -> 0<cn -> 0<=y<finish ->
 c04_u64(output+hs*y)=output+hs*y.
Proof.
 intros; unfold output_layout in H; decompose [and] H.
 assert (1<=(n+1)/2) by (apply Z.div_le_lower_bound; lia).
 assert (0<=hs) by nia. assert (0<=cs) by nia.
 unfold c04_u64; apply Z.mod_small; split; nia.
Qed.
Print Assumptions row_origin_first.
Print Assumptions row_origin_later.
Print Assumptions row_next_index.
Print Assumptions channel_counter.
Print Assumptions row_origin_live.
Print Assumptions pad_raw_row.
Print Assumptions pad_third_test.
Print Assumptions row_scalar_bounds.
Print Assumptions row_output_address.
