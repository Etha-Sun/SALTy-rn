From Coq Require Import ZArith List Lia Bool.
From Dwconv Require Export SourceModel.
From Flocq.Core Require Import Raux.
Import ListNotations.
Local Open Scope Z_scope.
Lemma dw_B_prefix_full : forall fuel vf F P D base remaining lo hi O,
 base+remaining=channels D ->
 dw_B_prefix_run fuel vf F P D (channels D) base remaining lo hi O =
 dw_B_chunks fuel vf F P D base remaining lo hi O.
Proof.
 induction fuel as[|fuel IH];intros vf F P D base remaining lo hi O Hsum;
 cbn[dw_B_prefix_run dw_B_chunks];[reflexivity|].
 destruct(remaining<=?0)eqn:Hr.
 - apply Z.leb_le in Hr.
   assert(Hb:(base<?channels D)=false)by(apply Z.ltb_ge;lia).
   rewrite Hb. reflexivity.
 - apply Z.leb_gt in Hr.
   assert(Hb:(base<?channels D)=true)by(apply Z.ltb_lt;lia).
   assert(Hp:(0<?remaining)=true)by(apply Z.ltb_lt;lia).
   rewrite Hb,Hp. cbn[andb]. apply IH. lia.
Qed.
Lemma dw_B_progress_complete : forall vf F P D lo hi O,
 dw_B_progress vf F P D (channels D) lo hi O = dw_B_result vf F P D lo hi O.
Proof. intros. unfold dw_B_progress,dw_B_result. apply dw_B_prefix_full. lia. Qed.
Lemma dw_A_progress_complete : forall F P D lo hi O,
 dw_A_progress F P D (width D) 0 lo hi O=dw_A_result F P D lo hi O.
Proof. reflexivity. Qed.
Lemma dw_table_zero : forall D, dw_table D 0=dw_input D.
Proof. reflexivity. Qed.
Lemma dw_offset_zero : forall D, dw_offset_at D 0=dw_offset D.
Proof. reflexivity. Qed.
Lemma dw_output_zero : forall D, dw_output_at D 0=dw_out D.
Proof. reflexivity. Qed.
Lemma dw_padding_bounds : forall c, c<=dw_padding c<c+4.
Proof.
 intros. unfold dw_padding.
 pose proof(Z.div_mod(c+3)4 ltac:(lia)).
 pose proof(Z.mod_pos_bound(c+3)4 ltac:(lia)). lia.
Qed.
Lemma dw_padding_tail : forall total c,
 0<c<4 -> (total-c) mod 4=0 -> dw_padding total=total-c+4.
Proof.
 intros total c Hc Hmod. unfold dw_padding.
 pose proof(Z.div_mod(total+3)4 ltac:(lia)).
 pose proof(Z.mod_pos_bound(total+3)4 ltac:(lia)).
 pose proof(Z.div_mod(total-c)4 ltac:(lia)). lia.
Qed.
Lemma dw_window_shift : forall F p n start count,
 dw_window F p n -> 0<=start -> 0<=count -> start+count<=n ->
 dw_window F (p+4*start) count.
Proof.
 intros F p n start count [Hp [Hn H]] Hs Hc Hend.
 repeat split;try lia. intros i Hi.
 replace(p+4*start+4*i)with(p+4*(start+i))by lia. apply H. lia.
Qed.
Print Assumptions dw_B_progress_complete.
Print Assumptions dw_A_progress_complete.
Print Assumptions dw_window_shift.

Lemma dw_observe_refl : forall x, dw_observe x x.
Proof.
 intros x. destruct x as[sign|sign|sign payload valid|sign mant expo valid].
 - left. unfold fp32_eq,fp32_compare,Binary.Bcompare. destruct sign;reflexivity.
 - left. unfold fp32_eq,fp32_compare,Binary.Bcompare. destruct sign;reflexivity.
 - right. split;reflexivity.
 - left. unfold fp32_eq,fp32_compare.
   rewrite Binary.Bcompare_correct by reflexivity.
   f_equal. apply Rcompare_Eq. reflexivity.
Qed.
Lemma dw_result_related_refl : forall W D O, dw_result_related W D O O O.
Proof.
 intros. split.
 - intros p Hp. unfold dw_cell_related. destruct(O p);[apply dw_observe_refl|exact I].
 - intros;reflexivity.
Qed.
Lemma dw_A_progress_initial : forall F P D lo hi O, dw_A_progress F P D 0 0 lo hi O=O.
Proof. reflexivity. Qed.
Lemma dw_B_progress_initial : forall vf F P D lo hi O, dw_B_progress vf F P D 0 lo hi O=O.
Proof. intros. unfold dw_B_progress. destruct(Z.to_nat(channels D));reflexivity. Qed.
Lemma dw_valid_first_pointer : forall F P W D t, dw_valid F P W D -> 0<=t<3 ->
 dw_ptr_present P (dw_input D+8*t) /\ dw_ptr_get P (dw_input D+8*t)<>0.
Proof.
 intros F P W D t [Hc[Hw[Hweights Hpixels]]] Ht.
 specialize(Hpixels 0 ltac:(lia)). destruct Hpixels as[Htable[Hrows Hout]].
 rewrite dw_table_zero in Htable,Hrows.
 split.
 - destruct Htable as[_ [_ H]]. apply H. exact Ht.
 - exact(proj1(Hrows t Ht)).
Qed.

Lemma dw_valid_pixel : forall F P W D pixel,
 dw_valid F P W D -> 0<=pixel<dw_width D ->
 dw_ptr_window P (dw_table D pixel) 3 /\
 (forall t,0<=t<3 -> dw_ptr_get P (dw_table D pixel+8*t)<>0 /\
  dw_window F (dw_input_row P D pixel t) (dw_padding(dw_channels D))) /\
 dw_write_window W (dw_output_at D pixel) (dw_channels D).
Proof. intros F P W D pixel [_[_[_ H]]] Hp. apply H; exact Hp. Qed.
Lemma dw_valid_weight_window : forall F P W D start count,
 dw_valid F P W D -> 0<=start -> 0<=count ->
 start+count<=4*dw_padding(dw_channels D) ->
 dw_window F (dw_weights D+4*start) count.
Proof. intros F P W D start count [_[_[H _]]] Hs Hc He.
 apply dw_window_shift with( n:=4*dw_padding(dw_channels D));assumption. Qed.
Lemma dw_valid_row_window : forall F P W D pixel t start count,
 dw_valid F P W D -> 0<=pixel<dw_width D -> 0<=t<3 ->
 0<=start -> 0<=count -> start+count<=dw_padding(dw_channels D) ->
 dw_window F (dw_input_row P D pixel t+4*start) count.
Proof. intros F P W D pixel t start count Hv Hp Ht Hs Hc He.
 pose proof(dw_valid_pixel F P W D pixel Hv Hp)as[_[H _]].
 apply dw_window_shift with(n:=dw_padding(dw_channels D));try assumption.
 exact(proj2(H t Ht)). Qed.
Lemma dw_write_window_shift : forall W p n start count,
 dw_write_window W p n -> 0<=start -> 0<=count -> start+count<=n ->
 dw_write_window W (p+4*start) count.
Proof. intros W p n start count [Hp[Hn H]] Hs Hc He.
 repeat split;try lia. intros i Hi.
 replace(p+4*start+4*i)with(p+4*(start+i))by lia. apply H;lia. Qed.
Lemma dw_valid_output_window : forall F P W D pixel start count,
 dw_valid F P W D -> 0<=pixel<dw_width D ->
 0<=start -> 0<=count -> start+count<=dw_channels D ->
 dw_write_window W (dw_output_at D pixel+4*start) count.
Proof. intros F P W D pixel start count Hv Hp Hs Hc He.
 pose proof(dw_valid_pixel F P W D pixel Hv Hp)as[_[_ H]].
 apply dw_write_window_shift with(n:=dw_channels D);assumption. Qed.
Print Assumptions dw_valid_row_window.
Print Assumptions dw_valid_output_window.
