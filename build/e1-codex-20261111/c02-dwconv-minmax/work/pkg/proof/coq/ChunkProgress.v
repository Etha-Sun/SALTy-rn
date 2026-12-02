From Coq Require Import ZArith List Lia Bool.
From VektoRvv Require Import RvvModel.
From Dwconv Require Export OutputProgress.
Local Open Scope Z_scope.
Lemma dw_vf_bounds : forall N vf remain,0<N ->vsl_ok N vf ->0<remain ->1<=vf remain<=remain.
Proof. intros N vf remain Hn H Hr. specialize(H remain Hr). unfold vsetvl_rel in H. lia. Qed.
Lemma dw_cursor_bounds : forall N vf total base,0<N ->0<=total ->vsl_ok N vf ->
 dw_B_cursor vf total base ->0<=base<=total.
Proof.
 intros N vf total base Hn Htotal Hvs H. induction H.
 - lia.
 - pose proof(dw_vf_bounds N vf(total-base)Hn Hvs ltac:(lia)). lia.
Qed.
Inductive dw_from(vf:Z->Z)(total:Z):Z->Z->Prop:=
| from_refl : forall start,dw_from vf total start start
| from_step : forall start target,0<=start<total ->
 dw_from vf total(start+vf(total-start))target ->dw_from vf total start target.
Lemma dw_from_append : forall vf total start target,
 dw_from vf total start target ->0<=target<total ->
 dw_from vf total start(target+vf(total-target)).
Proof. intros vf total start target H. induction H;intro Ht.
 - apply from_step;[exact Ht|constructor].
 - apply from_step;[assumption|apply IHdw_from;exact Ht]. Qed.
Lemma dw_cursor_from : forall N vf total base,0<N ->0<=total ->vsl_ok N vf ->
 dw_B_cursor vf total base ->dw_from vf total 0 base.
Proof.
 intros N vf total base Hn Htotal Hvs H. induction H.
 - constructor.
 - apply dw_from_append;[exact IHdw_B_cursor|].
   pose proof(dw_cursor_bounds N vf total base Hn Htotal Hvs H). lia.
Qed.
Lemma dw_from_bounds : forall N vf total start target,
 0<N ->vsl_ok N vf ->dw_from vf total start target ->0<=start<=total ->start<=target<=total.
Proof.
 intros N vf total start target Hn Hvs H. induction H;intro Hr;[lia|].
 pose proof(dw_vf_bounds N vf(total-start)Hn Hvs ltac:(lia))as Hv.
 specialize(IHdw_from ltac:(lia)). lia.
Qed.
Lemma dw_prefix_extend : forall N vf F P D start target,
 0<N ->vsl_ok N vf ->dw_from vf(channels D)start target ->
 forall fuel lo hi O,0<=start ->target<channels D ->channels D-start<=Z.of_nat fuel ->
 dw_B_prefix_run fuel vf F P D(target+vf(channels D-target))start(channels D-start)lo hi O=
 dw_B_pixels F P D target(vf(channels D-target))(width D)lo hi
  (dw_B_prefix_run fuel vf F P D target start(channels D-start)lo hi O).
Proof.
 intros N vf F P D start target Hn Hvs Hpath. induction Hpath;intros fuel lo hi O Hs Ht Hfuel.
 - pose proof(dw_vf_bounds N vf(channels D-start)Hn Hvs ltac:(lia))as Hv.
   destruct fuel as[|fuel];[cbn in Hfuel;lia|].
   cbn[dw_B_prefix_run].
   assert(Hless:(start<?start+vf(channels D-start))=true)by(apply Z.ltb_lt;lia).
   assert(Hremain:(0<?channels D-start)=true)by(apply Z.ltb_lt;lia).
   rewrite Hless,Hremain,Z.ltb_irrefl. cbn[andb].
   replace(channels D-start-vf(channels D-start))with(channels D-(start+vf(channels D-start)))by lia.
   destruct fuel;[reflexivity|]. cbn[dw_B_prefix_run]. rewrite Z.ltb_irrefl. reflexivity.
 - pose proof(dw_vf_bounds N vf(channels D-start)Hn Hvs ltac:(lia))as Hv.
   pose proof(dw_from_bounds N vf(channels D)(start+vf(channels D-start))target Hn Hvs Hpath ltac:(lia))as Hbounds.
   destruct fuel as[|fuel];[cbn in Hfuel;lia|]. cbn[dw_B_prefix_run].
   assert(Hless:(start<?target)=true)by(apply Z.ltb_lt;lia).
   assert(Hless':(start<?target+vf(channels D-target))=true).
   { pose proof(dw_vf_bounds N vf(channels D-target)Hn Hvs ltac:(lia));apply Z.ltb_lt;lia. }
   assert(Hremain:(0<?channels D-start)=true)by(apply Z.ltb_lt;lia).
   rewrite Hless,Hless',Hremain. cbn[andb].
   replace(channels D-start-vf(channels D-start))with(channels D-(start+vf(channels D-start)))by lia.
   apply IHHpath;lia.
Qed.
Lemma dw_B_progress_step : forall N vf F P D base lo hi O,
 0<N ->vsl_ok N vf ->0<channels D ->dw_B_cursor vf(channels D)base ->base<channels D ->
 dw_B_progress vf F P D(base+vf(channels D-base))lo hi O=
 dw_B_pixels F P D base(vf(channels D-base))(width D)lo hi(dw_B_progress vf F P D base lo hi O).
Proof.
 intros N vf F P D base lo hi O Hn Hvs Hc Hcursor Hb. unfold dw_B_progress.
 assert(Hpath:dw_from vf(channels D)0 base)by(eapply(dw_cursor_from N vf(channels D)base);[exact Hn|lia|exact Hvs|exact Hcursor]).
 pose proof(dw_prefix_extend N vf F P D 0 base Hn Hvs Hpath (Z.to_nat(channels D))lo hi O)as Hstep.
 rewrite Z.sub_0_r in Hstep. apply Hstep;lia.
Qed.
Print Assumptions dw_B_progress_step.
