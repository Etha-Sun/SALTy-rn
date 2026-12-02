From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Export PoolEnv PoolFacts ScanFacts.
From ArgmaxPool Require Import VectorLanes.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma patch_cells_append : forall A (S X Y:list A) i d n,
 0<=i->0<=d->0<=n->i+d+n<=Zlength S->Zlength X=d->Zlength Y=n->
 patch_cells(patch_cells S i d X)(i+d)n Y=patch_cells S i(d+n)(X++Y).
Proof.
 intros A S X Y i d n Hi Hd Hn Hb HX HY.
 set(P:=sublist 0 i S). set(T:=sublist(i+d)(Zlength S)S).
 assert(HP:Zlength P=i)by(unfold P;rewrite Zlength_sublist;lia).
 assert(HT:Zlength T=Zlength S-(i+d))by(unfold T;rewrite Zlength_sublist;lia).
 assert(HL:Zlength(P++X)=i+d)by(rewrite Zlength_app;lia).
 assert(Htotal:Zlength((P++X)++T)=Zlength S)by(rewrite !Zlength_app;lia).
 assert(Hpre:sublist 0(i+d)((P++X)++T)=P++X).
 { rewrite <-HL. apply sublist_app_exact1. }
 assert(Hsuf:sublist(i+d+n)(Zlength S)((P++X)++T)=sublist(i+d+n)(Zlength S)S).
 { rewrite sublist_split_app_r with(len:=i+d)by lia.
   unfold T. rewrite Zsublist_Zsublist by lia. f_equal;lia. }
 unfold patch_cells. fold P T. rewrite Htotal,Hpre.
 rewrite Hsuf. replace(i+(d+n))with(i+d+n)by lia.
 rewrite app_assoc. reflexivity.
Qed.
Lemma result_values_append : forall E pix r ch d n,0<=d->0<=n->
 result_values E pix r ch(d+n)=result_values E pix r ch d++result_values E pix r(ch+d)n.
Proof.
 intros. unfold result_values. rewrite Z2Nat.inj_add by lia.
 rewrite Zseq_app,map_app,Z2Nat.id by lia. reflexivity.
Qed.
Lemma result_indices_append : forall E pix r ch d n,0<=d->0<=n->
 result_indices E pix r ch(d+n)=result_indices E pix r ch d++result_indices E pix r(ch+d)n.
Proof.
 intros. unfold result_indices. rewrite Z2Nat.inj_add by lia.
 rewrite Zseq_app,map_app,Z2Nat.id by lia. reflexivity.
Qed.

Lemma patch_cells_zero : forall A(S:list A)i,0<=i<=Zlength S->patch_cells S i 0 []=S.
Proof.
 intros A S i Hi. replace(@nil A)with(sublist i(i+0)S)by(replace(i+0)with i by lia;apply Zsublist_nil;lia).
 apply patch_cells_restore;lia.
Qed.
Lemma prefix_zero : forall E pix,pool_valid E ->0<=pix<env_pixels E ->
 prefix_output E pix 0=completed_output E pix /\prefix_index E pix 0=completed_index E pix.
Proof.
 intros E pix HV HP. assert(Hchannels:0<env_channels E)by(unfold pool_valid in HV;tauto).
 destruct(completed_lengths E (Z.to_nat pix) HV ltac:(rewrite Z2Nat.id by lia;lia))as[HO HI].
 destruct(pool_valid_output E pix HV HP)as[HA[HB[HC[HD[HE HF]]]]].
 unfold prefix_output,prefix_index,channel_prefix,pixel_write,completed_output,completed_index.
 cbn [fst snd result_values result_indices Z.to_nat Zseq map].
 split;apply patch_cells_zero;lia.
Qed.
Lemma prefix_finished : forall E pix,0<=pix ->
 prefix_output E pix (env_channels E)=completed_output E (pix+1) /\
 prefix_index E pix (env_channels E)=completed_index E (pix+1).
Proof.
 intros E pix HP. unfold prefix_output,prefix_index,channel_prefix,completed_output,completed_index.
 replace(Z.to_nat(pix+1))with(S(Z.to_nat pix))by lia.
 cbn [completed_pixels]. rewrite Z2Nat.id by lia. split;reflexivity.
Qed.
Lemma output_prefix_extend : forall E pix done vl V I,
 pool_valid E ->0<=pix<env_pixels E ->0<=done->0<=vl->done+vl<=env_channels E ->
 regs_match E pix done (env_rows E) vl V I ->
 written_output E pix done vl V=prefix_output E pix(done+vl).
Proof.
 intros E pix done vl V I HV HP HD HL HB HR.
 destruct(completed_lengths E (Z.to_nat pix) HV ltac:(rewrite Z2Nat.id by lia;lia))as[HO HI].
 destruct(pool_valid_output E pix HV HP)as[HA[HX[HE Hrest]]].
 unfold written_output. rewrite(rvv_store_values E pix done (env_rows E) vl V I HL HR).
 unfold prefix_output,channel_prefix,pixel_write;cbn [fst snd].
 rewrite patch_cells_append;try lia.
 - rewrite(result_values_append E pix (env_rows E)0 done vl HD HL),map_app.
   replace(0+done)with done by lia. reflexivity.
 - rewrite Zlength_correct,length_map,<-Zlength_correct,result_values_length by lia;reflexivity.
 - rewrite Zlength_correct,length_map,<-Zlength_correct,result_values_length by lia;reflexivity.
Qed.
Lemma index_prefix_extend : forall E pix done vl V I,
 pool_valid E ->0<=pix<env_pixels E ->0<=done->0<=vl->done+vl<=env_channels E ->
 regs_match E pix done (env_rows E) vl V I ->
 written_index E pix done vl I=prefix_index E pix(done+vl).
Proof.
 intros E pix done vl V I HV HP HD HL HB HR.
 destruct(completed_lengths E (Z.to_nat pix) HV ltac:(rewrite Z2Nat.id by lia;lia))as[HO HI].
 destruct(pool_valid_output E pix HV HP)as[H1[H2[H3[HA[HX HE]]]]].
 unfold written_index. rewrite(rvv_store_indices E pix done (env_rows E) vl V I HL HR).
 unfold prefix_index,channel_prefix,pixel_write;cbn [fst snd].
 rewrite patch_cells_append;try lia.
 - rewrite(result_indices_append E pix (env_rows E)0 done vl HD HL),map_app.
   replace(0+done)with done by lia. reflexivity.
 - rewrite Zlength_correct,length_map,<-Zlength_correct,result_indices_length by lia;reflexivity.
 - rewrite Zlength_correct,length_map,<-Zlength_correct,result_indices_length by lia;reflexivity.
Qed.
