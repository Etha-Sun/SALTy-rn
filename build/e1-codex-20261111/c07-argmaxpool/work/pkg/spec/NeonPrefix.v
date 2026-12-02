From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Export NeonPoolEnv InitFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma pixel_write_zero : forall E pix rows O I,
 0<=output_ix E pix<=Zlength O ->0<=index_ix E pix<=Zlength I ->
 pixel_write E pix rows 0 O I=(O,I).
Proof. intros. unfold pixel_write. cbn[result_values result_indices Zseq map Z.to_nat].
 rewrite !patch_cells_zero by lia. reflexivity. Qed.
Lemma pixel_write_lengths : forall E pix rows done O I,
 pool_valid E ->0<=pix<env_pixels E ->0<=done<=env_channels E ->
 Zlength O=Zlength(env_O E)->Zlength I=Zlength(env_I E)->
 Zlength(fst(pixel_write E pix rows done O I))=Zlength(env_O E) /\
 Zlength(snd(pixel_write E pix rows done O I))=Zlength(env_I E).
Proof.
 intros E pix rows done O I HV HP HD HO HI.
 destruct(pool_valid_output E pix HV HP)as[HA[HB[HC[HG[HE HF]]]]].
 unfold pixel_write;cbn[fst snd]. split;rewrite patch_cells_length;try lia.
 - rewrite Zlength_correct,length_map,<-Zlength_correct,result_values_length by lia;reflexivity.
 - rewrite Zlength_correct,length_map,<-Zlength_correct,result_indices_length by lia;reflexivity.
Qed.
Lemma a_prefix_zero : forall E pix,pool_valid E ->0<=pix<env_pixels E ->
 a_output E pix 0 0=completed_output E pix /\a_index E pix 0 0=completed_index E pix.
Proof.
 intros E pix HV HP.
 assert(Hpositive:0<env_channels E)by(unfold pool_valid in HV;tauto).
 destruct(completed_lengths E (Z.to_nat pix) HV ltac:(rewrite Z2Nat.id by lia;lia))as[HO HI].
 destruct(pool_valid_output E pix HV HP)as[HA[HB[HC[HG[HE HF]]]]].
 unfold a_output,a_index,pass_prefix.
 rewrite Z.eqb_refl,pixel_write_zero by lia. split;reflexivity.
Qed.
Lemma a_initial_loop : forall E,pool_valid E ->
 a_loop_output E 0 (env_rows E)=env_O E /\a_loop_index E 0 (env_rows E)=env_I E.
Proof.
 intros E HV. assert(HK:0<env_rows E)by(unfold pool_valid in HV;tauto).
 assert(HP:0<env_pixels E)by(unfold pool_valid in HV;tauto).
 unfold a_loop_output,a_loop_index.
 assert(Hneq:(env_rows E =? 0)=false)by(apply Z.eqb_neq;lia). rewrite Hneq.
 replace(env_rows E-env_rows E)with 0 by lia.
 apply(a_prefix_zero E 0 HV ltac:(lia)).
Qed.
Definition a_previous E pix base :=
 let initial:=completed_pixels E(Z.to_nat pix)in
 if base =? 0 then initial else pixel_write E pix base(env_channels E)(fst initial)(snd initial).
Lemma a_previous_lengths : forall E pix base,pool_valid E ->0<=pix<env_pixels E ->
 Zlength(fst(a_previous E pix base))=Zlength(env_O E) /\
 Zlength(snd(a_previous E pix base))=Zlength(env_I E).
Proof.
 intros E pix base HV HP.
 pose proof(completed_lengths E(Z.to_nat pix)HV ltac:(rewrite Z2Nat.id by lia;lia))as HL.
 unfold a_previous. destruct(base =? 0);[assumption|].
 assert(HC:0<env_channels E)by(unfold pool_valid in HV;tauto).
 apply pixel_write_lengths;try tauto;lia.
Qed.
Lemma a_pass_lengths : forall E pix base done,pool_valid E ->0<=pix<env_pixels E ->0<=done<=env_channels E ->
 Zlength(a_output E pix base done)=Zlength(env_O E) /\Zlength(a_index E pix base done)=Zlength(env_I E).
Proof.
 intros E pix base done HV HP HD.
 pose proof(a_previous_lengths E pix base HV HP)as HL.
 unfold a_output,a_index,pass_prefix. change(
 Zlength(fst(pixel_write E pix(a_rows E base)done(fst(a_previous E pix base))(snd(a_previous E pix base))))=Zlength(env_O E) /\
 Zlength(snd(pixel_write E pix(a_rows E base)done(fst(a_previous E pix base))(snd(a_previous E pix base))))=Zlength(env_I E)).
 apply pixel_write_lengths;tauto.
Qed.
Lemma a_output_extend : forall E pix base done n X,
 pool_valid E ->0<=pix<env_pixels E ->0<=done->0<=n->done+n<=env_channels E ->
 X=result_values E pix(a_rows E base)done n ->
 patch_cells(a_output E pix base done)(output_ix E pix+done)n(map Some X)=a_output E pix base(done+n).
Proof.
 intros E pix base done n X HV HP HD HN HB ->.
 pose proof(a_previous_lengths E pix base HV HP)as[HO HI].
 destruct(pool_valid_output E pix HV HP)as[HA[HX[HE Hrest]]].
 unfold a_output,pass_prefix,pixel_write;cbn [fst snd].
 change(patch_cells(patch_cells(fst(a_previous E pix base))(output_ix E pix)done(map Some(result_values E pix(a_rows E base)0 done)))(output_ix E pix+done)n(map Some(result_values E pix(a_rows E base)done n))=
 patch_cells(fst(a_previous E pix base))(output_ix E pix)(done+n)(map Some(result_values E pix(a_rows E base)0(done+n)))).
 rewrite patch_cells_append;try lia.
 - rewrite(result_values_append E pix(a_rows E base)0 done n HD HN),map_app. replace(0+done)with done by lia;reflexivity.
 - rewrite Zlength_correct,length_map,<-Zlength_correct,result_values_length by lia;reflexivity.
 - rewrite Zlength_correct,length_map,<-Zlength_correct,result_values_length by lia;reflexivity.
Qed.
Lemma a_index_extend : forall E pix base done n X,
 pool_valid E ->0<=pix<env_pixels E ->0<=done->0<=n->done+n<=env_channels E ->
 X=result_indices E pix(a_rows E base)done n ->
 patch_cells(a_index E pix base done)(index_ix E pix+done)n(map Some X)=a_index E pix base(done+n).
Proof.
 intros E pix base done n X HV HP HD HN HB ->.
 pose proof(a_previous_lengths E pix base HV HP)as[HO HI].
 destruct(pool_valid_output E pix HV HP)as[H1[H2[H3[HA[HX HE]]]]].
 unfold a_index,pass_prefix,pixel_write;cbn [fst snd].
 change(patch_cells(patch_cells(snd(a_previous E pix base))(index_ix E pix)done(map Some(result_indices E pix(a_rows E base)0 done)))(index_ix E pix+done)n(map Some(result_indices E pix(a_rows E base)done n))=
 patch_cells(snd(a_previous E pix base))(index_ix E pix)(done+n)(map Some(result_indices E pix(a_rows E base)0(done+n)))).
 rewrite patch_cells_append;try lia.
 - rewrite(result_indices_append E pix(a_rows E base)0 done n HD HN),map_app. replace(0+done)with done by lia;reflexivity.
 - rewrite Zlength_correct,length_map,<-Zlength_correct,result_indices_length by lia;reflexivity.
 - rewrite Zlength_correct,length_map,<-Zlength_correct,result_indices_length by lia;reflexivity.
Qed.
