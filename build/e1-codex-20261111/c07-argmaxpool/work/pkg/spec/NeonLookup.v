From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From ArgmaxPool Require Export NeonPrefix.
From ArgmaxPool Require Import VectorLanes.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma patch_cells_nth_inside : forall A(S X:list A)i n j d,
 0<=i->0<=n->i+n<=Zlength S->Zlength X=n->0<=j<n ->
 Znth(i+j)(patch_cells S i n X)d=Znth j X d.
Proof.
 intros A S X i n j d Hi Hn HB HX Hj.
 unfold patch_cells. rewrite app_Znth1 by(rewrite Zlength_app,Zlength_sublist by lia;lia).
 rewrite app_Znth2 by(rewrite Zlength_sublist by lia;lia).
 rewrite Zlength_sublist by lia. replace(i+j-(i-0))with j by lia;reflexivity.
Qed.
Lemma patch_cells_nth_after : forall A(S X:list A)i n j d,
 0<=i->0<=n->i+n<=j<Zlength S->Zlength X=n ->
 Znth j(patch_cells S i n X)d=Znth j S d.
Proof.
 intros A S X i n j d Hi Hn HB HX.
 unfold patch_cells. rewrite app_Znth2 by(rewrite Zlength_app,Zlength_sublist by lia;lia).
 rewrite Zlength_app,Zlength_sublist by lia. rewrite HX.
 rewrite Znth_sublist by lia. f_equal;lia.
Qed.
Lemma a_previous_output_nth : forall E pix base ch,
 pool_valid E ->0<=pix<env_pixels E ->base<>0 ->0<=ch<env_channels E ->
 Znth(output_ix E pix+ch)(fst(a_previous E pix base))None=
 Some(N.of32(fst(pool_value E pix ch base))).
Proof.
 intros E pix base ch HV HP HB HC.
 destruct(completed_lengths E(Z.to_nat pix)HV ltac:(rewrite Z2Nat.id by lia;lia))as[HO HI].
 destruct(pool_valid_output E pix HV HP)as[HA[HX[HE HH]]].
 unfold a_previous. assert(Hb:(base =? 0)=false)by(apply Z.eqb_neq;assumption);rewrite Hb.
 unfold pixel_write;cbn[fst snd]. rewrite patch_cells_nth_inside;try lia.
 - unfold result_values. rewrite map_map,nth_zgen by lia. replace(0+ch)with ch by lia;reflexivity.
 - rewrite Zlength_correct,length_map,<-Zlength_correct,result_values_length by lia;reflexivity.
Qed.
Lemma a_previous_index_nth : forall E pix base ch,
 pool_valid E ->0<=pix<env_pixels E ->base<>0 ->0<=ch<env_channels E ->
 Znth(index_ix E pix+ch)(snd(a_previous E pix base))None=
 Some(snd(pool_value E pix ch base)).
Proof.
 intros E pix base ch HV HP HB HC.
 destruct(completed_lengths E(Z.to_nat pix)HV ltac:(rewrite Z2Nat.id by lia;lia))as[HO HI].
 destruct(pool_valid_output E pix HV HP)as[H1[H2[H3[HA[HX HE]]]]].
 unfold a_previous. assert(Hb:(base =? 0)=false)by(apply Z.eqb_neq;assumption);rewrite Hb.
 unfold pixel_write;cbn[fst snd]. rewrite patch_cells_nth_inside;try lia.
 - unfold result_indices. rewrite map_map,nth_zgen by lia. replace(0+ch)with ch by lia;reflexivity.
 - rewrite Zlength_correct,length_map,<-Zlength_correct,result_indices_length by lia;reflexivity.
Qed.
Lemma a_pass_output_nth : forall E pix base done j,
 pool_valid E ->0<=pix<env_pixels E ->base<>0 ->0<=done->0<=j->done+j<env_channels E ->
 Znth(output_ix E pix+done+j)(a_output E pix base done)None=
 Some(N.of32(fst(pool_value E pix(done+j)base))).
Proof.
 intros E pix base done j HV HP HB HD HJ HC.
 pose proof(a_previous_lengths E pix base HV HP)as[HO HI].
 destruct(pool_valid_output E pix HV HP)as[HA[HX[HE HH]]].
 unfold a_output,pass_prefix,pixel_write;cbn [fst snd].
 change(Znth(output_ix E pix+done+j)
 (patch_cells(fst(a_previous E pix base))(output_ix E pix)done(map Some(result_values E pix(a_rows E base)0 done)))None=Some(N.of32(fst(pool_value E pix(done+j)base)))).
 rewrite patch_cells_nth_after;try lia.
 - replace(output_ix E pix+done+j)with(output_ix E pix+(done+j))by lia.
   apply a_previous_output_nth;try assumption;lia.
 - rewrite Zlength_correct,length_map,<-Zlength_correct,result_values_length by lia;reflexivity.
Qed.
Lemma a_pass_index_nth : forall E pix base done j,
 pool_valid E ->0<=pix<env_pixels E ->base<>0 ->0<=done->0<=j->done+j<env_channels E ->
 Znth(index_ix E pix+done+j)(a_index E pix base done)None=
 Some(snd(pool_value E pix(done+j)base)).
Proof.
 intros E pix base done j HV HP HB HD HJ HC.
 pose proof(a_previous_lengths E pix base HV HP)as[HO HI].
 destruct(pool_valid_output E pix HV HP)as[H1[H2[H3[HA[HX HE]]]]].
 unfold a_index,pass_prefix,pixel_write;cbn [fst snd].
 change(Znth(index_ix E pix+done+j)
 (patch_cells(snd(a_previous E pix base))(index_ix E pix)done(map Some(result_indices E pix(a_rows E base)0 done)))None=Some(snd(pool_value E pix(done+j)base))).
 rewrite patch_cells_nth_after;try lia.
 - replace(index_ix E pix+done+j)with(index_ix E pix+(done+j))by lia.
   apply a_previous_index_nth;try assumption;lia.
 - rewrite Zlength_correct,length_map,<-Zlength_correct,result_indices_length by lia;reflexivity.
Qed.
From ArgmaxPool Require Import BitPool.
Lemma a_previous_registers : forall E pix base done active V I,
 pool_valid E ->0<=pix<env_pixels E ->0<base->0<=done->0<=active<=4->done+active<=env_channels E ->
 N.n_vld1q_f32_mix_rel(output_ix E pix+done)(a_output E pix base done)V ->
 N.n_vld1q_u32_mix_rel(index_ix E pix+done)(a_index E pix base done)I ->
 regs_match E pix done base active V I.
Proof.
 intros E pix base done active V I HV HP HB HD HA HC HF HI j Hj.
 assert(HFV:N.lane j V=N.bits32(N.of32(fst(pool_value E pix(done+j)base)))).
 { eapply ld1q_f32_mix_lane;try lia;[apply a_pass_output_nth;try assumption;lia|assumption]. }
 assert(HIV:N.lane j I=N.w32(snd(pool_value E pix(done+j)base))).
 { eapply ld1q_u32_mix_lane;try lia;[apply a_pass_index_nth;try assumption;lia|assumption]. }
 pose proof(pool_value_valid E pix(done+j)base HB)as Hvalid.
 unfold cell_valid in Hvalid. rewrite HFV,HIV,N.bits32_of32 by tauto.
 unfold N.w32;rewrite Z.mod_small by tauto. symmetry;apply surjective_pairing.
Qed.
