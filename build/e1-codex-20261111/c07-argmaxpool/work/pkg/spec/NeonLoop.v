From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Export NeonPrefix NeonRows NeonScan.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma patch_cells_overwrite : forall A(S X Y:list A)i n,
 0<=i->0<=n->i+n<=Zlength S->Zlength X=n->
 patch_cells(patch_cells S i n X)i n Y=patch_cells S i n Y.
Proof.
 intros A S X Y i n HI HN HB HX.
 pose proof(patch_cells_length A S X i n HI HN HB HX)as HL.
 set(P:=sublist 0 i S). set(T:=sublist(i+n)(Zlength S)S).
 assert(HP:Zlength P=i)by(unfold P;rewrite Zlength_sublist;lia).
 assert(HT:Zlength T=Zlength S-(i+n))by(unfold T;rewrite Zlength_sublist;lia).
 assert(Hpre:sublist 0 i(patch_cells S i n X)=P).
 { unfold patch_cells;fold P T. rewrite <-app_assoc. rewrite <-HP;apply sublist_app_exact1. }
 assert(Hpost:sublist(i+n)(Zlength S)(patch_cells S i n X)=T).
 { unfold patch_cells;fold P T. rewrite sublist_split_app_r with(len:=i+n)by(rewrite ?Zlength_app;lia).
   replace(i+n-(i+n))with 0 by lia. replace(Zlength S-(i+n))with(Zlength T)by lia.
   apply sublist_self;reflexivity. }
 unfold patch_cells at 1. rewrite HL,Hpre,Hpost;reflexivity.
Qed.
Lemma a_start : forall E pix base,pool_valid E ->0<=pix<env_pixels E ->
 (a_output E pix base 0,a_index E pix base 0)=a_previous E pix base.
Proof.
 intros E pix base HV HP.
 pose proof(a_previous_lengths E pix base HV HP)as[HO HI].
 destruct(pool_valid_output E pix HV HP)as[HA[HX[HE[HB[HY HF]]]]].
 assert(HC:0<env_channels E)by(unfold pool_valid in HV;tauto).
 unfold a_output,a_index,pass_prefix.
 change((fst(pixel_write E pix(a_rows E base)0(fst(a_previous E pix base))(snd(a_previous E pix base))),
 snd(pixel_write E pix(a_rows E base)0(fst(a_previous E pix base))(snd(a_previous E pix base))))=a_previous E pix base).
 rewrite pixel_write_zero by lia. cbn[fst snd];symmetry;apply surjective_pairing.
Qed.
Lemma a_finished : forall E pix base,pool_valid E ->0<=pix<env_pixels E ->
 (a_output E pix base(env_channels E),a_index E pix base(env_channels E))=
 pixel_write E pix(a_rows E base)(env_channels E)(completed_output E pix)(completed_index E pix).
Proof.
 intros E pix base HV HP.
 destruct(completed_lengths E(Z.to_nat pix)HV ltac:(rewrite Z2Nat.id by lia;lia))as[HO HI].
 destruct(pool_valid_output E pix HV HP)as[HA[HX[HE[HB[HY HF]]]]].
 assert(HC:0<env_channels E)by(unfold pool_valid in HV;tauto).
 unfold a_output,a_index,pass_prefix;destruct(base =? 0);unfold pixel_write;cbn[fst snd].
 - reflexivity.
 - f_equal;rewrite patch_cells_overwrite;try lia;try reflexivity.
   + rewrite Zlength_correct,length_map,<-Zlength_correct,result_values_length by lia;reflexivity.
   + rewrite Zlength_correct,length_map,<-Zlength_correct,result_indices_length by lia;reflexivity.
Qed.
Lemma a_initial_loop_at : forall E pix,pool_valid E ->0<=pix<env_pixels E ->
 a_loop_output E pix(env_rows E)=completed_output E pix /\
 a_loop_index E pix(env_rows E)=completed_index E pix.
Proof.
 intros E pix HV HP. assert(HK:0<env_rows E)by(unfold pool_valid in HV;tauto).
 unfold a_loop_output,a_loop_index.
 assert(Hneq:(env_rows E =? 0)=false)by(apply Z.eqb_neq;lia);rewrite Hneq.
 replace(env_rows E-env_rows E)with 0 by lia. apply a_prefix_zero;assumption.
Qed.
Lemma a_pass_terminal : forall E pix k,
 pool_valid E ->0<=pix<env_pixels E ->0<k<=env_rows E ->k<=9 ->
 a_output E pix(env_rows E-k)(env_channels E)=prefix_output E pix(env_channels E) /\
 a_index E pix(env_rows E-k)(env_channels E)=prefix_index E pix(env_channels E).
Proof.
 intros E pix k HV HP HK H9.
 pose proof(a_finished E pix(env_rows E-k)HV HP)as H.
 assert(HR:a_rows E(env_rows E-k)=env_rows E)by(unfold a_rows;rewrite Z.min_l by lia;reflexivity).
 rewrite HR in H.
 change((a_output E pix(env_rows E-k)(env_channels E),a_index E pix(env_rows E-k)(env_channels E))=
 (prefix_output E pix(env_channels E),prefix_index E pix(env_channels E)))in H.
 injection H as HO HI;tauto.
Qed.
Lemma a_pass_next : forall E pix k,
 pool_valid E ->0<=pix<env_pixels E ->9<k<=env_rows E ->
 a_output E pix(env_rows E-k)(env_channels E)=a_loop_output E pix(k-9) /\
 a_index E pix(env_rows E-k)(env_channels E)=a_loop_index E pix(k-9).
Proof.
 intros E pix k HV HP HK.
 pose proof(a_finished E pix(env_rows E-k)HV HP)as HF.
 pose proof(a_start E pix(env_rows E-(k-9))HV HP)as HS.
 assert(HR:a_rows E(env_rows E-k)=env_rows E-(k-9))by(unfold a_rows;rewrite Z.min_r by lia;lia).
 rewrite HR in HF.
 assert(Hpair:(a_output E pix(env_rows E-k)(env_channels E),a_index E pix(env_rows E-k)(env_channels E))=
 (a_loop_output E pix(k-9),a_loop_index E pix(k-9))).
 { unfold a_loop_output,a_loop_index.
   assert(Hnz:(k-9 =? 0)=false)by(apply Z.eqb_neq;lia);rewrite Hnz,HS.
   unfold a_previous. assert(Hbase:(env_rows E-(k-9) =? 0)=false)by(apply Z.eqb_neq;lia).
   rewrite Hbase. exact HF. }
 injection Hpair as HO HI;tauto.
Qed.
