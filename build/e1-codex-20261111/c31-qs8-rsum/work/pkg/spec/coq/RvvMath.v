From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From Qs8Rsum Require Import Model Math.
Import ListNotations.
Local Open Scope Z_scope.
Lemma rs_vgen_ext : forall N (f g:Z->Z),
 (forall j,0<=j<N -> f j=g j) -> vgen N f=vgen N g.
Proof.
 intros N f g E; destruct(Z_le_gt_dec 0 N).
 - apply(proj2(list_eq_ext _ _ 0)); split.
   + rewrite !Zlength_vgen by lia; reflexivity.
   + intros; rewrite Zlength_vgen in H by lia; rewrite !Znth_vgen by lia; apply E; assumption.
 - unfold vgen; assert(Z.to_nat N=0%nat) by lia; rewrite H; reflexivity.
Qed.
Lemma rs_vgen_nth : forall A:list Z, vgen(Zlength A)(fun j=>Znth j A 0)=A.
Proof.
 intros; apply(proj2(list_eq_ext _ _ 0)); split.
 - apply Zlength_vgen, Zlength_nonneg.
 - intros; rewrite Zlength_vgen in H by apply Zlength_nonneg.
   rewrite Znth_vgen by assumption; reflexivity.
Qed.
Lemma rs_map_vgen : forall N (f g:Z->Z),
 map g(vgen N f)=vgen N(fun j=>g(f j)).
Proof. intros; unfold vgen; rewrite map_map; reflexivity. Qed.
Lemma rs_sum_map_add : forall (L:list Z) (f g:Z->Z),
 rs_sum(map(fun j=>f j+g j)L)=rs_sum(map f L)+rs_sum(map g L).
Proof. intros; unfold rs_sum; induction L; cbn; lia. Qed.
Lemma rs_sum_vgen_add : forall N (f g:Z->Z),
 rs_sum(vgen N(fun j=>f j+g j))=rs_sum(vgen N f)+rs_sum(vgen N g).
Proof. intros; unfold vgen; apply rs_sum_map_add. Qed.
Lemma rs_in_Zseq : forall n start j,
 In j(Zseq start n) -> start<=j<start+Z.of_nat n.
Proof.
 induction n; intros start j H; cbn [Zseq] in H; [contradiction|].
 destruct H as [E|H]; [subst; lia|].
 specialize(IHn (Z.succ start) j H); rewrite Nat2Z.inj_succ; lia.
Qed.
Lemma rs_sum_map_zero : forall (L:list Z) (f:Z->Z),
 (forall j,In j L -> f j=0) -> rs_sum(map f L)=0.
Proof.
 intros L f; induction L; intros H; [reflexivity|].
 unfold rs_sum in *; cbn.
 rewrite H by (left; reflexivity).
 rewrite IHL by (intros; apply H;right;assumption); lia.
Qed.
Lemma rs_sum_vgen_cond : forall N vl (f:Z->Z),
 0<=vl<=N -> rs_sum(vgen N(fun j=>if j<?vl then f j else 0))=rs_sum(vgen vl f).
Proof.
 intros N vl f H.
 assert (EN:Z.to_nat N=(Z.to_nat vl+Z.to_nat(N-vl))%nat).
 { rewrite <- Z2Nat.inj_add by lia; f_equal; lia. }
 unfold vgen. rewrite EN,Zseq_app,map_app,rs_sum_app.
 assert(E1:map(fun j=>if j<?vl then f j else 0)(Zseq 0(Z.to_nat vl))=map f(Zseq 0(Z.to_nat vl))).
 { apply map_ext_in; intros j Hj; pose proof(rs_in_Zseq _ _ _ Hj).
   rewrite Z2Nat.id in H0 by lia; rewrite (proj2 (Z.ltb_lt j vl) ltac:(lia)); reflexivity. }
 rewrite E1.
 assert(E2:rs_sum(map(fun j=>if j<?vl then f j else 0)
 (Zseq(0+Z.of_nat(Z.to_nat vl))(Z.to_nat(N-vl))))=0).
 { apply rs_sum_map_zero; intros j Hj; pose proof(rs_in_Zseq _ _ _ Hj).
   rewrite Z2Nat.id in H0 by lia; rewrite (proj2 (Z.ltb_ge j vl) ltac:(lia)); reflexivity. }
 rewrite E2; lia.
Qed.
Print Assumptions rs_sum_vgen_cond.
Lemma rs_Forall_Znth : forall (P:Z->Prop) A j,
 Forall P A -> 0<=j<Zlength A -> P(Znth j A 0).
Proof.
 intros P A j H Hj; rewrite Forall_forall in H; apply H.
 unfold Znth; apply nth_In; rewrite Zlength_correct in Hj; lia.
Qed.
Lemma rs_Forall_vgen : forall (P:Z->Prop) N f,
 0<=N -> (forall j,0<=j<N -> P(f j)) -> Forall P(vgen N f).
Proof.
 intros P N f HN H; unfold vgen; apply Forall_forall.
 intros x Hx; apply in_map_iff in Hx; destruct Hx as [j [<- Hj]].
 apply H; pose proof(rs_in_Zseq _ _ _ Hj); rewrite Z2Nat.id in H0 by lia; lia.
Qed.
Lemma rs_Znth_app1 : forall (A B:list Z) j,
 0<=j<Zlength A -> Znth j (A++B) 0=Znth j A 0.
Proof.
 intros; unfold Znth; apply app_nth1; rewrite Zlength_correct in H; lia.
Qed.
Lemma rs_rv_byte_exact : forall x, -128<=x<=127 -> s8(u8 x)=x.
Proof.
 intros x H; unfold s8,u8; rewrite Z.mod_mod by lia.
 destruct (Z_lt_dec x 0).
 - assert(E:x mod 256=x+256).
   { rewrite <- (Z.mod_add x 1 256) by lia; apply Z.mod_small;lia. }
   rewrite E; destruct (x+256 <? 128) eqn:C; [apply Z.ltb_lt in C;lia|lia].
 - rewrite Z.mod_small by lia; destruct(x <? 128)eqn:C;[reflexivity|apply Z.ltb_ge in C;lia].
Qed.
Lemma rs_rv_add16_mod : forall a b, u16(s16 a+b)=u16(a+b).
Proof.
 intros; unfold s16,u16; destruct(a mod 65536 <? 32768).
 - rewrite Zplus_mod_idemp_l; reflexivity.
 - replace(a mod 65536-65536+b)with((a mod 65536+b)+(-1)*65536)by ring.
   rewrite Z.mod_add by lia;rewrite Zplus_mod_idemp_l;reflexivity.
Qed.
Lemma rs_rv_add16_plain : forall a b,
 -32768<=s16 a+b<32768 -> s16(u16(a+b))=s16 a+b.
Proof. intros; rewrite <-rs_rv_add16_mod; apply s16_u16_small; assumption. Qed.
Lemma rs_vle_decode : forall L vl T j,
 0<=j<vl -> vl<=Zlength L -> Forall(fun x=>-128<=x<=127)L ->
 s8(Znth j(rv_vle_s8_list vl L ++ T)0)=Znth j L 0.
Proof.
 intros L vl T j Hj HL HB.
 rewrite rs_Znth_app1 by (rewrite Zlength_vle_s8 by lia;lia).
 unfold rv_vle_s8_list; rewrite Znth_vgen by assumption.
 apply rs_rv_byte_exact; apply(rs_Forall_Znth _ L j HB);lia.
Qed.
Lemma rs_vtu16_sum : forall A L vl T it,
 0<=vl<=Zlength A -> vl<=Zlength L -> 0<=it<256 ->
 Forall(fun x=>-128<=x<=127)L ->
 Forall(fun a=>-128*it<=s16 a<=127*it)A ->
 rs_sum(map s16(rv_vwadd16_tu_list vl A(rv_vle_s8_list vl L++T)))=
 rs_sum(map s16 A)+rs_sum(sublist 0 vl L).
Proof.
 intros A L vl T it Hvl HL Hit HB HA.
 unfold rv_vwadd16_tu_list,vtu2.
 rewrite rs_map_vgen.
 assert(E: vgen (Zlength A)
 (fun j=>s16(if j<?vl then u16(Znth j A 0+s8(Znth j(rv_vle_s8_list vl L++T)0)) else Znth j A 0))=
 vgen (Zlength A)(fun j=>s16(Znth j A 0)+(if j<?vl then Znth j L 0 else 0))).
 { apply rs_vgen_ext;intros j Hj; destruct(j<?vl)eqn:C.
   - apply Z.ltb_lt in C;rewrite rs_vle_decode by (try assumption;lia).
     rewrite rs_rv_add16_plain;[reflexivity|].
     pose proof(rs_Forall_Znth _ A j HA Hj).
     pose proof(rs_Forall_Znth _ L j HB ltac:(lia)); cbv beta in *; lia.
   - lia. }
 rewrite E,rs_sum_vgen_add,<-rs_map_vgen,rs_vgen_nth.
 rewrite rs_sum_vgen_cond by assumption.
 assert(E2:vgen vl(fun j=>Znth j L 0)=sublist 0 vl L).
 { apply(proj2(list_eq_ext _ _ 0));split.
   - rewrite Zlength_vgen,Zlength_sublist0 by lia;reflexivity.
   - intros j Hj;rewrite Zlength_vgen in Hj by lia;rewrite Znth_vgen by assumption.
     rewrite Znth_sublist by lia;f_equal;lia. }
 rewrite E2;reflexivity.
Qed.
Print Assumptions rs_vtu16_sum.
Lemma rs_vtu16_bounds : forall A L vl T it,
 0<=vl<=Zlength A -> vl<=Zlength L -> 0<=it<256 ->
 Forall(fun x=>-128<=x<=127)L ->
 Forall(fun a=>-128*it<=s16 a<=127*it)A ->
 Forall(fun a=>-128*(it+1)<=s16 a<=127*(it+1))
 (rv_vwadd16_tu_list vl A(rv_vle_s8_list vl L++T)).
Proof.
 intros A L vl T it Hvl HL Hit HB HA.
 unfold rv_vwadd16_tu_list,vtu2;apply rs_Forall_vgen;[apply Zlength_nonneg|].
 intros j Hj; destruct(j<?vl)eqn:C.
 - apply Z.ltb_lt in C;rewrite rs_vle_decode by (try assumption;lia).
   pose proof(rs_Forall_Znth _ A j HA Hj).
   pose proof(rs_Forall_Znth _ L j HB ltac:(lia));cbv beta in *.
   rewrite rs_rv_add16_plain by lia;lia.
 - pose proof(rs_Forall_Znth _ A j HA Hj);cbv beta in *;lia.
Qed.
From Qs8Rsum Require Import RvvState.
Lemma rs_rnarrow_step : forall L start count it vl A T,
 0<=start -> 0<=count -> start+count+vl<=Zlength L ->
 0<=vl<=Zlength A -> 0<=it<256 ->
 Forall(fun x=>-128<=x<=127)L ->
 rs_rnarrow L start count it A ->
 rs_rnarrow L start (count+vl) (it+1)
 (rv_vwadd16_tu_list vl A
 (rv_vle_s8_list vl (sublist(start+count)(Zlength L)L)++T)).
Proof.
 intros L start count it vl A T Hs Hc Hend Hvl Hit HL [HS HA].
 assert(Hlen:vl<=Zlength(sublist(start+count)(Zlength L)L)).
 { rewrite Zlength_sublist by (split;lia);lia. }
 assert(HL':Forall(fun x=>-128<=x<=127)(sublist(start+count)(Zlength L)L)).
 { apply rs_Forall_sublist;assumption. }
 split.
 - rewrite rs_vtu16_sum with(it:=it) by assumption.
   rewrite HS,Zsublist_Zsublist by lia.
   replace(0+(start+count))with(start+count)by lia.
   replace(vl+(start+count))with(start+count+vl)by lia.
   replace(start+(count+vl))with(start+count+vl)by lia.
   rewrite (sublist_split start(start+count+vl)(start+count)L)by lia.
   rewrite rs_sum_app;reflexivity.
 - apply rs_vtu16_bounds;assumption.
Qed.
Print Assumptions rs_rnarrow_step.
Lemma rs_vgen_nth_N : forall N A, Zlength A=N -> vgen N(fun j=>Znth j A 0)=A.
Proof. intros N A H;rewrite <-H;apply rs_vgen_nth. Qed.
Lemma rs_sum_map_u32 : forall A, u32(rs_sum(map u32 A))=u32(rs_sum A).
Proof.
 intros; change(NeonLib.w32(rs_sum(map NeonLib.w32 A))=NeonLib.w32(rs_sum A)).
 apply rs_w32_sum_map.
Qed.
Lemma rs_rv_drain_sum : forall N W A,
 0<=N -> Zlength W=N -> Zlength A=N ->
 u32(rs_sum(rv_vwadd_wv_i32_list N W A))=u32(rs_sum W+rs_sum(map s16 A)).
Proof.
 intros N W A HN HW HA.
 unfold rv_vwadd_wv_i32_list,vmap2,rv_wadd32_16.
 rewrite <-rs_map_vgen,rs_sum_map_u32,rs_sum_vgen_add.
 rewrite (rs_vgen_nth_N N W HW),<-rs_map_vgen,(rs_vgen_nth_N N A HA).
 reflexivity.
Qed.
Lemma rs_rprefix_chunk : forall L start count,
 0<=start -> 0<=count -> start+count<=Zlength L ->
 rs_prefix L(start+count)=rs_prefix L start+rs_sum(sublist start(start+count)L).
Proof.
 intros;unfold rs_prefix;rewrite(sublist_split 0(start+count)start L)by lia.
 apply rs_sum_app.
Qed.
Lemma rs_rdrain : forall L start count it N W A,
 0<=N -> Zlength W=N -> Zlength A=N ->
 0<=start -> 0<=count -> start+count<=Zlength L ->
 rs_rwide L start W -> rs_rnarrow L start count it A ->
 rs_rwide L(start+count)(rv_vwadd_wv_i32_list N W A).
Proof.
 intros L start count it N W A HN HW HA Hs Hc Hend HS [HSum HB].
 unfold rs_rwide in *.
 rewrite rs_rv_drain_sum by assumption; rewrite HSum,rs_rprefix_chunk by assumption.
 unfold u32 in *;rewrite Z.add_mod by lia;rewrite HS;rewrite <-Z.add_mod by lia;reflexivity.
Qed.
Lemma rs_vgen_zero_sum : forall N, rs_sum(vgen N(fun _=>0))=0.
Proof. intros;unfold vgen;apply rs_sum_map_zero;auto. Qed.
Lemma rs_rwide_zero : forall L N,rs_rwide L 0(rv_vmv_v_x_u32_list N 0).
Proof.
 intros;unfold rs_rwide,rv_vmv_v_x_u32_list.
 change(u32(rs_sum(vgen N(fun _=>0)))=u32(rs_prefix L 0)).
 rewrite rs_vgen_zero_sum;reflexivity.
Qed.
Lemma rs_rnarrow_zero : forall L start N,
 0<=N -> rs_rnarrow L start 0 0(rv_vmv_v_x_u16_list N 0).
Proof.
 intros;unfold rs_rnarrow,rv_vmv_v_x_u16_list.
 split.
 - rewrite rs_map_vgen.
   change(rs_sum(vgen N(fun _=>0))=rs_sum(sublist start(start+0)L)).
   rewrite rs_vgen_zero_sum,Zsublist_nil by lia;reflexivity.
 - apply rs_Forall_vgen;[assumption|];intros;cbv beta;split;reflexivity.
Qed.
Lemma rs_Zlength_zero : forall A:list Z,Zlength A=0 -> A=[].
Proof. intros A H;destruct A;[reflexivity|rewrite Zlength_cons in H;pose proof(Zlength_nonneg A);lia]. Qed.
Print Assumptions rs_rdrain.
Print Assumptions rs_rnarrow_zero.
Lemma rs_rv_add_sum : forall N A B,
 0<=N -> Zlength A=N -> Zlength B=N ->
 u32(rs_sum(rv_vadd_vv_u32_list N A B))=u32(rs_sum A+rs_sum B).
Proof.
 intros N A B HN HA HB;unfold rv_vadd_vv_u32_list,vmap2,rv_add32.
 rewrite <-rs_map_vgen,rs_sum_map_u32,rs_sum_vgen_add.
 rewrite (rs_vgen_nth_N N A HA),(rs_vgen_nth_N N B HB);reflexivity.
Qed.
Definition rs_rfold (N:Z)(W:list Z):list Z :=
 rv_vadd_vv_u32_list N (rv_vget_list N 0 W)(rv_vget_list N 1 W).
Lemma rs_rfold_length : forall N W,0<=N -> Zlength(rs_rfold N W)=N.
Proof. intros;unfold rs_rfold,rv_vadd_vv_u32_list;apply Zlength_vmap2;assumption. Qed.
Lemma rs_sublist_all : forall A:list Z,sublist 0(Zlength A)A=A.
Proof. intros;unfold sublist;rewrite Zlength_correct,Nat2Z.id;cbn [skipn];apply firstn_all. Qed.
Lemma rs_rfold_sum : forall N W,
 0<=N -> Zlength W=2*N -> u32(rs_sum(rs_rfold N W))=u32(rs_sum W).
Proof.
 intros N W HN HW;unfold rs_rfold,rv_vget_list.
 replace (0*N)with 0 by ring;replace((0+1)*N)with N by ring.
 replace (1*N)with N by ring;replace((1+1)*N)with(2*N)by ring.
 rewrite rs_rv_add_sum.
 - rewrite <-rs_sum_app,<-sublist_split by lia.
   rewrite <-HW,rs_sublist_all;reflexivity.
 - assumption.
 - rewrite Zlength_sublist by (split;lia);lia.
 - rewrite Zlength_sublist by (split;lia);lia.
Qed.
Lemma rs_rwide_fold : forall L done N W,
 0<=N -> Zlength W=2*N -> rs_rwide L done W -> rs_rwide L done(rs_rfold N W).
Proof. intros;unfold rs_rwide in *;rewrite rs_rfold_sum by assumption;assumption. Qed.
Lemma rs_rwide_fold3 : forall L done M W,
 0<=M -> Zlength W=8*M -> rs_rwide L done W ->
 rs_rwide L done(rs_rfold M(rs_rfold(2*M)(rs_rfold(4*M)W))).
Proof.
 intros;apply rs_rwide_fold;[lia|rewrite rs_rfold_length by lia;lia|].
 apply rs_rwide_fold;[lia|rewrite rs_rfold_length by lia;lia|].
 apply rs_rwide_fold;[lia|lia|assumption].
Qed.
Lemma rs_rfold_left_sum : forall A s,fold_left rv_add32 A(u32 s)=u32(s+rs_sum A).
Proof.
 induction A;intros s;[unfold rs_sum;cbn;f_equal;lia|].
 change(fold_left rv_add32 A(u32(u32 s+a))=u32(s+rs_sum(a::A))).
 replace(u32(u32 s+a))with(u32(s+a))by(unfold u32;rewrite Zplus_mod_idemp_l;reflexivity).
 rewrite IHA;unfold rs_sum;cbn [fold_right];f_equal;lia.
Qed.
Lemma rs_rv_reduction_sum : forall N A,
 Zlength A=N -> rv_vredsum_val N A 0=u32(rs_sum A).
Proof.
 intros;unfold rv_vredsum_val;rewrite <-H,rs_sublist_all.
 change 0 with(u32 0)at 1;rewrite rs_rfold_left_sum,Z.add_0_l;reflexivity.
Qed.
Lemma rs_rv_output_exact : forall x,-2147483648<=x<=2147483647 -> s32(u32 x)=x.
Proof.
 intros x H;unfold s32,u32;rewrite Z.mod_mod by lia.
 destruct(Z_lt_dec x 0).
 - assert(E:x mod 4294967296=x+4294967296).
   { rewrite <- (Z.mod_add x 1 4294967296) by lia;apply Z.mod_small;lia. }
   rewrite E;destruct(x+4294967296 <? 2147483648)eqn:C;[apply Z.ltb_lt in C;lia|lia].
 - rewrite Z.mod_small by lia;destruct(x <? 2147483648)eqn:C;[reflexivity|apply Z.ltb_ge in C;lia].
Qed.
Lemma rs_rwide_result : forall L n N W,
 0<=n<=Zlength L -> n<=16777216 -> Forall(fun x=>-128<=x<=127)L ->
 Zlength W=N -> rs_rwide L n W -> s32(rv_vredsum_val N W 0)=rs_prefix L n.
Proof.
 intros L n N W Hn Hmax HL HW HS;rewrite rs_rv_reduction_sum by assumption.
 unfold rs_rwide in HS;rewrite HS;apply rs_rv_output_exact.
 pose proof(rs_prefix_bound L n Hn HL);lia.
Qed.
Print Assumptions rs_rwide_fold3.
Print Assumptions rs_rwide_result.
Lemma rs_rnarrow_first : forall L start N vl T,
 0<=start -> 0<=N -> 0<=vl<=N -> start+vl<=Zlength L ->
 Forall(fun x=>-128<=x<=127)L ->
 rs_rnarrow L start vl 1
 (rv_vwadd16_tu_list vl (rv_vmv_v_x_u16_list N 0)
 (rv_vle_s8_list vl (sublist start(Zlength L)L)++T)).
Proof.
 intros L start N vl T Hs HN Hvl Hend HL.
 assert(HA:Zlength(rv_vmv_v_x_u16_list N 0)=N).
 { unfold rv_vmv_v_x_u16_list;apply Zlength_vgen;assumption. }
 pose proof(rs_rnarrow_step L start 0 0 vl (rv_vmv_v_x_u16_list N 0) T
 Hs ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HL (rs_rnarrow_zero L start N HN))as E.
 rewrite !Z.add_0_r,!Z.add_0_l in E;exact E.
Qed.
Print Assumptions rs_rnarrow_first.
Definition rs_rscalar (M:Z)(W T:list Z):Z :=
 rv_vmv_x_s_s32
 (cons(rv_vredsum_val M(rs_rfold M(rs_rfold(2*M)(rs_rfold(4*M)W)))
 (Znth 0(rv_vmv_v_x_u32_list M 0)0))T).
Lemma rs_rscalar_result : forall L n M W T,
 0<M -> Zlength W=8*M ->
 0<=n<=Zlength L -> n<=16777216 -> Forall(fun x=>-128<=x<=127)L ->
 rs_rwide L n W -> rs_rscalar M W T=rs_prefix L n.
Proof.
 intros L n M W T HM HW Hn Hmax HL HS.
 unfold rs_rscalar,rv_vmv_x_s_s32.
 change(s32(rv_vredsum_val M(rs_rfold M(rs_rfold(2*M)(rs_rfold(4*M)W)))
 (Znth 0(rv_vmv_v_x_u32_list M 0)0))=rs_prefix L n).
 assert(E:Znth 0(rv_vmv_v_x_u32_list M 0)0=0).
 { unfold rv_vmv_v_x_u32_list;rewrite Znth_vgen by lia;reflexivity. }
 rewrite E;apply rs_rwide_result;try assumption.
 - rewrite rs_rfold_length by lia;reflexivity.
 - apply rs_rwide_fold3;try assumption;lia.
Qed.
Print Assumptions rs_rscalar_result.
