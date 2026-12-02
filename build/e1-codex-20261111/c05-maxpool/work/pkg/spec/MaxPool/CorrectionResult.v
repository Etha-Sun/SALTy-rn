(* Pure structural bridge for the actual NaN repair and numeric RVV fold.
   No public-domain restriction is introduced by the internal non-NaN case. *)
From Coq Require Import ZArith List Lia Bool FunctionalExtensionality.
From SimpleC.SL Require Import Mem SeparationLogic.
From MaxPool Require Import Model KernelState MemoryViews WindowFacts NanProjection Extrema CorrectionSpec CorrectionState CorrectionFacts KernelFacts RvvKernel.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Local Open Scope Z_scope.
Lemma c05_fp_word : forall x,0<=bits32 x<4294967296.
Proof. intros;pose proof(mp_fp32_bits_range x);unfold bits32;lia. Qed.
Inductive c05_expr : Type :=
 | c05_leaf : Z -> c05_expr
 | c05_op : bool -> c05_expr -> c05_expr -> c05_expr.
Fixpoint c05_eval(e:c05_expr):Z :=
 match e with c05_leaf v=>v|c05_op b x y=>mp_nl_op b(c05_eval x)(c05_eval y)end.
Fixpoint c05_rank_eval(e:c05_expr):Z :=
 match e with c05_leaf v=>mp_rank v|c05_op b x y=>
 (if b then Z.min else Z.max)(c05_rank_eval x)(c05_rank_eval y)end.
Fixpoint c05_leaves(e:c05_expr):list Z :=
 match e with c05_leaf v=>[v]|c05_op _ x y=>c05_leaves x++c05_leaves y end.
Lemma c05_eval_range : forall e,
 (forall v,In v(c05_leaves e)->0<=v<4294967296)->0<=c05_eval e<4294967296.
Proof.
 induction e;intros H;cbn in *;[apply H;auto|].
 apply mp_nl_op_range;[apply IHe1|apply IHe2];intros;apply H;apply in_or_app;auto.
Qed.
Lemma c05_op_non_nan : forall b x y,
 0<=x<4294967296 ->0<=y<4294967296 ->
 isnan(mp_nl_op b x y)=false ->isnan x=false /\ isnan y=false.
Proof.
 intros b x y Hx Hy Hn;destruct(nl_procnan x y)eqn:Hp.
 - assert(E:mp_nl_op b x y=z)by(unfold mp_nl_op;destruct b;unfold nl_fmin,nl_fmax;rewrite Hp;reflexivity).
 rewrite E,(mp_procnan_is_nan x y z Hx Hy Hp)in Hn;discriminate.
 - apply mp_procnan_none_inputs;exact Hp.
Qed.
Lemma c05_eval_non_nan : forall e,
 (forall v,In v(c05_leaves e)->0<=v<4294967296)->isnan(c05_eval e)=false ->
 (forall v,In v(c05_leaves e)->isnan v=false)/\mp_rank(c05_eval e)=c05_rank_eval e.
Proof.
 induction e as[v|b x IHx y IHy];intros HW HN.
 - cbn in *;split;[intros u[Hu|Hu];[subst;assumption|contradiction]|reflexivity].
 - assert(HX:forall v,In v(c05_leaves x)->0<=v<4294967296)by(intros;apply HW;cbn;apply in_or_app;auto).
 assert(HY:forall v,In v(c05_leaves y)->0<=v<4294967296)by(intros;apply HW;cbn;apply in_or_app;auto).
 destruct(c05_op_non_nan b _ _(c05_eval_range x HX)(c05_eval_range y HY)HN)as[NX NY].
 destruct(IHx HX NX)as[LX RX];destruct(IHy HY NY)as[LY RY].
 split;[intros v Hv;apply in_app_or in Hv;destruct Hv;auto|].
 cbn[c05_eval c05_rank_eval];unfold mp_nl_op;destruct b.
 + rewrite mp_nl_min_rank by(auto using c05_eval_range);rewrite mp_num_min_rank_value,RX,RY;reflexivity.
 + rewrite mp_nl_max_rank by(auto using c05_eval_range);rewrite mp_num_max_rank_value,RX,RY;reflexivity.
Qed.
Definition c05_tree_expr (v:Z->c05_expr):c05_expr :=
 c05_op false(c05_op false(c05_op false(v 2)(v 3))(c05_op false(v 4)(v 5)))
 (c05_op false(c05_op false(c05_op false(v 0)(v 1))(v 8))(c05_op false(v 6)(v 7))).
Definition c05_group_expr (v:Z->Z)(K g:Z):c05_expr :=
 c05_tree_expr(fun tap=>c05_leaf(v(mp_row_index K g tap))).
Fixpoint c05_groups_expr(v:Z->Z)(K lo hi:Z)(n:nat):c05_expr :=
 match n with
 | O=>c05_op true(c05_op false(c05_group_expr v K 0)(c05_leaf lo))(c05_leaf hi)
 | S m=>c05_op true(c05_op false(c05_groups_expr v K lo hi m)
 (c05_group_expr v K(Z.of_nat(S m))))(c05_leaf hi)
 end.
Definition c05_z_tree(v:Z->Z):Z :=
 Z.max(Z.max(Z.max(v 2)(v 3))(Z.max(v 4)(v 5)))
 (Z.max(Z.max(Z.max(v 0)(v 1))(v 8))(Z.max(v 6)(v 7))).
Definition c05_z_group(v:Z->Z)(K g:Z):Z:=c05_z_tree(fun tap=>v(mp_row_index K g tap)).
Fixpoint c05_z_groups(v:Z->Z)(K:Z)(n:nat):Z :=
 match n with O=>c05_z_group v K 0|S m=>Z.max(c05_z_groups v K m)(c05_z_group v K(Z.of_nat(S m)))end.
Fixpoint c05_z_prefix(v:Z->Z)(n:nat):Z :=
 match n with O=>v 0|S m=>Z.max(c05_z_prefix v m)(v(1+Z.of_nat m))end.
Lemma c05_z_clamp_step : forall a b lo hi,
 Z.min(Z.max(Z.min(Z.max a lo)hi)b)hi=Z.min(Z.max(Z.max a b)lo)hi.
Proof. intros;lia. Qed.
Lemma c05_rank_groups : forall n v K lo hi,
 c05_rank_eval(c05_groups_expr v K lo hi n)=
 Z.min(Z.max(c05_z_groups(fun i=>mp_rank(v i))K n)(mp_rank lo))(mp_rank hi).
Proof.
 induction n;intros;cbn[c05_groups_expr c05_rank_eval c05_z_groups];
 unfold c05_group_expr,c05_tree_expr,c05_z_group,c05_z_tree;cbn[c05_rank_eval];[reflexivity|].
 rewrite IHn;apply c05_z_clamp_step.
Qed.
Lemma c05_z_tree_upper : forall v M,(forall tap,0<=tap<9->v tap<=M)->c05_z_tree v<=M.
Proof. intros;unfold c05_z_tree;repeat apply Z.max_lub;apply H;lia. Qed.
Lemma c05_z_tree_lower : forall v tap,0<=tap<9->v tap<=c05_z_tree v.
Proof.
 intros v tap Htap;assert(tap=0\/tap=1\/tap=2\/tap=3\/tap=4\/tap=5\/tap=6\/tap=7\/tap=8)by lia.
 destruct H as[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]];subst tap;unfold c05_z_tree.
 - eapply Z.le_trans;[|apply Z.le_max_r];eapply Z.le_trans;[|apply Z.le_max_l];eapply Z.le_trans;[|apply Z.le_max_l];apply Z.le_max_l.
 - eapply Z.le_trans;[|apply Z.le_max_r];eapply Z.le_trans;[|apply Z.le_max_l];eapply Z.le_trans;[|apply Z.le_max_l];apply Z.le_max_r.
 - eapply Z.le_trans;[|apply Z.le_max_l];eapply Z.le_trans;[|apply Z.le_max_l];apply Z.le_max_l.
 - eapply Z.le_trans;[|apply Z.le_max_l];eapply Z.le_trans;[|apply Z.le_max_l];apply Z.le_max_r.
 - eapply Z.le_trans;[|apply Z.le_max_l];eapply Z.le_trans;[|apply Z.le_max_r];apply Z.le_max_l.
 - eapply Z.le_trans;[|apply Z.le_max_l];eapply Z.le_trans;[|apply Z.le_max_r];apply Z.le_max_r.
 - eapply Z.le_trans;[|apply Z.le_max_r];eapply Z.le_trans;[|apply Z.le_max_r];apply Z.le_max_l.
 - eapply Z.le_trans;[|apply Z.le_max_r];eapply Z.le_trans;[|apply Z.le_max_r];apply Z.le_max_r.
 - eapply Z.le_trans;[|apply Z.le_max_r];eapply Z.le_trans;[|apply Z.le_max_l];apply Z.le_max_r.
Qed.
Print Assumptions c05_eval_range.
Print Assumptions c05_op_non_nan.
Print Assumptions c05_eval_non_nan.
Print Assumptions c05_rank_groups.
Print Assumptions c05_z_tree_upper.
Print Assumptions c05_z_tree_lower.

Lemma c05_z_prefix_upper : forall n v M,
 (forall i,0<=i<=Z.of_nat n->v i<=M)->c05_z_prefix v n<=M.
Proof. induction n;intros;cbn[c05_z_prefix];[apply H;lia|apply Z.max_lub;[apply IHn;intros;apply H;lia|apply H;lia]]. Qed.
Lemma c05_z_prefix_lower : forall n v i,0<=i<=Z.of_nat n->v i<=c05_z_prefix v n.
Proof.
 induction n;intros v i Hi;cbn[c05_z_prefix].
 - assert(i=0)by lia;subst;lia.
 - destruct(Z_le_dec i(Z.of_nat n));[pose proof(IHn v i ltac:(lia));lia|].
 replace i with(1+Z.of_nat n)by lia;lia.
Qed.
Lemma c05_z_groups_upper : forall n v K M,
 (forall g tap,0<=g<=Z.of_nat n->0<=tap<9->v(mp_row_index K g tap)<=M)->
 c05_z_groups v K n<=M.
Proof.
 induction n;intros;cbn[c05_z_groups];[apply c05_z_tree_upper;intros;apply H;lia|].
 apply Z.max_lub;[apply IHn;intros;apply H;lia|apply c05_z_tree_upper;intros;apply H;lia].
Qed.
Lemma c05_z_groups_lower : forall n v K g tap,
 0<=g<=Z.of_nat n->0<=tap<9->v(mp_row_index K g tap)<=c05_z_groups v K n.
Proof.
 induction n;intros v K g tap Hg Htap;cbn[c05_z_groups].
 - assert(g=0)by lia;subst;exact(c05_z_tree_lower(fun j=>v(mp_row_index K 0 j))tap Htap).
 - destruct(Z_le_dec g(Z.of_nat n)).
 + pose proof(IHn v K g tap ltac:(lia)Htap);lia.
 + replace g with(Z.of_nat(S n))by lia;eapply Z.le_trans;[exact(c05_z_tree_lower(fun j=>v(mp_row_index K(Z.of_nat(S n))j))tap Htap)|apply Z.le_max_r].
Qed.
Lemma c05_consumed_positive : forall K n,0<=K->0<=n->1<=mp_consumed K n.
Proof. intros;unfold mp_consumed;destruct(Z.ltb_spec K 1);lia. Qed.
Lemma c05_index_consumed : forall K n g tap,
 0<=K->0<=n->(n=0\/9*n<K)->0<=g<=n->0<=tap<9->
 0<=mp_row_index K g tap<mp_consumed K n.
Proof.
 intros;unfold mp_row_index,mp_consumed.
 destruct(Z.ltb_spec K 1);destruct(Z.ltb_spec tap(K-9*g));destruct H1;subst;lia.
Qed.
Lemma c05_index_cover : forall K n i,
 0<=K->0<=n->0<=i<mp_consumed K n->
 0<=i/9<=n /\ mp_row_index K(i/9)(i mod 9)=i.
Proof.
 intros K n i HK Hn Hi;pose proof(Z.div_mod i 9 ltac:(lia))as HD;pose proof(Z.mod_pos_bound i 9 ltac:(lia))as HM.
 assert(Hq:0<=i/9)by(apply Z.div_pos;lia).
 unfold mp_consumed in Hi;unfold mp_row_index;destruct(Z.ltb_spec K 1).
 - assert(EK:K=0)by lia;subst K;assert(Ei:i=0)by lia;subst i;cbn;lia.
 - destruct(Z.ltb_spec(i mod 9)(K-9*(i/9)));split;lia.
Qed.
Lemma c05_z_groups_prefix : forall n v K,
 0<=K->(n=O\/9*Z.of_nat n<K)->
 c05_z_groups v K n=c05_z_prefix v(Z.to_nat(mp_consumed K(Z.of_nat n)-1)).
Proof.
 intros n v K HK HA;assert(HC:1<=mp_consumed K(Z.of_nat n))by(apply c05_consumed_positive;lia).
 apply Z.le_antisymm.
 - apply c05_z_groups_upper;intros g tap Hg Htap;apply c05_z_prefix_lower;rewrite Z2Nat.id by lia.
 pose proof(c05_index_consumed K(Z.of_nat n)g tap HK ltac:(lia)ltac:(destruct HA;[left;subst;reflexivity|auto])Hg Htap);lia.
 - apply c05_z_prefix_upper;intros i Hi;rewrite Z2Nat.id in Hi by lia.
 destruct(c05_index_cover K(Z.of_nat n)i HK ltac:(lia)ltac:(lia))as[Hg HE].
 rewrite <-HE;apply c05_z_groups_lower;[exact Hg|pose proof(Z.mod_pos_bound i 9 ltac:(lia));lia].
Qed.
Lemma c05_last_group_active : forall K g,
 0<=K->0<=g<=mp_extra_groups K->g=0\/9*g<K.
Proof.
 intros K g HK Hg;unfold mp_extra_groups,mp_remaining in Hg;destruct(Z.ltb_spec 9 K).
 - pose proof(Z.div_mod(K-9+8)9 ltac:(lia));pose proof(Z.mod_pos_bound(K-9+8)9 ltac:(lia));right;lia.
 - change(0<=g<=0)in Hg;left;lia.
Qed.
Lemma c05_consumed_last : forall K,0<=K->mp_consumed K(mp_extra_groups K)=Z.max 1 K.
Proof.
 intros K HK;unfold mp_extra_groups,mp_remaining.
 destruct(Z.ltb_spec 9 K).
 - unfold mp_consumed;assert(E:(K<?1)=false)by(apply Z.ltb_ge;lia);rewrite E.
 rewrite Z.max_r by lia;apply Z.min_l.
 pose proof(Z.div_mod(K-9+8)9 ltac:(lia));pose proof(Z.mod_pos_bound(K-9+8)9 ltac:(lia));lia.
 - change(mp_consumed K 0=Z.max 1 K);unfold mp_consumed.
 destruct(Z.ltb_spec K 1);lia.
Qed.
Print Assumptions c05_z_groups_prefix.
Print Assumptions c05_last_group_active.
Print Assumptions c05_consumed_last.
Lemma c05_tree_leaves_bound : forall v,
 (forall tap,0<=tap<9->forall w,In w(c05_leaves(v tap))->0<=w<4294967296)->
 forall w,In w(c05_leaves(c05_tree_expr v))->0<=w<4294967296.
Proof.
 intros v HV w Hw;cbn[c05_tree_expr c05_leaves]in Hw.
 repeat rewrite in_app_iff in Hw;destruct Hw as[[[H|H]|[H|H]]|[[[H|H]|H]|[H|H]]].
 all:first[solve[apply(HV 0);[lia|assumption]]|solve[apply(HV 1);[lia|assumption]]|solve[apply(HV 2);[lia|assumption]]|solve[apply(HV 3);[lia|assumption]]|solve[apply(HV 4);[lia|assumption]]|solve[apply(HV 5);[lia|assumption]]|solve[apply(HV 6);[lia|assumption]]|solve[apply(HV 7);[lia|assumption]]|solve[apply(HV 8);[lia|assumption]]].
Qed.
Lemma c05_tree_leaves_member : forall v tap w,
 0<=tap<9->In w(c05_leaves(v tap))->In w(c05_leaves(c05_tree_expr v)).
Proof.
 intros v tap w Htap Hw;assert(tap=0\/tap=1\/tap=2\/tap=3\/tap=4\/tap=5\/tap=6\/tap=7\/tap=8)by lia.
 cbn[c05_tree_expr c05_leaves];repeat rewrite in_app_iff.
 destruct H as[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]];subst tap;tauto.
Qed.
Lemma c05_groups_leaves_bound : forall n v K lo hi,
 (forall i,0<=v i<4294967296)->0<=lo<4294967296->0<=hi<4294967296->
 forall w,In w(c05_leaves(c05_groups_expr v K lo hi n))->0<=w<4294967296.
Proof.
 induction n;intros v K lo hi HV HL HH w Hw;cbn[c05_groups_expr c05_leaves]in Hw;
 repeat rewrite in_app_iff in Hw.
 - destruct Hw as[[Hw|Hw]|Hw];[|destruct Hw as[<-|[]];exact HL|destruct Hw as[<-|[]];exact HH].
 eapply c05_tree_leaves_bound;[|exact Hw];intros tap Htap u Hu;destruct Hu as[<-|[]];apply HV.
 - destruct Hw as[[Hw|Hw]|Hw];[exact(IHn v K lo hi HV HL HH w Hw)| |destruct Hw as[<-|[]];exact HH].
 eapply c05_tree_leaves_bound;[|exact Hw];intros tap Htap u Hu;destruct Hu as[<-|[]];apply HV.
Qed.
Lemma c05_groups_has_group : forall n v K lo hi g tap,
 0<=g<=Z.of_nat n->0<=tap<9->
 In(v(mp_row_index K g tap))(c05_leaves(c05_groups_expr v K lo hi n)).
Proof.
 induction n;intros v K lo hi g tap Hg Htap.
 - assert(g=0)by lia;subst;cbn[c05_groups_expr c05_leaves].
 apply in_or_app;left;apply in_or_app;left;eapply c05_tree_leaves_member with(tap:=tap);[exact Htap|cbn;auto].
 - cbn[c05_groups_expr c05_leaves];apply in_or_app;left;apply in_or_app.
 destruct(Z_le_dec g(Z.of_nat n)).
 + left;apply IHn;lia.
 + right;replace g with(Z.of_nat(S n))by lia;eapply c05_tree_leaves_member with(tap:=tap);[exact Htap|cbn;auto].
Qed.
Lemma c05_groups_has_bounds : forall n v K lo hi,
 In lo(c05_leaves(c05_groups_expr v K lo hi n))/\In hi(c05_leaves(c05_groups_expr v K lo hi n)).
Proof.
 induction n;intros;cbn[c05_groups_expr c05_leaves];repeat rewrite in_app_iff;
 [cbn;tauto|destruct(IHn v K lo hi);cbn;tauto].
Qed.
Lemma c05_non_nan_all : forall v K lo hi,
 0<=K->(forall i,0<=v i<4294967296)->0<=lo<4294967296->0<=hi<4294967296->
 isnan(c05_eval(c05_groups_expr v K lo hi(Z.to_nat(mp_extra_groups K))))=false->
 isnan lo=false /\isnan hi=false /\forall i,0<=i<Z.max 1 K->isnan(v i)=false.
Proof.
 intros v K lo hi HK HV HL HH HN.
 destruct(c05_eval_non_nan _ (c05_groups_leaves_bound _ _ _ _ _ HV HL HH)HN)as[HNall HR].
 destruct(c05_groups_has_bounds(Z.to_nat(mp_extra_groups K))v K lo hi)as[IL IH].
 split;[apply HNall;exact IL|];split;[apply HNall;exact IH|].
 intros i Hi;apply HNall.
 destruct(c05_index_cover K(mp_extra_groups K)i HK(mp_extra_groups_nonnegative K)
 ltac:(rewrite c05_consumed_last by lia;exact Hi))as[Hg HE].
 rewrite <-HE;apply c05_groups_has_group;[rewrite Z2Nat.id by apply mp_extra_groups_nonnegative;exact Hg|pose proof(Z.mod_pos_bound i 9 ltac:(lia));lia].
Qed.
Fixpoint c05_rv_prefix(v:Z->Z)(n:nat):Z :=
 match n with O=>v 0|S m=>rv_fmax(c05_rv_prefix v m)(v(1+Z.of_nat m))end.
Lemma c05_rv_prefix_numeric : forall n v,
 (forall i,0<=v i<4294967296)->
 (forall i,0<=i<=Z.of_nat n->isnan(v i)=false)->
 0<=c05_rv_prefix v n<4294967296/\isnan(c05_rv_prefix v n)=false/\
 mp_rank(c05_rv_prefix v n)=c05_z_prefix(fun i=>mp_rank(v i))n.
Proof.
 induction n;intros v HV HN;[cbn;repeat split;try apply HV;try(apply HN;lia);reflexivity|].
 destruct(IHn v HV ltac:(intros;apply HN;lia))as[HW[HNp HR]].
 cbn[c05_rv_prefix c05_z_prefix];rewrite mp_rvv_max_rank by(auto;apply HN;lia).
 split;[apply mp_num_max_range;auto|];split.
 - unfold mp_num_max;destruct(mp_rank(c05_rv_prefix v n)<?mp_rank(v(1+Z.of_nat n)));[apply HN;lia|exact HNp].
 - rewrite mp_num_max_rank_value,HR;reflexivity.
Qed.
Lemma c05_numeric_grouped : forall v K lo hi,
 0<=K->(forall i,0<=v i<4294967296)->0<=lo<4294967296->0<=hi<4294967296->
 isnan(c05_eval(c05_groups_expr v K lo hi(Z.to_nat(mp_extra_groups K))))=false->
 rv_fmin(rv_fmax(c05_rv_prefix v(Z.to_nat(Z.max 1 K-1)))lo)hi=
 c05_eval(c05_groups_expr v K lo hi(Z.to_nat(mp_extra_groups K))).
Proof.
 intros v K lo hi HK HV HL HH HN.
 destruct(c05_non_nan_all v K lo hi HK HV HL HH HN)as[NL[NH NV]].
 assert(HP:forall i,0<=i<=Z.of_nat(Z.to_nat(Z.max 1 K-1))->isnan(v i)=false)by(intros;apply NV;rewrite Z2Nat.id in H by lia;lia).
 destruct(c05_rv_prefix_numeric _ v HV HP)as[HW[NP RP]].
 rewrite mp_rvv_max_rank by assumption.
 assert(Hmax:0<=mp_num_max(c05_rv_prefix v(Z.to_nat(Z.max 1 K-1)))lo<4294967296)by(apply mp_num_max_range;assumption).
 assert(Nmax:isnan(mp_num_max(c05_rv_prefix v(Z.to_nat(Z.max 1 K-1)))lo)=false)by(unfold mp_num_max;destruct(mp_rank _<?mp_rank _);assumption).
 rewrite mp_rvv_min_rank by assumption.
 apply mp_rank_injective;[apply mp_num_min_range;assumption|apply c05_eval_range;apply c05_groups_leaves_bound;assumption|].
 rewrite mp_num_min_rank_value,mp_num_max_rank_value,RP.
 destruct(c05_eval_non_nan _ (c05_groups_leaves_bound _ _ _ _ _ HV HL HH)HN)as[_ HR];rewrite HR,c05_rank_groups.
 assert(HA:Z.to_nat(mp_extra_groups K)=O\/9*Z.of_nat(Z.to_nat(mp_extra_groups K))<K).
 { destruct(c05_last_group_active K(mp_extra_groups K)HK ltac:(pose proof(mp_extra_groups_nonnegative K);lia))as[HZ|HG].
 - left;rewrite HZ;reflexivity.
 - right;rewrite Z2Nat.id by apply mp_extra_groups_nonnegative;exact HG. }
 rewrite(c05_z_groups_prefix(Z.to_nat(mp_extra_groups K))(fun i=>mp_rank(v i))K HK HA).
 rewrite Z2Nat.id by apply mp_extra_groups_nonnegative;rewrite c05_consumed_last by exact HK;reflexivity.
Qed.
Print Assumptions c05_non_nan_all.
Print Assumptions c05_numeric_grouped.
Definition c05_raw_word F PT table offset channel(row:Z):Z :=
 bits32(mp_get F(mp_ptr_get PT(table+8*row)+offset+4*channel)).
Lemma c05_raw_word_range : forall F PT table offset channel row,
 0<=c05_raw_word F PT table offset channel row<4294967296.
Proof. intros;unfold c05_raw_word;apply c05_fp_word. Qed.
Lemma c05_group_eval_range : forall F PT table offset channel K g,
 0<=c05_eval(c05_group_expr(c05_raw_word F PT table offset channel)K g)<4294967296.
Proof.
 intros;apply c05_eval_range;unfold c05_group_expr;apply c05_tree_leaves_bound.
 intros tap Htap w Hw;destruct Hw as[<-|[]];apply c05_raw_word_range.
Qed.
Lemma c05_groups_eval_range : forall n F PT table offset channel K lo hi,
 0<=c05_eval(c05_groups_expr(c05_raw_word F PT table offset channel)K(bits32 lo)(bits32 hi)n)<4294967296.
Proof.
 intros;apply c05_eval_range;apply c05_groups_leaves_bound;auto using c05_raw_word_range,c05_fp_word.
Qed.
Ltac c05_word_bound := lazymatch goal with
 | |- 0<=c05_eval(c05_group_expr _ _ _)<4294967296=>apply c05_group_eval_range
 | |- 0<=c05_eval(c05_groups_expr _ _ _ _ _)<4294967296=>apply c05_groups_eval_range
 | |- 0<=bits32 _<4294967296=>apply c05_fp_word
 | |- 0<=bits_of_fp32 ?x<4294967296=>pose proof(mp_fp32_bits_range x);lia
 | |- 0<=mp_nl_op _ _ _<4294967296=>apply mp_nl_op_range;c05_word_bound
 | |- ?G=>idtac "WORD SIDE CONDITION" G;fail 1
 end.
Lemma c05_group_marker : forall F PT table offset K g channel,
 c05_group_word F PT table offset K g channel=
 mp_nan_project(c05_eval(c05_group_expr(c05_raw_word F PT table offset channel)K g)).
Proof.
 intros;unfold c05_group_word,c05_input_word,c05_group_expr,c05_tree_expr,c05_eval,c05_raw_word.
 rewrite mp_nan_tree_projection by apply c05_fp_word;reflexivity.
Qed.
Local Opaque mp_nl_op.
Lemma c05_previous_marker : forall n F PT table offset K channel lo hi,
 c05_previous_word F PT table offset K channel lo hi(S n)=
 mp_nan_project(c05_eval(c05_groups_expr(c05_raw_word F PT table offset channel)K(bits32 lo)(bits32 hi)n)).
Proof.
 induction n;intros.
 - cbn[c05_previous_word];rewrite c05_group_marker.
 rewrite(mp_restore_project_lift_left false)by c05_word_bound.
 rewrite(mp_restore_project_lift_left true)by c05_word_bound.
 reflexivity.
 - change(mp_restore_bits(mp_restore_bits(c05_previous_word F PT table offset K channel lo hi(S n))
 (c05_group_word F PT table offset K(Z.of_nat(S n))channel)0)(bits32 hi)0=
 mp_nan_project(c05_eval(c05_groups_expr(c05_raw_word F PT table offset channel)K(bits32 lo)(bits32 hi)(S n)))).
 rewrite IHn,c05_group_marker.
 rewrite(mp_restore_project_lift_both false)by c05_word_bound.
 rewrite(mp_restore_project_lift_left true)by c05_word_bound.
 reflexivity.
Qed.
Lemma c05_correct_word : forall F PT table offset K channel lo hi,
 0<=K->
 (if c05_previous_word F PT table offset K channel lo hi(c05_group_count K)=?0
 then rv_fmin(rv_fmax(c05_rv_prefix(c05_raw_word F PT table offset channel)(Z.to_nat(Z.max 1 K-1)))(bits32 lo))(bits32 hi)
 else c05_previous_word F PT table offset K channel lo hi(c05_group_count K))=
 c05_eval(c05_groups_expr(c05_raw_word F PT table offset channel)K(bits32 lo)(bits32 hi)(Z.to_nat(mp_extra_groups K))).
Proof.
 intros;unfold c05_group_count;rewrite c05_previous_marker.
 set(e:=c05_groups_expr(c05_raw_word F PT table offset channel)K(bits32 lo)(bits32 hi)(Z.to_nat(mp_extra_groups K))).
 unfold mp_nan_project;destruct(isnan(c05_eval e))eqn:HN.
 - assert(Hnz:c05_eval e<>0)by(intro Hzero;rewrite Hzero in HN;discriminate).
 assert(Heq:(c05_eval e=?0)=false)by(apply Z.eqb_neq;exact Hnz);rewrite Heq;reflexivity.
 - cbn;apply c05_numeric_grouped;auto using c05_raw_word_range,c05_fp_word.
Qed.
Print Assumptions c05_group_marker.
Print Assumptions c05_previous_marker.
Print Assumptions c05_correct_word.
Local Transparent mp_nl_op.
Lemma c05_bits_arm : forall b x y,
 bits32(mp_arm b x y)=mp_nl_op b(bits32 x)(bits32 y).
Proof.
 intros;change(bits_of_fp32(fp32_of_bits(mp_nl_op b(bits32 x)(bits32 y)))=mp_nl_op b(bits32 x)(bits32 y)).
 apply mp_bits_of_fp32_of_bits;pose proof(mp_nl_op_range b(bits32 x)(bits32 y)(c05_fp_word x)(c05_fp_word y));lia.
Qed.
Lemma c05_eval_float_tree : forall v,
 c05_eval(c05_tree_expr(fun tap=>c05_leaf(bits32(v tap))))=bits32(mp_tree9 v).
Proof.
 intros;unfold c05_tree_expr,c05_eval,mp_tree9;cbv beta iota zeta;unfold mp_max.
 repeat rewrite c05_bits_arm;reflexivity.
Qed.
Lemma c05_group_float : forall F PT table offset K g channel,
 0<=K->0<=g<=mp_extra_groups K->
 (forall row,0<=row<mp_pointer_count K->mp_u64(mp_ptr_get PT(table+8*row)+offset)=mp_ptr_get PT(table+8*row)+offset)->
 c05_eval(c05_group_expr(c05_raw_word F PT table offset channel)K g)=bits32(mp_group_lane F PT table offset K g channel).
Proof.
 intros F PT table offset K g channel HK Hg HB;rewrite mp_group_lane_rows.
 unfold c05_group_expr,c05_raw_word;rewrite <-c05_eval_float_tree.
 f_equal;unfold c05_tree_expr.
 assert(HE:forall tap,0<=tap<9->
 bits32(mp_get F(mp_ptr_get PT(table+8*mp_row_index K g tap)+offset+4*channel))=
 bits32(mp_load_lane F(mp_row_base PT table offset K g tap)channel)).
 { intros tap Htap;unfold mp_load_lane,mp_row_base;rewrite HB;[reflexivity|].
 apply mp_row_index_in_range;[exact HK|lia|exact Htap|apply c05_last_group_active;assumption]. }
 rewrite(HE 0 ltac:(lia)),(HE 1 ltac:(lia)),(HE 2 ltac:(lia)),(HE 3 ltac:(lia)),
 (HE 4 ltac:(lia)),(HE 5 ltac:(lia)),(HE 6 ltac:(lia)),(HE 7 ltac:(lia)),(HE 8 ltac:(lia));reflexivity.
Qed.
Lemma c05_groups_float : forall n F PT table offset K channel lo hi,
 0<=K->Z.of_nat n<=mp_extra_groups K->
 (forall row,0<=row<mp_pointer_count K->mp_u64(mp_ptr_get PT(table+8*row)+offset)=mp_ptr_get PT(table+8*row)+offset)->
 c05_eval(c05_groups_expr(c05_raw_word F PT table offset channel)K(bits32 lo)(bits32 hi)n)=
 bits32(mp_after_groups F PT table offset K(Z.of_nat n)channel lo hi).
Proof.
 induction n;intros F PT table offset K channel lo hi HK Hg HB.
 - cbn[c05_groups_expr c05_eval];rewrite c05_group_float by(assumption||lia).
 rewrite mp_after_groups_zero;unfold mp_first,mp_min,mp_max;rewrite !c05_bits_arm;reflexivity.
 - cbn[c05_groups_expr c05_eval];rewrite IHn by(assumption||lia);rewrite c05_group_float by(assumption||lia).
 rewrite Nat2Z.inj_succ;change(Z.succ(Z.of_nat n))with(Z.of_nat n+1).
 rewrite mp_after_groups_successor by lia;unfold mp_more,mp_min,mp_max;rewrite !c05_bits_arm;reflexivity.
Qed.
Lemma c05_raw_rvv_prefix : forall n F PT table offset channel,
 (forall row,0<=row<=Z.of_nat n->mp_u64(mp_ptr_get PT(table+8*row)+offset)=mp_ptr_get PT(table+8*row)+offset)->
 c05_rv_prefix(c05_raw_word F PT table offset channel)n=mp_rvv_extra F PT table offset channel n.
Proof.
 induction n;intros F PT table offset channel HB;cbn[c05_rv_prefix mp_rvv_extra].
 - unfold c05_raw_word,mp_rvv_input_word;rewrite HB by lia;reflexivity.
 - rewrite IHn by(intros;apply HB;lia);unfold c05_raw_word,mp_rvv_input_word;rewrite HB by lia;reflexivity.
Qed.
Lemma c05_repair_at_offset : forall F PT table offset K channel lo hi,
 0<=K->
 (forall row,0<=row<mp_pointer_count K->mp_u64(mp_ptr_get PT(table+8*row)+offset)=mp_ptr_get PT(table+8*row)+offset)->
 (if c05_previous_word F PT table offset K channel lo hi(c05_group_count K)=?0
 then mp_rvv_clamped_word F PT table offset K channel lo hi
 else c05_previous_word F PT table offset K channel lo hi(c05_group_count K))=
 bits32(mp_result_lane F PT table offset K channel lo hi).
Proof.
 intros F PT table offset K channel lo hi HK HB.
 pose proof(c05_correct_word F PT table offset K channel lo hi HK)as HE.
 rewrite c05_raw_rvv_prefix in HE by(intros;apply HB;unfold mp_pointer_count;rewrite Z2Nat.id in H by lia;lia).
 rewrite c05_groups_float in HE by(assumption||rewrite Z2Nat.id by apply mp_extra_groups_nonnegative;lia).
 rewrite Z2Nat.id in HE by apply mp_extra_groups_nonnegative;exact HE.
Qed.
Print Assumptions c05_bits_arm.
Print Assumptions c05_group_float.
Print Assumptions c05_groups_float.
Print Assumptions c05_repair_at_offset.
Lemma c05_numeric_word_range : forall F PT table offset K channel lo hi,
 0<=mp_rvv_clamped_word F PT table offset K channel lo hi<4294967296.
Proof.
 intros;unfold mp_rvv_clamped_word,mp_rvv_acc_word.
 apply mp_rvv_fmin_range;[apply mp_rvv_fmax_range;[apply mp_rvv_extra_range|apply c05_fp_word]|apply c05_fp_word].
Qed.
Lemma c05_raw_shift : forall F PT table offset channel j,
 c05_raw_word F PT table(offset+4*channel)j=c05_raw_word F PT table offset(channel+j).
Proof.
 intros;apply functional_extensionality;intros row;unfold c05_raw_word;f_equal;f_equal;ring.
Qed.
Lemma c05_corrected_chunk : forall F PT table offset newoffset K channel vl lo hi,
 0<=K->0<=vl->newoffset=offset+4*channel->
 (forall row,0<=row<mp_pointer_count K->mp_u64(mp_ptr_get PT(table+8*row)+offset)=mp_ptr_get PT(table+8*row)+offset)->
 c05_corrected_floats F PT table newoffset K vl lo hi
 (mp_rvv_numeric_floats F PT table offset K channel vl lo hi)=
 vgen vl(fun j=>mp_result_lane F PT table offset K(channel+j)lo hi).
Proof.
 intros F PT table offset newoffset K channel vl lo hi HK Hvl Eoffset HB.
 apply(proj2(list_eq_ext _ _ mp_zero));split.
 - unfold c05_corrected_floats,rv_vse_f32_list;rewrite Zlength_vgen by lia;rewrite Zlength_vgen by lia;reflexivity.
 - intros j Hj;assert(Hjvl:0<=j<vl)by(unfold c05_corrected_floats,rv_vse_f32_list in Hj;rewrite Zlength_vgen in Hj by lia;exact Hj).
 unfold c05_corrected_floats,rv_vse_f32_list;rewrite !Znth_vgen by lia;unfold lane.
 rewrite c05_corrected_nth by exact Hjvl.
 assert(EN:Znth j(mp_rvv_numeric_floats F PT table offset K channel vl lo hi)mp_zero=
 of32(mp_rvv_clamped_word F PT table offset K(channel+j)lo hi)).
 { unfold mp_rvv_numeric_floats,vgen;rewrite List.map_map.
 change(Znth j(vgen vl(fun t=>of32(mp_rvv_clamped_word F PT table offset K(channel+t)lo hi)))mp_zero=of32(mp_rvv_clamped_word F PT table offset K(channel+j)lo hi)).
 rewrite Znth_vgen by lia;reflexivity. }
 unfold c05_numeric_word;rewrite EN;change(bits_of_fp32(of32(mp_rvv_clamped_word F PT table offset K(channel+j)lo hi)))with(bits_of_fp32(fp32_of_bits(mp_rvv_clamped_word F PT table offset K(channel+j)lo hi))).
 rewrite mp_bits_of_fp32_of_bits by(pose proof(c05_numeric_word_range F PT table offset K(channel+j)lo hi);lia).
 pose proof(c05_correct_word F PT table newoffset K j lo hi HK)as HE.
 rewrite Eoffset,c05_raw_shift in HE.
 rewrite c05_raw_rvv_prefix in HE by(intros;apply HB;unfold mp_pointer_count;rewrite Z2Nat.id in H by lia;lia).
 rewrite c05_groups_float in HE by(assumption||rewrite Z2Nat.id by apply mp_extra_groups_nonnegative;lia).
 rewrite Z2Nat.id in HE by apply mp_extra_groups_nonnegative.
 rewrite <-Eoffset in HE;cbv beta iota zeta;unfold mp_rvv_clamped_word,mp_rvv_acc_word;rewrite HE;apply mp_fp32_of_bits_of_fp32.
Qed.
Print Assumptions c05_numeric_word_range.
Print Assumptions c05_raw_shift.
Print Assumptions c05_corrected_chunk.
