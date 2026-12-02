(* Semantic bridges, using the pinned library rather than replacement contracts. *)
From Coq Require Import ZArith List Lia Bool Ring.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
Local Open Scope Z_scope.
Lemma single_mul_comm : forall(x y:BinarySingleNaN.binary_float 24 128),
 @BinarySingleNaN.Bmult 24 128 eq_refl eq_refl mode_NE x y=
 @BinarySingleNaN.Bmult 24 128 eq_refl eq_refl mode_NE y x.
Proof.
 intros[sx|sx| |sx mx ex Hx][sy|sy| |sy my ey Hy];
 cbn[BinarySingleNaN.Bmult];try reflexivity;
 try solve[rewrite Bool.xorb_comm;reflexivity].
 apply BinarySingleNaN.B2SF_inj.
 rewrite !BinarySingleNaN.B2SF_SF2B.
 rewrite Bool.xorb_comm,Pos.mul_comm,Z.add_comm. reflexivity.
Qed.
Lemma single_add_comm : forall(x y:BinarySingleNaN.binary_float 24 128),
 @BinarySingleNaN.Bplus 24 128 eq_refl eq_refl mode_NE x y=
 @BinarySingleNaN.Bplus 24 128 eq_refl eq_refl mode_NE y x.
Proof.
 intros[sx|sx| |sx mx ex Hx][sy|sy| |sy my ey Hy];
 cbn[BinarySingleNaN.Bplus];try reflexivity;
 try solve[destruct sx,sy;reflexivity].
 rewrite(Z.min_comm ex ey).
 unfold BinarySingleNaN.Fplus_naive. rewrite Z.add_comm. reflexivity.
Qed.
Lemma fp32_mul_comm : forall x y,fp32_mul x y=fp32_mul y x.
Proof. intros. unfold fp32_mul,Binary.Bmult,fp32_binary_nan.
 rewrite single_mul_comm. reflexivity. Qed.
Lemma fp32_add_comm : forall x y,fp32_add x y=fp32_add y x.
Proof. intros. unfold fp32_add,Binary.Bplus,fp32_binary_nan.
 rewrite single_add_comm. reflexivity. Qed.
Print Assumptions fp32_mul_comm.
Print Assumptions fp32_add_comm.

Definition nb_range(x:Z):Prop:=0<=x<4294967296.
Definition nb_class(x y:Z):Prop:=x=y \/(isnan x=true /\ isnan y=true).
Lemma nb_class_refl : forall x,nb_class x x.
Proof. intros;left;reflexivity. Qed.
Lemma nb_class_sym : forall x y,nb_class x y -> nb_class y x.
Proof. unfold nb_class;intros;intuition congruence. Qed.
Lemma nb_class_trans : forall x y z,nb_class x y ->nb_class y z ->nb_class x z.
Proof. unfold nb_class;intros;intuition congruence. Qed.
Lemma nb_procnan_none : forall x y,
 nl_procnan x y=None <->isnan x=false /\isnan y=false.
Proof.
 intros. unfold nl_procnan,issnan.
 destruct(isnan x), (isnan y);cbn;
 destruct(fman x<?4194304), (fman y<?4194304);cbn;intuition congruence.
Qed.
Lemma nb_procnan_some : forall x y r,nb_range x ->nb_range y ->
 nl_procnan x y=Some r ->nb_range r /\isnan r=true.
Proof.
 intros x y r Hx Hy H. unfold nl_procnan in H.
 destruct(issnan x)eqn:Hs.
 - inversion H;subst r. split.
   + apply quiet_range;exact Hx.
   + apply isnan_quiet;[exact Hx|unfold issnan in Hs;apply andb_true_iff in Hs;tauto].
 - destruct(issnan y)eqn:Ht.
   + inversion H;subst r. split.
     * apply quiet_range;exact Hy.
     * apply isnan_quiet;[exact Hy|unfold issnan in Ht;apply andb_true_iff in Ht;tauto].
   + destruct(isnan x)eqn:Hnx.
     * inversion H;subst r;auto.
     * destruct(isnan y)eqn:Hny;[inversion H;subst r;auto|discriminate].
Qed.
Lemma nb_fbin_range : forall f x y,nb_range x ->nb_range y ->nb_range(nl_fbin f x y).
Proof.
 intros f x y Hx Hy. unfold nl_fbin. destruct(nl_procnan x y)eqn:Hn.
 - exact(proj1(nb_procnan_some x y z Hx Hy Hn)).
 - destruct(isnan(bits32(f(of32 x)(of32 y)))).
   + unfold nb_range,DEFNAN;lia.
   + apply bits32_range.
Qed.
Lemma nb_fbin_nan : forall f x y,nb_range x ->nb_range y ->
 (isnan x=true \/isnan y=true) ->isnan(nl_fbin f x y)=true.
Proof.
 intros f x y Hx Hy Hnan. unfold nl_fbin. destruct(nl_procnan x y)eqn:Hn.
 - exact(proj2(nb_procnan_some x y z Hx Hy Hn)).
 - apply nb_procnan_none in Hn. destruct Hnan;intuition congruence.
Qed.
Lemma nb_fbin_comm : forall f,(forall x y,f x y=f y x)->forall x y,
 nb_range x ->nb_range y ->nb_class(nl_fbin f x y)(nl_fbin f y x).
Proof.
 intros f Hcomm x y Hx Hy.
 destruct(isnan x)eqn:Hnx;destruct(isnan y)eqn:Hny;
 try solve[right;split;apply nb_fbin_nan;auto].
 left. unfold nl_fbin.
 assert(Hnone:nl_procnan x y=None)by(apply nb_procnan_none;auto).
 assert(Hnone':nl_procnan y x=None)by(apply nb_procnan_none;auto).
 rewrite Hnone,Hnone',Hcomm. reflexivity.
Qed.
Lemma nb_fbin_congr : forall f x x' y y',
 nb_range x ->nb_range x' ->nb_range y ->nb_range y' ->
 nb_class x x' ->nb_class y y' ->
 nb_class(nl_fbin f x y)(nl_fbin f x' y').
Proof.
 intros f x x' y y' Hx Hx' Hy Hy' Hxx Hyy.
 destruct Hxx as[->|[Hnx Hnx']];destruct Hyy as[->|[Hny Hny']];
 [left;reflexivity|right;split;apply nb_fbin_nan;auto
 |right;split;apply nb_fbin_nan;auto|right;split;apply nb_fbin_nan;auto].
Qed.
Corollary nb_mul_comm : forall x y,nb_range x ->nb_range y ->nb_class(nl_fmul x y)(nl_fmul y x).
Proof. apply(nb_fbin_comm fp32_mul fp32_mul_comm). Qed.
Corollary nb_add_comm : forall x y,nb_range x ->nb_range y ->nb_class(nl_fadd x y)(nl_fadd y x).
Proof. apply(nb_fbin_comm fp32_add fp32_add_comm). Qed.
Print Assumptions nb_mul_comm.
Lemma nb_fma_nan : forall a x y,nb_range a ->nb_range x ->nb_range y ->
 (isnan a=true \/isnan x=true \/isnan y=true)->isnan(nl_fma a x y)=true.
Proof.
 intros a x y Ha Hx Hy Hnan. unfold nl_fma.
 destruct(issnan a)eqn:Hs.
 - apply isnan_quiet;[exact Ha|unfold issnan in Hs;apply andb_true_iff in Hs;tauto].
 - destruct(issnan x)eqn:Ht.
   + apply isnan_quiet;[exact Hx|unfold issnan in Ht;apply andb_true_iff in Ht;tauto].
   + destruct(issnan y)eqn:Hu.
     * apply isnan_quiet;[exact Hy|unfold issnan in Hu;apply andb_true_iff in Hu;tauto].
     * destruct(isnan a&&((isinf x&&iszero y)||(iszero x&&isinf y))).
       -- reflexivity.
       -- destruct(isnan a)eqn:Hna;[exact Hna|].
          destruct(isnan x)eqn:Hnx;[exact Hnx|].
          destruct(isnan y)eqn:Hny;[exact Hny|].
          exfalso;intuition congruence.
Qed.
Lemma nb_fma_range : forall a x y,nb_range a ->nb_range x ->nb_range y ->nb_range(nl_fma a x y).
Proof.
 intros a x y Ha Hx Hy. unfold nl_fma.
 repeat match goal with |- context[if ?b then _ else _]=>destruct b end;
 try assumption;try solve[apply quiet_range;assumption];
 try solve[unfold nb_range,DEFNAN;lia].
 all: destruct(fin_me x)as[mx ex];destruct(fin_me y)as[my ey];destruct(fin_me a)as[ma ea];apply bits32_range.
Qed.
Lemma nb_fma_swap : forall a x y,nb_range a ->nb_range x ->nb_range y ->
 nb_class(nl_fma a x y)(nl_fma a y x).
Proof.
 intros a x y Ha Hx Hy.
 destruct(isnan a)eqn:Hna;destruct(isnan x)eqn:Hnx;destruct(isnan y)eqn:Hny;
 try solve[right;split;apply nb_fma_nan;auto].
 left. unfold nl_fma.
 rewrite(issnan_nonnan a Hna),(issnan_nonnan x Hnx),(issnan_nonnan y Hny),Hna,Hnx,Hny.
 cbn[andb].
 assert(Hinvalid:((isinf x&&iszero y)||(iszero x&&isinf y))=
 ((isinf y&&iszero x)||(iszero y&&isinf x))).
 { rewrite(andb_comm(isinf y)(iszero x)),(andb_comm(iszero y)(isinf x)),orb_comm. reflexivity. }
 rewrite <-Hinvalid.
 rewrite(orb_comm(isinf y)(isinf x)),(Bool.xorb_comm(fsgn y)(fsgn x)),(orb_comm(iszero y)(iszero x)).
 destruct((isinf x&&iszero y)||(iszero x&&isinf y));[reflexivity|].
 destruct(isinf x||isinf y);[reflexivity|]. destruct(isinf a);[reflexivity|].
 destruct(fin_me x)as[mx ex];destruct(fin_me y)as[my ey];destruct(fin_me a)as[ma ea].
 rewrite(Z.mul_comm my mx),(Z.add_comm ey ex). reflexivity.
Qed.
Lemma nb_fma_congr : forall a a' x x' y y',
 nb_range a ->nb_range a' ->nb_range x ->nb_range x' ->nb_range y ->nb_range y' ->
 nb_class a a' ->nb_class x x' ->nb_class y y' ->
 nb_class(nl_fma a x y)(nl_fma a' x' y').
Proof.
 intros a a' x x' y y' Ha Ha' Hx Hx' Hy Hy' Haa Hxx Hyy.
 destruct Haa as[->|[Hna Hna']];destruct Hxx as[->|[Hnx Hnx']];destruct Hyy as[->|[Hny Hny']];
 try solve[left;reflexivity];right;split;apply nb_fma_nan;auto.
Qed.
Lemma nb_max_nan : forall x y,nb_range x ->nb_range y ->
 (isnan x=true \/isnan y=true)->isnan(nl_fmax x y)=true.
Proof.
 intros x y Hx Hy Hnan. unfold nl_fmax. destruct(nl_procnan x y)eqn:Hn.
 - exact(proj2(nb_procnan_some x y z Hx Hy Hn)).
 - apply nb_procnan_none in Hn;intuition congruence.
Qed.
Lemma nb_min_nan : forall x y,nb_range x ->nb_range y ->
 (isnan x=true \/isnan y=true)->isnan(nl_fmin x y)=true.
Proof.
 intros x y Hx Hy Hnan. unfold nl_fmin. destruct(nl_procnan x y)eqn:Hn.
 - exact(proj2(nb_procnan_some x y z Hx Hy Hn)).
 - apply nb_procnan_none in Hn;intuition congruence.
Qed.
Lemma nb_max_range : forall x y,nb_range x ->nb_range y ->nb_range(nl_fmax x y).
Proof.
 intros x y Hx Hy. unfold nl_fmax. destruct(nl_procnan x y)eqn:Hn.
 - exact(proj1(nb_procnan_some x y z Hx Hy Hn)).
 - repeat match goal with|-context[if ?b then _ else _]=>destruct b end;assumption.
Qed.
Lemma nb_min_range : forall x y,nb_range x ->nb_range y ->nb_range(nl_fmin x y).
Proof.
 intros x y Hx Hy. unfold nl_fmin. destruct(nl_procnan x y)eqn:Hn.
 - exact(proj1(nb_procnan_some x y z Hx Hy Hn)).
 - repeat match goal with|-context[if ?b then _ else _]=>destruct b end;assumption.
Qed.
Lemma nb_max_congr_left : forall x x' y,nb_range x ->nb_range x' ->nb_range y ->
 nb_class x x' ->nb_class(nl_fmax x y)(nl_fmax x' y).
Proof. intros x x' y Hx Hx' Hy[->|[Hnx Hnx']];[left;reflexivity|right;split;apply nb_max_nan;auto]. Qed.
Lemma nb_min_congr_left : forall x x' y,nb_range x ->nb_range x' ->nb_range y ->
 nb_class x x' ->nb_class(nl_fmin x y)(nl_fmin x' y).
Proof. intros x x' y Hx Hx' Hy[->|[Hnx Hnx']];[left;reflexivity|right;split;apply nb_min_nan;auto]. Qed.
Print Assumptions nb_fma_congr.
Print Assumptions nb_fma_swap.
Lemma nb_selected_fma : forall a x y r,nb_range a ->nb_range x ->nb_range y ->
 (r=nl_fma a x y \/r=nl_fma a y x)->nb_range r /\nb_class r(nl_fma a x y).
Proof.
 intros a x y r Ha Hx Hy[Hr|Hr];subst r;split;
 try solve[apply nb_fma_range;assumption];try apply nb_class_refl.
 apply nb_fma_swap;assumption.
Qed.
Lemma nb_selected_mul : forall x y r,nb_range x ->nb_range y ->
 (r=nl_fmul x y \/r=nl_fmul y x)->nb_range r /\nb_class r(nl_fmul x y).
Proof.
 intros x y r Hx Hy[Hr|Hr];subst r;split;
 try solve[apply nb_fbin_range;assumption];try apply nb_class_refl.
 apply nb_mul_comm;assumption.
Qed.
Lemma nb_selected_add : forall x y r,nb_range x ->nb_range y ->
 (r=nl_fadd x y \/r=nl_fadd y x)->nb_range r /\nb_class r(nl_fadd x y).
Proof.
 intros x y r Hx Hy[Hr|Hr];subst r;split;
 try solve[apply nb_fbin_range;assumption];try apply nb_class_refl.
 apply nb_add_comm;assumption.
Qed.
