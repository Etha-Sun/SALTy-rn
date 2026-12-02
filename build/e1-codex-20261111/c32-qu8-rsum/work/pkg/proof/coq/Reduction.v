From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Local Open Scope list_scope.
Definition rs_sum (L : list Z) : Z := fold_right Z.add 0 L.
Definition rs_pref (L : list Z) (n : Z) : Z := rs_sum (firstn (Z.to_nat n) L).
Definition rs_mod (x : Z) : Z := x mod 4294967296.
Definition rs_bound (k : Z) (L : list Z) : Prop := Forall (fun x => 0 <= x <= k) L.
Definition rs_win (i n : Z) (L : list Z) : list Z := firstn (Z.to_nat n) (skipn (Z.to_nat i) L).
Definition rs_mask : list Z := repeat 1 16 ++ repeat 0 16.
Definition UndefStructPreduint32x4_t (p : Z) : Assertion := UIntArray.undef_full &(p # "uint32x4_t" ->ₛ "s") 4.
Definition UndefStructPreduint16x8_t (p : Z) : Assertion := UShortArray.undef_full &(p # "uint16x8_t" ->ₛ "s") 8.
Definition UndefStructPreduint8x16_t (p : Z) : Assertion := UCharArray.undef_full &(p # "uint8x16_t" ->ₛ "s") 16.
Lemma rs_mod_add_l : forall x y, rs_mod(rs_mod x+y)=rs_mod(x+y).
Proof. intros; unfold rs_mod; apply Z.add_mod_idemp_l;lia. Qed.
Lemma rs_mod_add_r : forall x y, rs_mod(x+rs_mod y)=rs_mod(x+y).
Proof. intros; unfold rs_mod; apply Z.add_mod_idemp_r;lia. Qed.
Lemma rs_mod_range : forall x, 0<=rs_mod x<4294967296.
Proof. intros;unfold rs_mod;apply Z.mod_pos_bound;lia. Qed.
Print Assumptions rs_mod_add_l.
Print Assumptions rs_mod_add_r.
Print Assumptions rs_mod_range.

Lemma rs_sum_app : forall X Y, rs_sum(X++Y)=rs_sum X+rs_sum Y.
Proof. intros X Y;unfold rs_sum;induction X;cbn;lia. Qed.
Lemma rs_firstn_plus : forall (A : list Z) n m,
 firstn (n+m) A=firstn n A++firstn m (skipn n A).
Proof.
 intros A n;revert A;induction n;intros [|x A] m;cbn;rewrite ?firstn_nil;auto.
 f_equal;apply IHn.
Qed.
Lemma rs_prefix_window : forall A i n, 0<=i -> 0<=n ->
 rs_pref A (i+n)=rs_pref A i+rs_sum(rs_win i n A).
Proof.
 intros;unfold rs_pref,rs_win;rewrite Z2Nat.inj_add by lia.
 rewrite rs_firstn_plus,rs_sum_app;reflexivity.
Qed.
Lemma rs_prefix_zero : forall A, rs_pref A 0=0.
Proof. reflexivity. Qed.
Lemma rs_sum_mod : forall L, rs_mod(rs_sum(map rs_mod L))=rs_mod(rs_sum L).
Proof.
 intros L;induction L as [|x L IH];[reflexivity|].
 change (rs_mod(rs_mod x+rs_sum(map rs_mod L))=rs_mod(x+rs_sum L)).
 rewrite rs_mod_add_l.
 rewrite <- (rs_mod_add_r x (rs_sum(map rs_mod L))).
 rewrite IH;apply rs_mod_add_r.
Qed.
Lemma rs_rem2048 : forall n b, 0<=b<2048 -> (n-b) mod 2048=0 -> n mod 2048=b.
Proof.
 intros n b Hb Hmod.
 pose proof (Z.div_mod (n-b) 2048 ltac:(lia)) as E.
 replace n with (b+((n-b)/2048)*2048) by nia.
 rewrite Z.mod_add by lia;apply Z.mod_small;assumption.
Qed.
Lemma rs_bound_firstn : forall k L n, rs_bound k L -> rs_bound k (firstn n L).
Proof.
 intros k L n H;revert n;unfold rs_bound in *;induction H;intros [|n];cbn;constructor;auto.
Qed.
Lemma rs_bound_skipn : forall k L n, rs_bound k L -> rs_bound k (skipn n L).
Proof.
 intros k L n H;revert n;unfold rs_bound in *;induction H;intros [|n];cbn;auto;constructor;auto.
Qed.
Lemma rs_bound_win : forall k L i n, rs_bound k L -> rs_bound k (rs_win i n L).
Proof. intros;unfold rs_win;apply rs_bound_firstn,rs_bound_skipn;assumption. Qed.
Lemma rs_bound_nth : forall k L i, rs_bound k L -> 0<=i<Zlength L -> 0<=Znth i L 0<=k.
Proof.
 intros k L i H Hi;unfold rs_bound in H;apply Forall_forall with (x:=Znth i L 0) in H;[exact H|].
 unfold Znth;apply nth_In;rewrite Zlength_correct in Hi;lia.
Qed.
Lemma rs_win_length : forall L i n, 0<=i -> 0<=n -> i+n<=Zlength L -> Zlength(rs_win i n L)=n.
Proof.
 intros L i n Hi Hn HL;unfold rs_win;rewrite Zlength_correct,firstn_length,skipn_length.
 rewrite Nat.min_l by (rewrite Zlength_correct in HL;lia).
 rewrite Z2Nat.id by lia;reflexivity.
Qed.
Lemma rs_win_sublist : forall L i n, 0<=i -> 0<=n -> rs_win i n L=sublist i (i+n) L.
Proof.
 intros;unfold rs_win,sublist;rewrite Z2Nat.inj_add by lia;apply firstn_skipn_comm.
Qed.
Lemma rs_list_ext : forall (X Y : list Z), Zlength X=Zlength Y ->
 (forall j,0<=j<Zlength X -> Znth j X 0=Znth j Y 0) -> X=Y.
Proof.
 intros X Y HL HN;apply (nth_ext _ _ 0 0).
 - rewrite !Zlength_correct in HL;lia.
 - intros n Hn;specialize (HN (Z.of_nat n)). unfold Znth in HN;rewrite Nat2Z.id in HN;apply HN;rewrite Zlength_correct;lia.
Qed.
Lemma rs_win_short : forall A i n m, 0<=n<=m ->
 firstn (Z.to_nat n) (rs_win i m A)=rs_win i n A.
Proof.
 intros;unfold rs_win;rewrite firstn_firstn;rewrite Nat.min_l by lia;reflexivity.
Qed.
Lemma rs_quot16_step : forall x, 0<=x -> (x+16) ÷ 16 = x ÷ 16+1.
Proof.
 intros x Hx;rewrite !Z.quot_div_nonneg by lia.
 replace (x+16) with (x+1*16) by ring;rewrite Z.div_add by lia;lia.
Qed.
Lemma rs_crem2048 : forall n b,
 0<=b<2048 -> 0<=n-b -> Z.rem (n-b) 2048=0 -> Z.rem n 2048=b.
Proof.
 intros n b Hb Hnb Hr;rewrite Z.rem_mod_nonneg in * by lia.
 apply rs_rem2048;assumption.
Qed.
Lemma rs_crem2048_le : forall n, 0<=n -> 0<=Z.rem n 2048<=n.
Proof.
 intros n Hn;pose proof (Z.quot_rem n 2048 ltac:(lia)).
 pose proof (Z.rem_bound_pos n 2048 Hn ltac:(lia)).
 pose proof (Z.quot_pos n 2048 Hn ltac:(lia));nia.
Qed.
Lemma rs_mod_replace_left : forall a b c, rs_mod a=rs_mod b -> rs_mod(a+c)=rs_mod(b+c).
Proof. intros;rewrite <- (rs_mod_add_l a c), <- (rs_mod_add_l b c), H;reflexivity. Qed.
Lemma rs_crem_add : forall x d, 0<=x -> 0<d -> Z.rem(x+d)d=Z.rem x d.
Proof.
 intros;rewrite !Z.rem_mod_nonneg by lia;replace (x+d) with (x+1*d) by ring;apply Z.mod_add;lia.
Qed.
Lemma rs_crem16_positive : forall x, 0<x -> Z.rem x 16=0 -> 16<=x.
Proof. intros x Hx Hr;destruct (Z_lt_ge_dec x 16);[rewrite Z.rem_small in Hr by lia;lia|lia]. Qed.
Lemma rs_quot16_range : forall x, 0<=x<2048 -> 0<=x ÷ 16<128.
Proof.
 intros x Hx;pose proof (Z.quot_rem x 16 ltac:(lia));pose proof (Z.quot_pos x 16 ltac:(lia) ltac:(lia));
 pose proof (Z.rem_bound_pos x 16 ltac:(lia) ltac:(lia));nia.
Qed.
