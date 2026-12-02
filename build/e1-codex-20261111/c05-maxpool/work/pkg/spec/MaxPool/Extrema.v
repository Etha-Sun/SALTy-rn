(* Exact lane agreement on the non-NaN branch. This is a case lemma, not
   an input exclusion; the NaN correction branch remains part of the target. *)
From Coq Require Import ZArith Lia Bool.
From MaxPool Require Import Model FloatOrder.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Module NL := NeonLib.NeonLib.
Module RM := RvvModel.

Lemma mp_nl_isnan_rvv : forall x,
  0<=x<4294967296 -> NL.isnan x=RM.isnan32 x.
Proof.
  intros x Hx.
  destruct (fo_decomp x Hx) as (s & ex & mx & Hs & He & Hm & ->).
  unfold NL.isnan,NL.fexp,NL.fman,RM.isnan32.
  rewrite (fo_ex s ex mx Hs He Hm), (fo_mx s ex mx Hs He Hm),
    (fo_u31_eq s ex mx Hs He Hm).
  destruct (ex=?255) eqn:Ee; destruct (mx=?0) eqn:Em;
    cbn; apply Z.eqb_eq in Ee || apply Z.eqb_neq in Ee;
    apply Z.eqb_eq in Em || apply Z.eqb_neq in Em;
    destruct (Z.ltb_spec 2139095040 (ex*8388608+mx)); try reflexivity; lia.
Qed.

Lemma mp_u31_formula : forall x, 0<=x<4294967296 ->
  x mod 2147483648=if 2147483648<=?x then x-2147483648 else x.
Proof.
  intros x Hx. destruct (Z.leb_spec 2147483648 x).
  - symmetry; apply Z.mod_unique_pos with (q:=1); lia.
  - apply Z.mod_small; lia.
Qed.

Lemma mp_nl_key_formula : forall x, 0<=x<4294967296 ->
  NL.fkey x=if 2147483648<=?x then 2147483648-x else x.
Proof.
  intros x Hx; unfold NL.fkey,NL.fsgn; rewrite mp_u31_formula by assumption.
  destruct (2147483648<=?x); lia.
Qed.

Lemma mp_nl_key_is_sv : forall x, 0<=x<4294967296 -> NL.fkey x=fo_sv x.
Proof.
  intros x Hx; unfold NL.fkey,NL.fsgn,fo_sv,fo_sg,fo_u31.
  destruct (Z.leb_spec 2147483648 x); [reflexivity|].
  symmetry; apply Z.mod_small; lia.
Qed.

Lemma mp_nl_key_injective_nonzero : forall a b,
  0<=a<4294967296 -> 0<=b<4294967296 ->
  NL.fkey a=NL.fkey b -> NL.fkey a<>0 -> a=b.
Proof.
  intros a b Ha Hb E Hnz.
  rewrite (mp_nl_key_formula a Ha), (mp_nl_key_formula b Hb) in E.
  rewrite (mp_nl_key_formula a Ha) in Hnz.
  destruct (Z.leb_spec 2147483648 a); destruct (Z.leb_spec 2147483648 b); lia.
Qed.

Lemma mp_rvv_sign_nl : forall a, 0<=a<4294967296 -> RM.sign32 a=NL.fsgn a.
Proof. intros a Ha; unfold RM.sign32,NL.fsgn; rewrite Z.mod_small by assumption; reflexivity. Qed.

Lemma mp_nl_procnan_none : forall a b,
  NL.isnan a=false -> NL.isnan b=false -> NL.nl_procnan a b=None.
Proof.
  intros a b Ha Hb; unfold NL.nl_procnan,NL.issnan.
  rewrite Ha,Hb; reflexivity.
Qed.

Lemma mp_extreme_max_non_nan : forall a b,
  0<=a<4294967296 -> 0<=b<4294967296 ->
  NL.isnan a=false -> NL.isnan b=false -> NL.nl_fmax a b=RM.rv_fmax a b.
Proof.
  intros a b Ha Hb Na Nb.
  assert (Ra:RM.isnan32 a=false) by (rewrite <-mp_nl_isnan_rvv by assumption; exact Na).
  assert (Rb:RM.isnan32 b=false) by (rewrite <-mp_nl_isnan_rvv by assumption; exact Nb).
  unfold NL.nl_fmax,RM.rv_fmax.
  rewrite (mp_nl_procnan_none a b Na Nb),Ra,Rb,
    (fo_bcmp_bits a b Ha Hb Ra Rb), (mp_rvv_sign_nl a Ha).
  rewrite <-(mp_nl_key_is_sv a Ha), <-(mp_nl_key_is_sv b Hb).
  destruct (Z.compare_spec (NL.fkey a) (NL.fkey b)) as [E|E|E].
  - assert (Lab:(NL.fkey a <? NL.fkey b)=false) by (apply Z.ltb_ge; lia).
    assert (Lba:(NL.fkey b <? NL.fkey a)=false) by (apply Z.ltb_ge; lia).
    rewrite Lab,Lba. destruct (NL.fkey a=?0) eqn:Ez; [reflexivity|].
    apply Z.eqb_neq in Ez. assert (a=b) by (apply mp_nl_key_injective_nonzero; assumption).
    subst b; destruct (NL.fsgn a); reflexivity.
  - assert (Lab:(NL.fkey a <? NL.fkey b)=true) by (apply Z.ltb_lt; assumption).
    rewrite Lab; reflexivity.
  - assert (Lab:(NL.fkey a <? NL.fkey b)=false) by (apply Z.ltb_ge; lia).
    assert (Lba:(NL.fkey b <? NL.fkey a)=true) by (apply Z.ltb_lt; assumption).
    rewrite Lab,Lba; reflexivity.
Qed.

Lemma mp_extreme_min_non_nan : forall a b,
  0<=a<4294967296 -> 0<=b<4294967296 ->
  NL.isnan a=false -> NL.isnan b=false -> NL.nl_fmin a b=RM.rv_fmin a b.
Proof.
  intros a b Ha Hb Na Nb.
  assert (Ra:RM.isnan32 a=false) by (rewrite <-mp_nl_isnan_rvv by assumption; exact Na).
  assert (Rb:RM.isnan32 b=false) by (rewrite <-mp_nl_isnan_rvv by assumption; exact Nb).
  unfold NL.nl_fmin,RM.rv_fmin.
  rewrite (mp_nl_procnan_none a b Na Nb),Ra,Rb,
    (fo_bcmp_bits a b Ha Hb Ra Rb), (mp_rvv_sign_nl a Ha).
  rewrite <-(mp_nl_key_is_sv a Ha), <-(mp_nl_key_is_sv b Hb).
  destruct (Z.compare_spec (NL.fkey a) (NL.fkey b)) as [E|E|E].
  - assert (Lab:(NL.fkey a <? NL.fkey b)=false) by (apply Z.ltb_ge; lia).
    assert (Lba:(NL.fkey b <? NL.fkey a)=false) by (apply Z.ltb_ge; lia).
    rewrite Lab,Lba. destruct (NL.fkey a=?0) eqn:Ez; [reflexivity|].
    apply Z.eqb_neq in Ez. assert (a=b) by (apply mp_nl_key_injective_nonzero; assumption).
    subst b; destruct (NL.fsgn a); reflexivity.
  - assert (Lab:(NL.fkey a <? NL.fkey b)=true) by (apply Z.ltb_lt; assumption).
    rewrite Lab; reflexivity.
  - assert (Lab:(NL.fkey a <? NL.fkey b)=false) by (apply Z.ltb_ge; lia).
    assert (Lba:(NL.fkey b <? NL.fkey a)=true) by (apply Z.ltb_lt; assumption).
    rewrite Lab,Lba; reflexivity.
Qed.

(* A strict rank distinguishes -0 and +0, unlike the comparison value fo_sv.
   On every non-NaN lane it realizes the exact FMAX/FMIN tie convention. *)
Definition mp_rank (x:Z) : Z :=
  if 2147483648<=?x then 4294967295-x else x+2147483648.
Definition mp_num_max (a b:Z) : Z := if mp_rank a <? mp_rank b then b else a.
Definition mp_num_min (a b:Z) : Z := if mp_rank a <? mp_rank b then a else b.

Lemma mp_rank_injective : forall a b,
  0<=a<4294967296 -> 0<=b<4294967296 -> mp_rank a=mp_rank b -> a=b.
Proof.
  intros a b Ha Hb E; unfold mp_rank in E.
  destruct (Z.leb_spec 2147483648 a); destruct (Z.leb_spec 2147483648 b); lia.
Qed.

Ltac mp_order_cases := repeat match goal with
  | |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec x y)
  | |- context [Z.eqb ?x ?y] => destruct (Z.eqb_spec x y)
  end.

Lemma mp_nl_max_rank : forall a b,
  0<=a<4294967296 -> 0<=b<4294967296 ->
  NL.isnan a=false -> NL.isnan b=false -> NL.nl_fmax a b=mp_num_max a b.
Proof.
  intros a b Ha Hb Na Nb; unfold NL.nl_fmax.
  rewrite (mp_nl_procnan_none a b Na Nb).
  unfold mp_num_max,mp_rank,NL.fsgn.
  rewrite !(mp_nl_key_formula a Ha), !(mp_nl_key_formula b Hb).
  destruct (Z.leb_spec 2147483648 a); destruct (Z.leb_spec 2147483648 b);
    mp_order_cases; try reflexivity; lia.
Qed.

Lemma mp_nl_min_rank : forall a b,
  0<=a<4294967296 -> 0<=b<4294967296 ->
  NL.isnan a=false -> NL.isnan b=false -> NL.nl_fmin a b=mp_num_min a b.
Proof.
  intros a b Ha Hb Na Nb; unfold NL.nl_fmin.
  rewrite (mp_nl_procnan_none a b Na Nb).
  unfold mp_num_min,mp_rank,NL.fsgn.
  rewrite !(mp_nl_key_formula a Ha), !(mp_nl_key_formula b Hb).
  destruct (Z.leb_spec 2147483648 a); destruct (Z.leb_spec 2147483648 b);
    mp_order_cases; try reflexivity; lia.
Qed.

Lemma mp_rvv_max_rank : forall a b,
  0<=a<4294967296 -> 0<=b<4294967296 ->
  NL.isnan a=false -> NL.isnan b=false -> RM.rv_fmax a b=mp_num_max a b.
Proof.
  intros a b Ha Hb Na Nb; rewrite <-(mp_extreme_max_non_nan a b Ha Hb Na Nb).
  apply mp_nl_max_rank; assumption.
Qed.

Lemma mp_rvv_min_rank : forall a b,
  0<=a<4294967296 -> 0<=b<4294967296 ->
  NL.isnan a=false -> NL.isnan b=false -> RM.rv_fmin a b=mp_num_min a b.
Proof.
  intros a b Ha Hb Na Nb; rewrite <-(mp_extreme_min_non_nan a b Ha Hb Na Nb).
  apply mp_nl_min_rank; assumption.
Qed.

Lemma mp_num_max_range : forall a b,
  0<=a<4294967296 -> 0<=b<4294967296 -> 0<=mp_num_max a b<4294967296.
Proof. intros; unfold mp_num_max; destruct (mp_rank a <? mp_rank b); assumption. Qed.

Lemma mp_num_min_range : forall a b,
  0<=a<4294967296 -> 0<=b<4294967296 -> 0<=mp_num_min a b<4294967296.
Proof. intros; unfold mp_num_min; destruct (mp_rank a <? mp_rank b); assumption. Qed.

Lemma mp_num_max_rank_value : forall a b,
  mp_rank (mp_num_max a b)=Z.max (mp_rank a) (mp_rank b).
Proof.
  intros; unfold mp_num_max; destruct (Z.ltb_spec (mp_rank a) (mp_rank b));
    [rewrite Z.max_r|rewrite Z.max_l]; lia.
Qed.

Lemma mp_num_min_rank_value : forall a b,
  mp_rank (mp_num_min a b)=Z.min (mp_rank a) (mp_rank b).
Proof.
  intros; unfold mp_num_min; destruct (Z.ltb_spec (mp_rank a) (mp_rank b));
    [rewrite Z.min_l|rewrite Z.min_r]; lia.
Qed.

Lemma mp_num_max_comm : forall a b,
  0<=a<4294967296 -> 0<=b<4294967296 -> mp_num_max a b=mp_num_max b a.
Proof.
  intros a b Ha Hb; apply mp_rank_injective;
    try (apply mp_num_max_range; assumption).
  rewrite !mp_num_max_rank_value,Z.max_comm; reflexivity.
Qed.

Lemma mp_num_max_assoc : forall a b c,
  0<=a<4294967296 -> 0<=b<4294967296 -> 0<=c<4294967296 ->
  mp_num_max (mp_num_max a b) c=mp_num_max a (mp_num_max b c).
Proof.
  intros a b c Ha Hb Hc; apply mp_rank_injective;
    try (repeat apply mp_num_max_range; assumption).
  rewrite !mp_num_max_rank_value,Z.max_assoc; reflexivity.
Qed.

Lemma mp_num_max_idem : forall a, mp_num_max a a=a.
Proof. intros; unfold mp_num_max; rewrite Z.ltb_irrefl; reflexivity. Qed.
