(* Reuses only the two generic quiet-mask lemmas from historical NanFacts.
   The operational NaN bridge below targets the pinned unified NEON model. *)
From Coq Require Import ZArith Bool Lia.
From MaxPool Require Import Model Extrema RestoreRange.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Lemma mp_land_quiet_cases : forall u:Z,
 Z.land u 4194304=0 \/ Z.land u 4194304=4194304.
Proof.
 intro u. change 4194304 with (2^22).
 destruct(Z.testbit u 22)eqn:Hbit.
 - right. apply Z.bits_inj. intro i.
   rewrite Z.land_spec, !Z.pow2_bits_eqb by lia.
   destruct(Z.eqb_spec 22 i)as[Heq|Hneq].
   + subst i. rewrite Hbit. reflexivity.
   + now rewrite andb_false_r.
 - left. apply Z.bits_inj. intro i.
   rewrite Z.land_spec,Z.pow2_bits_eqb by lia.
   rewrite Z.bits_0.
   destruct(Z.eqb_spec 22 i)as[Heq|Hneq].
   + subst i. rewrite Hbit. reflexivity.
   + now rewrite andb_false_r.
Qed.

Lemma mp_lor_quiet_present : forall u:Z,
 Z.land u 4194304<>0 -> Z.lor u 4194304=u.
Proof.
 intros u Hnonzero.
 assert(Hmask:Z.land u 4194304=4194304).
 { destruct(mp_land_quiet_cases u);congruence. }
 apply Z.bits_inj. intro i. rewrite Z.lor_spec.
 pose proof(f_equal(fun z=>Z.testbit z i)Hmask)as Hbit.
 change (Z.testbit (Z.land u 4194304) i=Z.testbit 4194304 i) in Hbit.
 rewrite Z.land_spec in Hbit.
 destruct(Z.testbit u i), (Z.testbit 4194304 i);simpl in *;congruence.
Qed.


Lemma mp_land_quiet_bit : forall a,
  Z.land a 4194304=if Z.testbit a 22 then 4194304 else 0.
Proof.
  intro a; change 4194304 with (2^22).
  destruct (Z.testbit a 22) eqn:Hbit; apply Z.bits_inj; intro i.
  - rewrite Z.land_spec,!Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec 22 i); [subst i;rewrite Hbit;reflexivity|].
    apply andb_false_r.
  - rewrite Z.land_spec,Z.pow2_bits_eqb,Z.bits_0 by lia.
    destruct (Z.eqb_spec 22 i); [subst i;rewrite Hbit;reflexivity|].
    apply andb_false_r.
Qed.

Lemma mp_quiet_clear_fman : forall a,
  mp_quiet_clear a=(NeonLib.NeonLib.fman a <? 4194304).
Proof.
  intro a; pose proof (Z.mod_pos_bound a 8388608 ltac:(lia)) as Hm.
  assert (Hbit:Z.testbit a 22=negb(NeonLib.NeonLib.fman a <? 4194304)).
  { unfold NeonLib.NeonLib.fman.
    rewrite <-(Z.mod_pow2_bits_low a 23 22 ltac:(lia)).
    rewrite Z.testbit_eqb by lia.
    change ((((a mod 8388608)/4194304) mod 2 =? 1)=negb(a mod 8388608 <? 4194304)).
    destruct (Z.ltb_spec (a mod 8388608) 4194304).
    - rewrite Z.div_small by lia; reflexivity.
    - assert (Hq:(a mod 8388608)/4194304=1).
      { symmetry; apply Z.div_unique_pos with (r:=a mod 8388608-4194304); lia. }
      rewrite Hq; reflexivity. }
  unfold mp_quiet_clear; rewrite mp_land_quiet_bit,Hbit.
  destruct (NeonLib.NeonLib.fman a <? 4194304); reflexivity.
Qed.

Lemma mp_quiet_bits_nl : forall a, mp_quiet_bits a=NeonLib.NeonLib.quiet a.
Proof.
  intro a; unfold NeonLib.NeonLib.quiet; rewrite <-mp_quiet_clear_fman.
  destruct (mp_quiet_clear a) eqn:Hq; unfold mp_quiet_clear in Hq;
    unfold mp_quiet_bits.
  - apply Z.eqb_eq in Hq; rewrite <-Z.lxor_lor by exact Hq.
    symmetry; apply Z.add_nocarry_lxor; exact Hq.
  - apply Z.eqb_neq in Hq; apply mp_lor_quiet_present; exact Hq.
Qed.

Lemma mp_nan_bits_nl : forall a, 0<=a<4294967296 ->
  mp_nan_bits a=NeonLib.NeonLib.isnan a.
Proof.
  intros a Ha; rewrite mp_nl_isnan_rvv by assumption.
  unfold mp_nan_bits,mp_abs_bits,RvvModel.isnan32.
  replace 2147483647 with (Z.ones 31) by reflexivity.
  rewrite Z.land_ones by lia; reflexivity.
Qed.

Lemma mp_snan_bits_nl : forall a, 0<=a<4294967296 ->
  mp_snan_bits a=NeonLib.NeonLib.issnan a.
Proof.
  intros a Ha; unfold mp_snan_bits,NeonLib.NeonLib.issnan.
  rewrite mp_nan_bits_nl by assumption; rewrite mp_quiet_clear_fman; reflexivity.
Qed.

Lemma mp_restore_procnan : forall a b,
  0<=a<4294967296 -> 0<=b<4294967296 ->
  mp_restore_bits a b 0=
    match NeonLib.NeonLib.nl_procnan a b with Some r=>r | None=>0 end.
Proof.
  intros a b Ha Hb; unfold mp_restore_bits,mp_merge_bits.
  rewrite (mp_snan_bits_nl a Ha),(mp_snan_bits_nl b Hb),
    (mp_nan_bits_nl a Ha),(mp_nan_bits_nl b Hb).
  rewrite !(mp_quiet_bits_nl a),!(mp_quiet_bits_nl b).
  unfold NeonLib.NeonLib.nl_procnan,NeonLib.NeonLib.issnan,NeonLib.NeonLib.quiet.
  destruct (NeonLib.NeonLib.isnan a);destruct (NeonLib.NeonLib.isnan b);
    destruct (NeonLib.NeonLib.fman a <? 4194304);
    destruct (NeonLib.NeonLib.fman b <? 4194304);reflexivity.
Qed.

Lemma mp_nl_quiet_range : forall a, 0<=a<4294967296 ->
  0<=NeonLib.NeonLib.quiet a<4294967296.
Proof.
  intros a Ha; rewrite <-mp_quiet_bits_nl; unfold mp_quiet_bits.
  pose proof (mp_scalar_quiet_range a ltac:(lia)); lia.
Qed.

Lemma mp_nl_quiet_nan : forall a, 0<=a<4294967296 ->
  NeonLib.NeonLib.isnan a=true ->
  NeonLib.NeonLib.isnan (NeonLib.NeonLib.quiet a)=true.
Proof.
  intros a Ha Na.
  destruct (FloatOrder.fo_decomp a Ha) as (s & ex & mx & Hs & He & Hm & E).
  subst a.
  rewrite mp_nl_isnan_rvv in Na by lia; unfold RvvModel.isnan32 in Na.
  rewrite FloatOrder.fo_u31_eq in Na by assumption; apply Z.ltb_lt in Na.
  assert (Hex:ex=255) by lia; subst ex.
  unfold NeonLib.NeonLib.quiet,NeonLib.NeonLib.fman.
  rewrite FloatOrder.fo_mx by assumption.
  destruct (Z.ltb_spec mx 4194304).
  - replace (s*2147483648+255*8388608+mx+4194304) with
      (s*2147483648+255*8388608+(mx+4194304)) by lia.
    rewrite mp_nl_isnan_rvv by lia; unfold RvvModel.isnan32.
    rewrite FloatOrder.fo_u31_eq by lia; apply Z.ltb_lt; lia.
  - rewrite mp_nl_isnan_rvv by lia; unfold RvvModel.isnan32.
    rewrite FloatOrder.fo_u31_eq by lia; apply Z.ltb_lt; lia.
Qed.

Lemma mp_procnan_range : forall a b r,
  0<=a<4294967296 -> 0<=b<4294967296 ->
  NeonLib.NeonLib.nl_procnan a b=Some r -> 0<=r<4294967296.
Proof.
  intros a b r Ha Hb H; unfold NeonLib.NeonLib.nl_procnan in H.
  destruct (NeonLib.NeonLib.issnan a); [inversion H;subst;apply mp_nl_quiet_range;assumption|].
  destruct (NeonLib.NeonLib.issnan b); [inversion H;subst;apply mp_nl_quiet_range;assumption|].
  destruct (NeonLib.NeonLib.isnan a); [inversion H;subst;assumption|].
  destruct (NeonLib.NeonLib.isnan b); [inversion H;subst;assumption|discriminate].
Qed.

Lemma mp_procnan_is_nan : forall a b r,
  0<=a<4294967296 -> 0<=b<4294967296 ->
  NeonLib.NeonLib.nl_procnan a b=Some r -> NeonLib.NeonLib.isnan r=true.
Proof.
  intros a b r Ha Hb H; unfold NeonLib.NeonLib.nl_procnan in H.
  destruct (NeonLib.NeonLib.issnan a) eqn:Sa.
  - inversion H;subst; apply mp_nl_quiet_nan; [assumption|].
    unfold NeonLib.NeonLib.issnan in Sa; apply andb_true_iff in Sa; tauto.
  - destruct (NeonLib.NeonLib.issnan b) eqn:Sb.
    + inversion H;subst;apply mp_nl_quiet_nan; [assumption|].
      unfold NeonLib.NeonLib.issnan in Sb; apply andb_true_iff in Sb; tauto.
    + destruct (NeonLib.NeonLib.isnan a) eqn:Na; [inversion H;subst;exact Na|].
      destruct (NeonLib.NeonLib.isnan b) eqn:Nb; [inversion H;subst;exact Nb|discriminate].
Qed.

Definition mp_nl_op (minimum:bool) : Z->Z->Z :=
  if minimum then NeonLib.NeonLib.nl_fmin else NeonLib.NeonLib.nl_fmax.
Definition mp_nan_project (a:Z) : Z := if NeonLib.NeonLib.isnan a then a else 0.

Lemma mp_nl_op_range : forall minimum a b,
  0<=a<4294967296 -> 0<=b<4294967296 -> 0<=mp_nl_op minimum a b<4294967296.
Proof.
  intros minimum a b Ha Hb; unfold mp_nl_op; destruct minimum;
    unfold NeonLib.NeonLib.nl_fmin,NeonLib.NeonLib.nl_fmax;
    destruct (NeonLib.NeonLib.nl_procnan a b) eqn:Hproc.
  all: try (exact (mp_procnan_range a b _ Ha Hb Hproc)).
  all: repeat match goal with |- context [if ?test then _ else _] => destruct test end; assumption.
Qed.

Lemma mp_nl_op_select : forall minimum a b,
  NeonLib.NeonLib.nl_procnan a b=None -> mp_nl_op minimum a b=a \/ mp_nl_op minimum a b=b.
Proof.
  intros minimum a b H; unfold mp_nl_op; destruct minimum;
    unfold NeonLib.NeonLib.nl_fmin,NeonLib.NeonLib.nl_fmax; rewrite H.
  all: repeat match goal with |- context [if ?test then _ else _] => destruct test end; tauto.
Qed.

Lemma mp_procnan_none_inputs : forall a b,
  NeonLib.NeonLib.nl_procnan a b=None ->
  NeonLib.NeonLib.isnan a=false /\ NeonLib.NeonLib.isnan b=false.
Proof.
  intros a b H; unfold NeonLib.NeonLib.nl_procnan in H.
  destruct (NeonLib.NeonLib.issnan a); [discriminate|].
  destruct (NeonLib.NeonLib.issnan b); [discriminate|].
  destruct (NeonLib.NeonLib.isnan a) eqn:Na; [discriminate|].
  destruct (NeonLib.NeonLib.isnan b) eqn:Nb; [discriminate|tauto].
Qed.

Lemma mp_nan_project_op : forall minimum a b,
  0<=a<4294967296 -> 0<=b<4294967296 ->
  mp_nan_project (mp_nl_op minimum a b)=
    match NeonLib.NeonLib.nl_procnan a b with Some r=>r | None=>0 end.
Proof.
  intros minimum a b Ha Hb; destruct (NeonLib.NeonLib.nl_procnan a b) eqn:Hproc.
  - assert (Hr:mp_nl_op minimum a b=z).
    { unfold mp_nl_op;destruct minimum;unfold NeonLib.NeonLib.nl_fmin,NeonLib.NeonLib.nl_fmax;rewrite Hproc;reflexivity. }
    rewrite Hr;unfold mp_nan_project;rewrite (mp_procnan_is_nan a b z Ha Hb Hproc);reflexivity.
  - destruct (mp_procnan_none_inputs a b Hproc) as [Na Nb].
    destruct (mp_nl_op_select minimum a b Hproc) as [E|E];
      rewrite E;unfold mp_nan_project;rewrite ?Na,?Nb;reflexivity.
Qed.

Lemma mp_restore_matches_projection : forall minimum a b,
  0<=a<4294967296 -> 0<=b<4294967296 ->
  mp_restore_bits a b 0=mp_nan_project (mp_nl_op minimum a b).
Proof.
  intros minimum a b Ha Hb; rewrite (mp_restore_procnan a b Ha Hb).
  symmetry; apply mp_nan_project_op; assumption.
Qed.

Lemma mp_nan_project_range : forall a, 0<=a<4294967296 -> 0<=mp_nan_project a<4294967296.
Proof. intros; unfold mp_nan_project;destruct (NeonLib.NeonLib.isnan a);lia. Qed.

Lemma mp_restore_ignore_left_non_nan : forall a b,
  mp_nan_bits a=false -> mp_restore_bits a b 0=mp_restore_bits 0 b 0.
Proof.
  intros a b Ha;unfold mp_restore_bits,mp_merge_bits,mp_snan_bits;rewrite Ha.
  change (mp_nan_bits 0) with false;cbn;reflexivity.
Qed.

Lemma mp_restore_ignore_right_non_nan : forall a b,
  mp_nan_bits b=false -> mp_restore_bits a b 0=mp_restore_bits a 0 0.
Proof.
  intros a b Hb;unfold mp_restore_bits,mp_merge_bits,mp_snan_bits;rewrite Hb.
  change (mp_nan_bits 0) with false;cbn;reflexivity.
Qed.

Lemma mp_restore_project_left : forall a b,
  0<=a<4294967296 -> mp_restore_bits (mp_nan_project a) b 0=mp_restore_bits a b 0.
Proof.
  intros a b Ha;unfold mp_nan_project;destruct (NeonLib.NeonLib.isnan a) eqn:Na;[reflexivity|].
  symmetry;apply mp_restore_ignore_left_non_nan;rewrite mp_nan_bits_nl by assumption;exact Na.
Qed.

Lemma mp_restore_project_right : forall a b,
  0<=b<4294967296 -> mp_restore_bits a (mp_nan_project b) 0=mp_restore_bits a b 0.
Proof.
  intros a b Hb;unfold mp_nan_project;destruct (NeonLib.NeonLib.isnan b) eqn:Nb;[reflexivity|].
  symmetry;apply mp_restore_ignore_right_non_nan;rewrite mp_nan_bits_nl by assumption;exact Nb.
Qed.

Lemma mp_nan_project_op_left : forall minimum a b,
  0<=a<4294967296 -> 0<=b<4294967296 ->
  mp_nan_project (mp_nl_op minimum (mp_nan_project a) b)=mp_nan_project (mp_nl_op minimum a b).
Proof.
  intros minimum a b Ha Hb.
  rewrite <-(mp_restore_matches_projection minimum (mp_nan_project a) b
    (mp_nan_project_range a Ha) Hb), (mp_restore_project_left a b Ha).
  apply mp_restore_matches_projection;assumption.
Qed.

Lemma mp_nan_project_op_right : forall minimum a b,
  0<=a<4294967296 -> 0<=b<4294967296 ->
  mp_nan_project (mp_nl_op minimum a (mp_nan_project b))=mp_nan_project (mp_nl_op minimum a b).
Proof.
  intros minimum a b Ha Hb.
  rewrite <-(mp_restore_matches_projection minimum a (mp_nan_project b)
    Ha (mp_nan_project_range b Hb)), (mp_restore_project_right a b Hb).
  apply mp_restore_matches_projection;assumption.
Qed.

Lemma mp_restore_bits_range32 : forall a b n,
  0<=a<4294967296 -> 0<=b<4294967296 -> 0<=n<4294967296 ->
  0<=mp_restore_bits a b n<4294967296.
Proof.
  intros;pose proof (mp_restore_bits_range a b n ltac:(lia) ltac:(lia) ltac:(lia));lia.
Qed.
