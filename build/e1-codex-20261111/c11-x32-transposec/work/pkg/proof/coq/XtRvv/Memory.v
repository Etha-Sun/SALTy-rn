From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From XtRvv Require Import NeonModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.

Lemma xt_opt_ext : forall (a b:list (option Z)), Zlength a=Zlength b ->
  (forall i,0<=i<Zlength a -> Znth i a None=Znth i b None) -> a=b.
Proof.
  intros a b Hl H. apply (nth_ext a b None None).
  - rewrite !Zlength_correct in Hl. lia.
  - intros n Hn. specialize (H (Z.of_nat n)). unfold Znth in H.
    rewrite Nat2Z.id in H. apply H. rewrite Zlength_correct. lia.
Qed.
Lemma xt_mgen_nth : forall n f i, 0<=i<n ->
  Znth i (xt_mgen n f) None=f i.
Proof.
  intros n f i Hi. unfold xt_mgen, Znth.
  rewrite (nth_indep _ None ((fun k=>f (Z.of_nat k)) 0%nat)).
  - rewrite map_nth with (d:=0%nat). rewrite seq_nth by lia.
    simpl. rewrite Z2Nat.id by lia. reflexivity.
  - rewrite length_map, length_seq. lia.
Qed.
Lemma xt_mpart_zero : forall I old w h is_ os,
  0<=os -> xt_mpart I old w h is_ os 0 0=old.
Proof.
  intros I old w h is_ os Hs. unfold xt_mpart. apply xt_opt_ext.
  - rewrite xt_mgen_length by apply Zlength_nonneg. reflexivity.
  - intros i Hi. rewrite xt_mgen_length in Hi by apply Zlength_nonneg.
    rewrite xt_mgen_nth by assumption.
    assert(Hd:0<=os/4) by (apply Z.div_pos;lia).
    assert(Hj:0<=i/(os/4)).
    { destruct (Z.eq_dec (os/4) 0) as [E|E].
      - rewrite E,Zdiv_0_r. lia.
      - apply Z.div_pos;lia. }
    assert(Ei:(i <? 0)=false) by (apply Z.ltb_ge;lia).
    assert(Ej:(i/(os/4) <? 0)=false) by (apply Z.ltb_ge;lia).
    assert(Hrem:0<=i mod(os/4)).
    { destruct (Z.eq_dec (os/4) 0) as [E|E].
      - rewrite E,Zmod_0_r. lia.
      - pose proof (Z.mod_pos_bound i (os/4) ltac:(lia)). lia. }
    assert(Er:(i mod(os/4) <? 0)=false) by (apply Z.ltb_ge;lia).
    destruct (w =? 1);simpl;rewrite ?Ei,?Ej,?Er,?Bool.andb_false_r;reflexivity.
Qed.
Lemma xt_mpart_length : forall I old w h is_ os c r,
  Zlength(xt_mpart I old w h is_ os c r)=Zlength old.
Proof. intros. unfold xt_mpart. apply xt_mgen_length. apply Zlength_nonneg. Qed.
Lemma xt_mput_length : forall old k v,
  Zlength(xt_mput old k v)=Zlength old.
Proof. intros. unfold xt_mput. apply xt_mgen_length. apply Zlength_nonneg. Qed.
Lemma xt_sub_nested : forall (L:list(option Z)) n k m,
  Zlength L=n -> 0<=k<=n -> 0<=m<=n-k ->
  sublist m (n-k) (sublist k n L)=sublist (k+m) n L.
Proof.
  intros L n k m Hl Hk Hm. apply xt_opt_ext.
  - rewrite !Zlength_sublist by (rewrite ?Zlength_sublist; lia). lia.
  - intros i Hi.
    rewrite Zlength_sublist in Hi by (rewrite Zlength_sublist; lia).
    rewrite !Znth_sublist by lia. f_equal. lia.
Qed.
Lemma xt_map_some_nth : forall (V:list Z) i,0<=i<Zlength V ->
  Znth i (map (@Some Z) V) None=Some (Znth i V 0).
Proof.
  intros V i Hi.
  rewrite (Znth_indep (map (@Some Z) V) i None (Some 0)) by
    (rewrite Zlength_correct,length_map; rewrite Zlength_correct in Hi; lia).
  unfold Znth. rewrite map_nth with (d:=0). reflexivity.
Qed.
Lemma xt_mput_app : forall (L:list(option Z)) V k,
  0<=k -> k+Zlength V<=Zlength L ->
  xt_mput L k V = sublist 0 k L ++ map (@Some Z) V ++
    sublist (k+Zlength V) (Zlength L) L.
Proof.
  intros L V k Hk Hbound.
  pose proof (Zlength_nonneg V) as HVnonneg.
  assert (Hv : Zlength(map (@Some Z) V)=Zlength V) by
    (rewrite !Zlength_correct,length_map; reflexivity).
  assert (Hp : Zlength(sublist 0 k L)=k) by (rewrite Zlength_sublist by (pose proof(Zlength_nonneg V);lia);lia).
  assert (Hs : Zlength(sublist (k+Zlength V) (Zlength L) L)=Zlength L-k-Zlength V)
    by (rewrite Zlength_sublist by (pose proof(Zlength_nonneg V);lia);lia).
  unfold xt_mput. apply xt_opt_ext.
  - rewrite xt_mgen_length by apply Zlength_nonneg.
    rewrite !Zlength_app,Hp,Hv,Hs. lia.
  - intros i Hi. rewrite xt_mgen_length in Hi by apply Zlength_nonneg.
    rewrite xt_mgen_nth by lia.
    destruct (Z_lt_ge_dec i k) as [Hlt|Hge].
    + assert(E:(k<=?i)=false) by (apply Z.leb_gt;lia).
      rewrite E. simpl. rewrite app_Znth1 by lia. rewrite Znth_sublist by lia.
      f_equal. lia.
    + rewrite app_Znth2 by lia. rewrite Hp.
      destruct (Z_lt_ge_dec i (k+Zlength V)) as [Hlt|Hge2].
      * assert(E:(k<=?i)=true) by (apply Z.leb_le;lia).
        assert(F:(i<?k+Zlength V)=true) by (apply Z.ltb_lt;lia).
        rewrite E,F. simpl. rewrite app_Znth1 by lia.
        rewrite xt_map_some_nth by lia. reflexivity.
      * assert(F:(i<?k+Zlength V)=false) by (apply Z.ltb_ge;lia).
        rewrite F, Bool.andb_false_r. rewrite app_Znth2 by lia. rewrite Hv.
        rewrite Znth_sublist by lia. f_equal. lia.
Qed.

Local Open Scope sac.
Lemma xt_mix_extract : forall p n L k m,
  Zlength L=n -> 0<=k<=n -> 0<=m<=n-k ->
  UIntArray.mixed_full p n L |--
  UIntArray.mixed_full p k (sublist 0 k L) **
  UIntArray.undef_full (p+k*4) m **
  UIntArray.mixed_full (p+(k+m)*4) (n-k-m) (sublist (k+m) n L).
Proof.
  intros p n L k m Hl Hk Hm.
  sep_apply (UIntArray.mixed_full_split_to_mixed_full p k n L); [|lia].
  rewrite ?sizeof_uint in *.
  sep_apply (UIntArray.mixed_full_split_to_mixed_full (p+k*4) m (n-k) (sublist k n L)); [|lia].
  rewrite ?sizeof_uint in *.
  sep_apply (UIntArray.mixed_full_to_undef_full (p+k*4) m (sublist 0 m (sublist k n L))).
  rewrite xt_sub_nested by assumption.
  replace (p+(k+m)*4) with (p+k*4+m*4) by ring.
  entailer!.
Qed.

Lemma xt_mix_merge : forall p n L k m V,
  Zlength L=n -> Zlength V=m -> 0<=k<=n -> 0<=m<=n-k ->
  UIntArray.mixed_full p k (sublist 0 k L) **
  UIntArray.full (p+k*4) m V **
  UIntArray.mixed_full (p+(k+m)*4) (n-k-m) (sublist (k+m) n L)
  |-- UIntArray.mixed_full p n (xt_mput L k V).
Proof.
  intros p n L k m V Hl Hv Hk Hm.
  sep_apply (UIntArray.full_to_mixed_full (p+k*4) m V).
  pose proof (UIntArray.mixed_full_merge_to_mixed_full p k (k+m)
    (sublist 0 k L) (map (@Some Z) V) ltac:(lia)) as LM1.
  rewrite sizeof_uint in LM1.
  replace (k+m-k) with m in LM1 by lia.
  sep_apply LM1.
  pose proof (UIntArray.mixed_full_merge_to_mixed_full p (k+m) n
    (sublist 0 k L ++ map (@Some Z) V) (sublist (k+m) n L) ltac:(lia)) as LM2.
  rewrite sizeof_uint in LM2.
  replace (n-(k+m)) with (n-k-m) in LM2 by lia.
  sep_apply LM2.
  rewrite xt_mput_app by lia. rewrite Hv, Hl, app_assoc. entailer!.
Qed.
