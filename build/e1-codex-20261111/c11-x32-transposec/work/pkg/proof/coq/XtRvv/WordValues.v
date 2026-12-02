From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From XtRvv Require Import NeonModel Memory.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma xt_uint_word_range : forall p n I j, 0<=j<n ->
  UIntArray.full p n I |-- “ 0<=Znth j I 0<4294967296 ”.
Proof.
  intros p n I j Hj.
  sep_apply (UIntArray.full_split_to_missing_i p j n I 0 Hj).
  rewrite ?sizeof_uint in *.
  prop_apply (valid_store_uint (p+j*4) (Znth j I 0)). Intros Hvalid.
  unfold derivable1,coq_prop. intros.
  change Int.max_unsigned with 4294967295 in *. lia.
Qed.

Lemma xt_uint_words_normalized : forall p n I,
  UIntArray.full p n I |-- “ forall j, w32(Znth j I 0)=Znth j I 0 ”.
Proof.
  intros p n I. unfold derivable1,coq_prop. intros mem Hmem j.
  pose proof (UIntArray.full_Zlength p n I mem Hmem) as Hlength.
  unfold coq_prop in Hlength.
  change (Zlength I=n) in Hlength.
  set (k:=Z.of_nat(Z.to_nat j)).
  assert(E:Znth j I 0=Znth k I 0).
  { unfold k,Znth. rewrite Nat2Z.id. reflexivity. }
  rewrite E. destruct (Z_lt_ge_dec k n) as [Hlt|Hge].
  - assert(Hk:0<=k<n) by (unfold k;lia).
    pose proof (xt_uint_word_range p n I k Hk mem Hmem) as Hword.
    unfold coq_prop in Hword.
    unfold w32. apply Z.mod_small. exact Hword.
  - unfold Znth. rewrite nth_overflow.
    + reflexivity.
    + unfold k in Hge. rewrite Zlength_correct in Hlength. lia.
Qed.

Lemma xt_load2_words : forall I j,
  0<=j -> j+2<=Zlength I ->
  (forall k,w32(Znth k I 0)=Znth k I 0) ->
  n_vld1_u32 (win_get j 2 I)=[Znth j I 0;Znth(j+1) I 0].
Proof.
  intros I j Hj Hlen Hnorm.
  unfold n_vld1_u32,ngen,lane,win_get.
  change ([w32(Znth 0 (sublist j (j+2) I) 0);w32(Znth 1 (sublist j (j+2) I) 0)] = [Znth j I 0;Znth (j+1) I 0]).
  rewrite !Znth_sublist by lia.
  replace (0+j) with j by lia. replace (1+j) with (j+1) by lia.
  rewrite !Hnorm. reflexivity.
Qed.

Lemma xt_zip_store0 : forall a b c d,
  n_vst1_u32 (n_tuple_get_uint32x2x2_t (n_vzip_u32 [a;b] [c;d]) 0)=[a;c].
Proof. reflexivity. Qed.
Lemma xt_zip_store1 : forall a b c d,
  n_vst1_u32 (n_tuple_get_uint32x2x2_t (n_vzip_u32 [a;b] [c;d]) 1)=[b;d].
Proof. reflexivity. Qed.
Print Assumptions xt_uint_words_normalized.
Print Assumptions xt_load2_words.
