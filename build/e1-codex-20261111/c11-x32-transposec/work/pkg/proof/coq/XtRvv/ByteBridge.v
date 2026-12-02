From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From XtRvv Require Import NeonModel Memory.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma xt_merge_bytes32 : forall v,
  merge_int (v mod 256) ((v/256) mod 256) ((v/65536) mod 256) ((v/16777216) mod 256) v.
Proof.
  intros v. unfold merge_int.
  change (v mod 4294967296=
    (v mod 256) mod 256+((v/256) mod 256) mod 256*256+
    ((v/65536) mod 256) mod 256*65536+((v/16777216) mod 256) mod 256*16777216).
  rewrite !Z.mod_mod by lia.
  pose proof(Z.div_mod v 256 ltac:(lia)) as H0.
  pose proof(Z.div_mod (v/256) 256 ltac:(lia)) as H1.
  pose proof(Z.div_mod (v/65536) 256 ltac:(lia)) as H2.
  pose proof(Z.div_mod (v/16777216) 256 ltac:(lia)) as H3.
  pose proof(Z.div_mod v 4294967296 ltac:(lia)) as H4.
  rewrite Z.div_div in H1,H2,H3 by lia.
  change (256*256) with 65536 in H1.
  change (65536*256) with 16777216 in H2.
  change (16777216*256) with 4294967296 in H3.
  lia.
Qed.

Lemma xt_mixed_uint_alignment : forall p n L,0<n ->
  UIntArray.mixed_full p n L |-- “ p mod 4=0 ”.
Proof.
  intros p n L Hn.
  sep_apply(UIntArray.mixed_full_to_undef_full p n L).
  sep_apply(UIntArray.undef_full_split_to_undef_missing_i p 0 n ltac:(lia)).
  rewrite sizeof_uint. rewrite Z.mul_0_l,Z.add_0_r.
  prop_apply(valid_undef_store_uint p).
  unfold isvalidptr_int,aligned_4 in *.
  entailer!.
Qed.

Lemma xt_uint_undef_to_bytes : forall p,
  UIntArray.undef_full p 1 |-- UCharArray.undef_full p 4.
Proof.
  intros p.
  unfold UIntArray.undef_full,UCharArray.undef_full,store_undef_array.
  replace (Z.to_nat 1) with 1%nat by reflexivity.
  replace (Z.to_nat 4) with 4%nat by reflexivity.
  cbn [store_undef_array_rec].
  rewrite ?sizeof_uint,?sizeof_uchar.
  rewrite ?Z.mul_0_l,?Z.add_0_r,?Z.mul_1_r.
  sep_apply (proj1 (undef_store_uint_undef_store_char p)).
  unfold undef_store_char,undef_store_uchar.
  entailer!.
Qed.
Print Assumptions xt_merge_bytes32.
Print Assumptions xt_mixed_uint_alignment.
Print Assumptions xt_uint_undef_to_bytes.

Lemma xt_bytes32_list : forall v,
  bytes_of 32 4 v=[v mod 256;(v/256) mod 256;(v/65536) mod 256;(v/16777216) mod 256].
Proof.
  intros. change ([ (v/1) mod 256;(v/256) mod 256;(v/65536) mod 256;(v/16777216) mod 256]=[v mod 256;(v/256) mod 256;(v/65536) mod 256;(v/16777216) mod 256]).
  rewrite Z.div_1_r. reflexivity.
Qed.
Lemma xt_uint_single : forall p v,
  UIntArray.full p 1 [v] --||-- store_uint p v.
Proof.
  intros. unfold UIntArray.full,store_array. simpl store_array_rec.
  rewrite ?sizeof_uint,?Z.mul_0_l,?Z.add_0_r. split;entailer!.
Qed.
Lemma xt_uchar_four : forall (p a b c d:Z),
  UCharArray.full p 4 [a;b;c;d] --||--
  store_uchar p a ** (store_uchar (p+1) b ** (store_uchar (p+2) c ** store_uchar (p+3) d)).
Proof.
  intros. unfold UCharArray.full,store_array. simpl store_array_rec.
  rewrite ?sizeof_uchar. replace (p+0*1) with p by ring.
  replace (p+(0+1)*1) with (p+1) by ring.
  replace (p+(0+1+1)*1) with (p+2) by ring.
  replace (p+(0+1+1+1)*1) with (p+3) by ring.
  split;entailer!;rewrite Z.add_0_r;apply derivable1_refl.
Qed.
Lemma xt_bytes_to_uint : forall (p v:Z),
  0<=v<4294967296 -> p mod 4=0 ->
  UCharArray.full p 4 (bytes_of 32 4 v) |-- UIntArray.full p 1 [v].
Proof.
  intros p v Hv Halign.
  rewrite xt_bytes32_list,xt_uint_single,xt_uchar_four.
  pose proof(xt_merge_bytes32 v) as Hmerge.
  unfold store_uchar,store_uint,store_4byte,isvalidptr_int,isvalidptr_char,aligned_4.
  Intros.
  Exists (v mod 256) ((v/256) mod 256) ((v/65536) mod 256) ((v/16777216) mod 256).
  entailer!; change Int.max_unsigned with 4294967295 in *;lia.
Qed.
Print Assumptions xt_bytes_to_uint.
