(* Native C int32 casts and the pinned mask interpretation agree without a width bound. *)
From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import IntLib.
From compcert.lib Require Import Coqlib.
From VektoRvv Require Import RvvModel.
From C04Spec Require Import Model.
Local Open Scope Z_scope.
Lemma native_signed_cast : forall z,signed_last_nbits z 32=Model.s32 z.
Proof.
 intro z;unfold signed_last_nbits,Model.s32.
 change((if zlt(z mod 4294967296)2147483648 then z mod 4294967296 else z mod 4294967296-4294967296)=
 if z mod 4294967296 <? 2147483648 then z mod 4294967296 else z mod 4294967296-4294967296).
 destruct(zlt(z mod 4294967296)2147483648);destruct(Z.ltb_spec(z mod 4294967296)2147483648);try reflexivity;lia.
Qed.
Lemma signed_model_mod : forall z,Model.s32 z mod 4294967296=z mod 4294967296.
Proof.
 intro z;unfold Model.s32.
 change((if z mod 4294967296 <? 2147483648 then z mod 4294967296 else z mod 4294967296-4294967296)mod 4294967296=z mod 4294967296).
 destruct(z mod 4294967296 <? 2147483648).
 - apply Z.mod_mod;lia.
 - rewrite Zminus_mod,Z.mod_same,Z.sub_0_r by lia;repeat rewrite Z.mod_mod by lia;reflexivity.
Qed.
Lemma mask_cast_width : forall z,RvvModel.s32(signed_last_nbits z 32)=Model.s32 z.
Proof.
 intro z;rewrite native_signed_cast;unfold RvvModel.s32;rewrite signed_model_mod;reflexivity.
Qed.
Print Assumptions native_signed_cast.
Print Assumptions signed_model_mod.
Print Assumptions mask_cast_width.
