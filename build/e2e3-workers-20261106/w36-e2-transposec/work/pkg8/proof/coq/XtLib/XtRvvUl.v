(* unsigned_last_nbits (64-bit wrap-around of the uintptr_t arithmetic): nested additions collapse. *)
Require Import Coq.ZArith.ZArith Coq.micromega.Psatz.
From SimpleC.SL Require Export Mem SeparationLogic.
Local Open Scope Z_scope.

Lemma xt_ul_add1 : forall x y, unsigned_last_nbits (unsigned_last_nbits x 64 + y) 64 = unsigned_last_nbits (x + y) 64.
Proof. intros. unfold unsigned_last_nbits. rewrite Z.add_mod_idemp_l by lia. reflexivity. Qed.

Lemma xt_ul_add2 : forall x y z, unsigned_last_nbits (unsigned_last_nbits x 64 + y + z) 64 = unsigned_last_nbits (x + y + z) 64.
Proof.
  intros. unfold unsigned_last_nbits. rewrite <- Z.add_assoc, Z.add_mod_idemp_l by lia. rewrite Z.add_assoc. reflexivity.
Qed.

Lemma xt_ul_add3 : forall x y z w, unsigned_last_nbits (unsigned_last_nbits x 64 + y + z + w) 64 = unsigned_last_nbits (x + y + z + w) 64.
Proof.
  intros. unfold unsigned_last_nbits.
  replace (x mod 2 ^ 64 + y + z + w) with (x mod 2 ^ 64 + (y + z + w)) by lia.
  rewrite Z.add_mod_idemp_l by lia. f_equal. lia.
Qed.

Lemma xt_ul_ul : forall x, unsigned_last_nbits (unsigned_last_nbits x 64) 64 = unsigned_last_nbits x 64.
Proof. intros. unfold unsigned_last_nbits. rewrite Z.mod_mod by lia. reflexivity. Qed.

Ltac vc_ulchain :=
  repeat (rewrite xt_ul_add1 || rewrite xt_ul_add2 || rewrite xt_ul_add3 || rewrite xt_ul_ul).

Lemma xt_ul_addul : forall x y, unsigned_last_nbits (unsigned_last_nbits x 64 + unsigned_last_nbits y 64) 64 = unsigned_last_nbits (x + y) 64.
Proof. intros. unfold unsigned_last_nbits. rewrite Z.add_mod_idemp_l, Z.add_mod_idemp_r by lia. reflexivity. Qed.

Ltac vc_ulchain2 := repeat (rewrite xt_ul_addul || rewrite xt_ul_add1 || rewrite xt_ul_add2 || rewrite xt_ul_add3 || rewrite xt_ul_ul).
