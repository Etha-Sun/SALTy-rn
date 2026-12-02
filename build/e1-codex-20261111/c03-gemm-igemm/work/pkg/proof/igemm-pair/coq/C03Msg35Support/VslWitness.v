From Coq Require Import ZArith Lia.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Lemma min_vsl_ok cap:0<cap ->vsl_ok cap(fun a=>Z.min cap a).
Proof.
 intros HC a HA;unfold vsetvl_rel.
 destruct(Z_le_dec a cap)as[HL|HG].
 - rewrite Z.min_r by lia;left;auto.
 - rewrite Z.min_l by lia;destruct(Z_lt_ge_dec a(2*cap))as[HL|HL].
   + right;left;repeat split;lia.
   + right;right;split;lia.
Qed.
Theorem all_vlen_choices:
 vsl_ok 16(fun a=>Z.min 16 a)/\
 vsl_ok 32(fun a=>Z.min 32 a)/\
 vsl_ok 64(fun a=>Z.min 64 a).
Proof. repeat split;apply min_vsl_ok;lia. Qed.
