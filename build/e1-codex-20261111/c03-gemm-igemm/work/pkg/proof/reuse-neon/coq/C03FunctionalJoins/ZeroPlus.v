From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From C03Gemm Require Import OutputState.
From C03ZeroNormalize Require Import ZeroNormalize.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
(* Each replacement below first proves its equality; this only changes proof
   syntax, including arithmetic spellings of the same scalar slot value. *)
Ltac normalize_scalar_stores := repeat first[
 multimatch goal with |- ?P |-- ?Q =>
  multimatch Q with context[store_ptr ?p ?wanted] =>
   multimatch P with context[store_ptr p ?actual] =>
    tryif constr_eq actual wanted then fail 1 else
    let HE:=fresh in assert(HE:actual=wanted) by lia;rewrite HE end end end
 |multimatch goal with |- ?P |-- ?Q =>
  multimatch Q with context[store_uint64 ?p ?wanted] =>
   multimatch P with context[store_uint64 p ?actual] =>
    tryif constr_eq actual wanted then fail 1 else
    let HE:=fresh in assert(HE:actual=wanted) by lia;rewrite HE end end end].
Ltac normalize_uniform_states := repeat multimatch goal with |- ?L |-- ?R =>
 multimatch R with context[out_state ?mr ?c ?cm ?n ?k ?A ?W ?lo ?hi (uniform ?q)] =>
  multimatch L with context[out_state mr c cm n k A W lo hi (uniform ?p)] =>
   tryif constr_eq p q then fail 1 else
   let HE:=fresh in assert(HE:p=q) by lia;rewrite HE end end end.
Ltac qcp_zero_plus := qcp_zero_normalize;
 repeat rewrite Z.sub_0_r in *;
 repeat rewrite Z.mul_1_l in *;repeat rewrite Z.mul_1_r in *;
 normalize_scalar_stores;normalize_uniform_states.
