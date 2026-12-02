From Coq Require Import ZArith Lia List.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From FloatIndirect Require Import InputMapping.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Lemma selected_nonzero_cast : forall K zero off entries refs blocks j,
 input_mapping K zero off entries refs blocks ->0<=j<Zlength refs ->
 Znth j entries 0<>zero ->
 unsigned_last_nbits(unsigned_last_nbits(Znth j entries 0)64+off)64=
 selected_address(Znth j entries 0)zero off.
Proof.
 intros K zero off entries refs blocks j [_ HM] HJ HN.
 specialize(HM j HJ). destruct HM as [[HE [HO [HA HS]]] _].
 destruct HS as[HS|HS];[contradiction|].
 assert(HE':0<=Znth j entries 0<2^64)by(unfold ptr_modulus in *;lia).
 rewrite(unsigned_last_nbits_eq _ _ HE').
 assert(HS':0<=Znth j entries 0+off<2^64)by(unfold ptr_modulus in *;lia).
 rewrite(unsigned_last_nbits_eq _ _ HS').
 unfold selected_address. destruct Z.eq_dec;congruence.
Qed.
Print Assumptions selected_nonzero_cast.
