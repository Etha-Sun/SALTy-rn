From Coq Require Import ZArith Lia List String.
From AUXLib Require Import ListLib.
From compcert.lib Require Import Integers.
From SimpleC.SL Require Import Mem SeparationLogic.
From BoptVCs Require Export BoptFacts.
From NeonCore Require Export Model.
From NeonLib Require Import NeonLib.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma n_u64_repr : forall x,unsigned_last_nbits x 64=rd_u64 x.
Proof. reflexivity. Qed.
Lemma n_partial_zero : forall M base rows channels stride Init,
 rd_partial M base rows channels stride 0 Init=Init.
Proof. reflexivity. Qed.
Lemma n_partial_finished : forall M base rows channels stride Init,
 0<=channels ->Zlength Init=channels ->
 rd_partial M base rows channels stride channels Init=rd_results M base rows channels stride Init.
Proof. intros;apply b_partial_done;assumption. Qed.
Lemma n_full_nth_range : forall p n A i,0<=i<n ->
 UIntArray.full p n A |-- “0<=Znth i A 0<=4294967295”.
Proof.
 intros p n A i Hi.
 sep_apply(UIntArray.full_split_to_missing_i p i n A 0 Hi).
 unfold StoreUIntAsElement.storeA.
 sep_apply(store_uint_range (p+i*sizeof(INT)) (Znth i A 0)).
 change Int.max_unsigned with 4294967295;entailer!.
Qed.
Lemma n_full_init_range : forall p n A,
 UIntArray.full p n A |-- “rd_init_range A”.
Proof.
 intros p n A;prop_apply(UIntArray.full_Zlength p n A);Intros_p Hlen.
 unfold rd_init_range,derivable1,coq_prop;intros m Hfull i Hi.
 exact(n_full_nth_range p n A i ltac:(lia) m Hfull).
Qed.
Ltac n_init_range :=
 match goal with |- context[rd_init_range ?a] =>
 match goal with |- context[UIntArray.full ?p ?n a] => prop_apply(n_full_init_range p n a);pre_process end end.
Print Assumptions n_full_init_range.
Print Assumptions n_partial_finished.
