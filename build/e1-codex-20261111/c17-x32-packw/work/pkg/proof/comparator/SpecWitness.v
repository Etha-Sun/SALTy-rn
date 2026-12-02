(* Concrete pure parameter/model witness; heap satisfiability is a separate gate. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From X32Packw Require Import ObservationModel.
From C17Packw Require Import ProgramCounterexamples InputArrayLoan.
Import ListNotations.
Local Open Scope Z_scope.
Definition c17_witness_vf(N:Z)(a:Z):Z:=Z.min a N.
Lemma c17_witness_vsl : forall N,0<N -> vsl_ok N(c17_witness_vf N).
Proof.
 intros N HN a Ha. unfold c17_witness_vf,vsetvl_rel.
 destruct(Z_le_dec a N).
 - rewrite Z.min_l by lia. left;auto.
 - rewrite Z.min_r by lia. destruct(Z_lt_dec a(2*N));[right;left|right;right];lia.
Qed.
Theorem c17_spec_parameter_model_witness : forall n1 n2,
 0<n1 -> 0<n2 ->
 1>0 /\ 1>0 /\ 1>0 /\ 4096>0 /\ 8192>0 /\
 1=pw_groups(c17_G 0) /\ 1=pw_channels(c17_G 0) /\ 1=pw_depth(c17_G 0) /\
 0=pw_extra_bytes(c17_G 0) /\ 2=2 /\ 1=1 /\ 1=1 /\
 pw_program_storage c17_F c17_W(c17_G 0) /\ pw_map_nodup c17_F /\
 4096=pw_weights(c17_G 0) /\ 0=pw_bias(c17_G 0) /\ 8192=pw_output_base(c17_G 0) /\
 vsl_ok n1(c17_witness_vf n1) /\ vsl_ok n2(c17_witness_vf n2) /\
 8204>0 /\ In 8204 c17_W /\ pw_observation c17_F(c17_G 0)c17_O 8204 3735928559 /\
 map(pw_program c17_F(c17_G 0)c17_O)c17_W=
 [Some 0;Some 0;Some 1073741824;Some 3735928559].
Proof.
 intros n1 n2 H1 H2.
 assert(HS:pw_program_storage c17_F c17_W(c17_G 0))by(apply c17_storage;auto).
 assert(HN:pw_map_nodup c17_F)by(exact(c17_nodup_is_redundant c17_F c17_W(c17_G 0)HS)).
 pose proof(c17_witness_vsl n1 H1)as HV1. pose proof(c17_witness_vsl n2 H2)as HV2.
 assert(HO:pw_observation c17_F(c17_G 0)c17_O 8204 3735928559)by(unfold pw_observation;vm_compute;reflexivity).
 assert(HOUT:map(pw_program c17_F(c17_G 0)c17_O)c17_W=[Some 0;Some 0;Some 1073741824;Some 3735928559])by(vm_compute;reflexivity).
 repeat(first[assumption|reflexivity|split]);try lia;unfold c17_W;cbn;auto.
Qed.
Print Assumptions c17_spec_parameter_model_witness.
