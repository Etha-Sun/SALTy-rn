From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import SeparationLogic.
From C17Packw Require Import HeapFacts.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From X32Packw Require Import ObservationModel.
From C17Packw Require Import ProgramCounterexamples InputArrayLoan SpecWitness.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Definition c17_witness_heap_bytes : list(Z*Z) :=
[(4096+0,0);(4096+1,0);(4096+2,0);(4096+3,64)] ++
[(4100+0,0);(4100+1,0);(4100+2,128);(4100+3,63)] ++
[(8192+0,239);(8192+1,190);(8192+2,173);(8192+3,222)] ++
[(8196+0,239);(8196+1,190);(8196+2,173);(8196+3,222)] ++
[(8200+0,239);(8200+1,190);(8200+2,173);(8200+3,222)] ++
[(8204+0,239);(8204+1,190);(8204+2,173);(8204+3,222)].
Theorem c17_concrete_heap_resource : exists st,
 (pw_data c17_F ** pw_output c17_W c17_O)st.
Proof.
 pose proof(c17_four_bytes_uint 4096 1073741824 0 0 0 64 ltac:(vm_compute;intuition congruence) ltac:(vm_compute;intuition congruence) ltac:(vm_compute;reflexivity))as HW0.
 pose proof(c17_four_bytes_uint 4100 1065353216 0 0 128 63 ltac:(vm_compute;intuition congruence) ltac:(vm_compute;intuition congruence) ltac:(vm_compute;reflexivity))as HW1.
 pose proof(c17_four_bytes_uint 8192 3735928559 239 190 173 222 ltac:(vm_compute;intuition congruence) ltac:(vm_compute;intuition congruence) ltac:(vm_compute;reflexivity))as HW2.
 pose proof(c17_four_bytes_uint 8196 3735928559 239 190 173 222 ltac:(vm_compute;intuition congruence) ltac:(vm_compute;intuition congruence) ltac:(vm_compute;reflexivity))as HW3.
 pose proof(c17_four_bytes_uint 8200 3735928559 239 190 173 222 ltac:(vm_compute;intuition congruence) ltac:(vm_compute;intuition congruence) ltac:(vm_compute;reflexivity))as HW4.
 pose proof(c17_four_bytes_uint 8204 3735928559 239 190 173 222 ltac:(vm_compute;intuition congruence) ltac:(vm_compute;intuition congruence) ltac:(vm_compute;reflexivity))as HW5.
 assert(HE:c17_byte_assert c17_witness_heap_bytes |-- pw_data c17_F ** pw_output c17_W c17_O).
 { unfold c17_witness_heap_bytes.
   rewrite !c17_byte_assert_app.
   sep_apply HW0.
   sep_apply HW1.
   sep_apply HW2.
   sep_apply HW3.
   sep_apply HW4.
   sep_apply HW5.
   cbn[c17_F c17_W c17_O pw_data pw_output pw_cells pw_output_cell]. entailer!. }
 exists(c17_heap_state(c17_byte_heap c17_witness_heap_bytes)).
 apply HE. apply c17_byte_heap_satisfies.
 change(NoDup(nodup Z.eq_dec(map fst c17_witness_heap_bytes))).
 apply NoDup_nodup.
Qed.
Print Assumptions c17_concrete_heap_resource.
Theorem c17_full_spec_witness : forall n1 n2,
 0<n1 -> 0<n2 -> exists st,
 (pw_data c17_F ** pw_output c17_W c17_O)st /\ (
1>0 /\ 1>0 /\ 1>0 /\ 4096>0 /\ 8192>0 /\
 1=pw_groups(c17_G 0) /\ 1=pw_channels(c17_G 0) /\ 1=pw_depth(c17_G 0) /\
 0=pw_extra_bytes(c17_G 0) /\ 2=2 /\ 1=1 /\ 1=1 /\
 pw_program_storage c17_F c17_W(c17_G 0) /\ pw_map_nodup c17_F /\
 4096=pw_weights(c17_G 0) /\ 0=pw_bias(c17_G 0) /\ 8192=pw_output_base(c17_G 0) /\
 vsl_ok n1(c17_witness_vf n1) /\ vsl_ok n2(c17_witness_vf n2) /\
 8204>0 /\ In 8204 c17_W /\ pw_observation c17_F(c17_G 0)c17_O 8204 3735928559 /\
 map(pw_program c17_F(c17_G 0)c17_O)c17_W=
 [Some 0;Some 0;Some 1073741824;Some 3735928559]).
Proof.
 intros n1 n2 H1 H2. destruct c17_concrete_heap_resource as[st HS].
 exists st. split;[exact HS|apply c17_spec_parameter_model_witness;assumption].
Qed.
Print Assumptions c17_full_spec_witness.
