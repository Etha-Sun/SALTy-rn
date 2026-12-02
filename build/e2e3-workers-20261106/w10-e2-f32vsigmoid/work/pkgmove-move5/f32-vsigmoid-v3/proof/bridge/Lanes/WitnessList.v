(* Non-emptiness witness of spec.c::equivalent at the list level.  The input list WIN is the concrete input of
   proof/witness/witness.c (21 floats, no NaN); the precondition of `equivalent` holds for it
   (batch = 84 bytes: non-zero, a multiple of 4, Zlength WIN = batch >> 2) and the two kernels' output
   functions sigm_avx / sigm_rvv agree on it, with the concrete output bit patterns WOUT, which proof/check.py also
   compares with the outputs of the real kernels (AVX native, RVV under qemu at VLEN 128/256/512). *)
From Coq Require Import ZArith List.
Import ListNotations.
From SimpleC.SL Require Import FloatLib.
From SigLanes Require Import LaneBase SigmSpec.
From VektoSpec Require Import Observation.
Local Open Scope Z_scope.

Definition WIN : list Z := [1065353216;3212836864;0;2147483648;1101004800;3248488448;1120403456;3267887104;1056964608;3204448256;1078530011;1036831949;3184315597;1073741824;1077936128;3225419776;1092616192;3240099840;1048576000;1069547520;3217031168].
Definition WOUT : list Z := [1060841128;1049211569;1056964608;1056964608;1065353216;822977586;1065353216;0;1059019135;1052855554;1064658240;1057383690;1056126445;1063353323;1064557542;1027752354;1065352454;943614360;1058007756;1062292624;1044041154].

Lemma witness_list_pre : 84 <> 0 /\ 84 mod 4 = 0 /\ 84 <= 18446744073709551615 /\ Zlength (map of32 WIN) = Z.shiftr 84 2.
Proof.
  split; [discriminate|]. split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|]. vm_compute; reflexivity.
Qed.

Lemma outputs_related_refl : forall l, outputs_related l l.
Proof. intros l. unfold outputs_related. induction l; constructor; [apply same_bits_refl | assumption]. Qed.

Lemma witness_list_nonempty :
  sigm_avx (map of32 WIN) = sigm_rvv (map of32 WIN) /\ map bits32 (sigm_avx (map of32 WIN)) = WOUT /\
  outputs_related (sigm_avx (map of32 WIN)) (sigm_rvv (map of32 WIN)).
Proof.
  split; [apply sigm_avx_eq_rvv|]. split; [vm_compute; reflexivity|].
  rewrite sigm_avx_eq_rvv. apply outputs_related_refl.
Qed.
