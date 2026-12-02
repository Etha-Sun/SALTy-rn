(* Non-emptiness witness: concrete parameters and inputs satisfy the preconditions of neon_avx_run_eq
   (init image, int8 inputs, 40 elements = 32 + 8), the instantiated theorem holds, and the models compute a non-constant output. *)
Require Import ZArith List Lia.
Require Import LaneBase.
Require ElemBridge AvxBlocks Equivalence NeonRun AvxRun.
Import ListNotations.
Open Scope Z_scope.

Definition p0 : ElemBridge.params :=
  {| ElemBridge.p_azp := 3; ElemBridge.p_bzp := -4; ElemBridge.p_bias := 2^19 - 3000 * 3 - 5000 * (-4);
     ElemBridge.p_am := 3000; ElemBridge.p_bm := 5000; ElemBridge.p_shift := 20;
     ElemBridge.p_ozp := 7; ElemBridge.p_omin := -100; ElemBridge.p_omax := 100 |}.

Definition wa : list Z := map (fun i => Z.of_nat i * 3 - 60) (seq 0 40).
Definition wb : list Z := map (fun i => 100 - Z.of_nat i * 5) (seq 0 40).

Lemma witness_good : Equivalence.good_params p0.
Proof.
  unfold Equivalence.good_params, ElemBridge.init_image, p0; cbn.
  repeat split; try (apply Z.abs_le; split); try lia; reflexivity.
Qed.

Lemma witness_i8 : Forall AvxBlocks.i8 wa /\ Forall AvxBlocks.i8 wb.
Proof.
  unfold wa, wb, AvxBlocks.i8. split; repeat constructor; cbn; lia.
Qed.

Theorem witness_equal : NeonRun.neon_run p0 40 40 wa wb = AvxRun.avx_run p0 40 40 wa wb.
Proof.
  destruct witness_i8 as [Fa Fb].
  apply (Equivalence.neon_avx_run_eq 40 p0 wa wb witness_good);
    first [vm_compute; lia | exact Fa | exact Fb].
Qed.

Example witness_nontrivial : NeonRun.neon_run p0 40 40 wa wb <> repeat 0 40.
Proof. vm_compute. discriminate. Qed.

Example witness_length : length (NeonRun.neon_run p0 40 40 wa wb) = 40%nat.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions witness_equal.
