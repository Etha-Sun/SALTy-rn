(* Counterexample to the unconditional equivalence of the two ORIGINAL kernels (LESSONS L1: the original
   inequivalence is kept as a result; the no-NaN condition in spec.c is a separate [VEKTO-C-017]).
   Input: batch = 4 (one float), X = [1.0], initial maximum Init = NaN (0x7fc00000).
   A (NEON u16-acc4): both vector loops are skipped, the tail reduction (the original load_tail_reduce_minmax_f32,
       model tail_red of contracts/neon/NeonLanes.v) computes FMAX(NaN, 1.0) = NaN: FMAX propagates a NaN operand.
   B (RVV u8v): t0 = [1.0], the reduction vfredmax.vs over the single element with scalar operand NaN yields
       rvv_fmax(NaN, 1.0) = 1.0: RVV max ignores a lone NaN (IEEE minimumNumber/maximumNumber style).
   The lane functions are the named, QEMU-differential-tested functions of the shared contract libraries.
   The same counterexample is re-run on the ORIGINAL kernels
   by the gate original_inequivalence_c_level (proof/lib/cexrun.py: qemu-aarch64 / qemu-riscv64, 198 cases). *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import FloatLib.
From VektoSpec Require Import Observation.
From RmaxF32 Require Import LaneBase Core NanLink.
From NeonLib Require Import NeonLanes.
From RvvLib Require Import RvvLanes.
Import ListNotations.
Open Scope Z_scope.

Definition nan_bits : Z := 2143289344.
Definition one_bits : Z := 1065353216.

Definition neon_result : Z := tail_red nan_bits nan_bits nan_bits nan_bits [one_bits] 0 1.
Definition rvv_result (T : list Z) : Z := vredmax_val 1 (one_bits :: T) nan_bits.

Lemma neon_result_is_nan : neon_result = nan_bits.
Proof. vm_compute. reflexivity. Qed.

Lemma rvv_result_is_one : forall T, rvv_result T = one_bits.
Proof. intros T. unfold rvv_result, vredmax_val. vm_compute. reflexivity. Qed.

Lemma one_bits_range : 0 <= one_bits < M32.
Proof. unfold one_bits, M32. lia. Qed.

Lemma nan_bits_range : 0 <= nan_bits < M32.
Proof. unfold nan_bits, M32. lia. Qed.

Theorem original_kernels_not_equivalent : forall T,
  ~ outputs_related (of32 neon_result) (of32 (rvv_result T)).
Proof.
  intros T H. unfold outputs_related, same_bits in H.
  rewrite neon_result_is_nan, rvv_result_is_one in H.
  destruct H as [H | [_ H]].
  - change (bits_of_fp32 (of32 nan_bits)) with (bits32 (of32 nan_bits)) in H.
    change (bits_of_fp32 (of32 one_bits)) with (bits32 (of32 one_bits)) in H.
    rewrite bits32_of32 in H by exact nan_bits_range.
    rewrite bits32_of32 in H by exact one_bits_range.
    vm_compute in H. discriminate H.
  - apply isnanb_fp32_isNaN in H. change (bits_of_fp32 (of32 one_bits)) with (bits32 (of32 one_bits)) in H.
    rewrite bits32_of32 in H by exact one_bits_range.
    vm_compute in H. discriminate H.
Qed.

Print Assumptions original_kernels_not_equivalent.
