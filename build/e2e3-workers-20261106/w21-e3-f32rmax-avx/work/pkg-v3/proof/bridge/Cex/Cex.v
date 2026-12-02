(* Counterexample to the unconditional equivalence of the two ORIGINAL kernels (LESSONS L1: the original
   inequivalence is kept as the main result; the no-NaN condition [VEKTO-C-017] in spec.c is a separate, narrower claim).
   Input: batch = 4 (one float), X = [1.0], initial maximum Init = NaN (0x7fc00000).
   A (NEON u16-acc4): both vector loops are skipped; the original load_tail_reduce_minmax_f32 (model tail_red of
       contracts/neon/NeonLanes.v) computes FMAX(NaN, 1.0) = NaN: FMAX propagates a NaN operand.
   B (AVX u32-acc4): vmax0 = set1(NaN); the original load_tail_reduce_minmax_f32 computes max(vmax, set1(1.0)) per
       element with MAXPS(a, b) = a > b ? a : b, i.e. the unordered case returns the second operand: 1.0 in every lane,
       so the reduction yields 1.0 (model avx_tail_red of contracts/x86/AvxLists.v).
   The lane functions are the named, differential-tested functions of the shared contract libraries; the
   whole-kernel evidence on real instructions is logs/diff_kernels.json (QEMU NEON vs native AVX). *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import FloatLib.
From VektoSpec Require Import Observation.
From RmaxF32 Require Import LaneBase Core NanLink.
From NeonLib Require Import NeonLanes.
From X86Lanes Require Import AvxLists.
Import ListNotations.
Open Scope Z_scope.

Definition nan_bits : Z := 2143289344.
Definition one_bits : Z := 1065353216.

Definition neon_result : Z := tail_red nan_bits nan_bits nan_bits nan_bits [one_bits] 0 1.
Definition avx_result : Z := avx_tail_red (avx_set1_list (of32 nan_bits)) [of32 one_bits] 0 1.

Lemma neon_result_is_nan : neon_result = nan_bits.
Proof. vm_compute. reflexivity. Qed.

Lemma avx_result_is_one : avx_result = one_bits.
Proof. vm_compute. reflexivity. Qed.

Lemma one_bits_range : 0 <= one_bits < M32.
Proof. unfold one_bits, M32. lia. Qed.

Lemma nan_bits_range : 0 <= nan_bits < M32.
Proof. unfold nan_bits, M32. lia. Qed.

Theorem original_kernels_not_equivalent :
  ~ outputs_related (of32 neon_result) (of32 avx_result).
Proof.
  intros H. unfold outputs_related, fp32_related in H.
  rewrite neon_result_is_nan, avx_result_is_one in H.
  destruct H as [H | [_ H]].
  - unfold fp32_eq, fp32_compare in H.
    vm_compute in H. discriminate H.
  - apply isnanb_fp32_isNaN in H.
    rewrite bits32_of32 in H by exact one_bits_range.
    vm_compute in H. discriminate H.
Qed.

Print Assumptions original_kernels_not_equivalent.
