From MpEqHvxs8 Require Import kernel_goal kernel_proof_auto kernel_proof_manual.

Module VC_Correctness : VC_Correct.
  Include mp_arrays_strategy_proof.
  Include kernel_proof_auto.
  Include kernel_proof_manual.
End VC_Correctness.
