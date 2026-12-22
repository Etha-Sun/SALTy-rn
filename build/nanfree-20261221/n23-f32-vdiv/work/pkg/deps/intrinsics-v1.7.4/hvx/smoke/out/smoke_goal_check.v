From HvxLib Require Import smoke_goal smoke_proof_auto smoke_proof_manual.

Module VC_Correctness : VC_Correct.
  Include smoke_proof_auto.
  Include smoke_proof_manual.
End VC_Correctness.
