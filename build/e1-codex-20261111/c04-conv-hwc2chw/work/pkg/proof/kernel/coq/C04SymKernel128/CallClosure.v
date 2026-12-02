Require C04Assembled.CompleteUnit.
Require C04AssembledB128.CompleteUnit.
Require C04SymCmp128.CompleteCall.
Module A := C04Assembled.CompleteUnit.Complete.
Module B := C04AssembledB128.CompleteUnit.Complete.
Module Comparator := C04SymCmp128.CompleteCall.Complete.
Definition linked_A_return : C04Generated.unit_goal.test_neon_return_wit_1 := A.proof_of_test_neon_return_wit_1.
Definition linked_B_return : C04BGoal128.unit_goal.test_rvv_return_wit_1 := B.proof_of_test_rvv_return_wit_1.
Definition linked_comparator_return : C04SymGoal128.unit_goal.originals_differ_return_wit_1 := Comparator.proof_of_originals_differ_return_wit_1.
Definition linking_anchor := (linked_A_return,linked_B_return,linked_comparator_return).
Print Assumptions linking_anchor.
Require C04Witness.ActualEntry128.
Require C04Witness.Helpers.
Require C04Witness.Numerical.
Definition complete_derivation := (linking_anchor, C04Witness.ActualEntry128.actual_entry_nonempty, C04Witness.Numerical.symbolic_outputs_differ, C04Witness.Helpers.all_helper_fields).
Print Assumptions complete_derivation.
