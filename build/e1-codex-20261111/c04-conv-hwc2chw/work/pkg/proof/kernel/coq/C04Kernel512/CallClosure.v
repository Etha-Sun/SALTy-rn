Require C04Assembled.CompleteUnit.
Require C04AssembledB512.CompleteUnit.
Require C04Cmp512.CompleteCall.
Module A := C04Assembled.CompleteUnit.Complete.
Module B := C04AssembledB512.CompleteUnit.Complete.
Module Comparator := C04Cmp512.CompleteCall.Complete.
Definition linked_A_return : C04Generated.unit_goal.test_neon_return_wit_1 := A.proof_of_test_neon_return_wit_1.
Definition linked_B_return : C04BGoal512.unit_goal.test_rvv_return_wit_1 := B.proof_of_test_rvv_return_wit_1.
Definition linked_comparator_return : C04CmpGoal512.unit_goal.originals_differ_return_wit_1 := Comparator.proof_of_originals_differ_return_wit_1.
Definition linking_anchor := (linked_A_return,linked_B_return,linked_comparator_return).
Print Assumptions linking_anchor.
