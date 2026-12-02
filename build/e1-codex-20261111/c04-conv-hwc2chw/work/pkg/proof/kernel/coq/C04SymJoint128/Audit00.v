Require C04AAudit.Audit00.
Require C04AssembledB128.Audit00.
Require C04SymCmp128.CompleteCall.
Definition checked_cross_unit_chunk := conj C04AAudit.Audit00.checked_chunk (conj C04AssembledB128.Audit00.checked_chunk C04SymCmp128.CompleteCall.checked_call_unit).
Print Assumptions checked_cross_unit_chunk.
