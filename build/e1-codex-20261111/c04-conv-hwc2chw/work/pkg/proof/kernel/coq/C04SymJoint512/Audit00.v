Require C04AAudit.Audit00.
Require C04AssembledB512.Audit00.
Require C04SymCmp512.CompleteCall.
Definition checked_cross_unit_chunk := conj C04AAudit.Audit00.checked_chunk (conj C04AssembledB512.Audit00.checked_chunk C04SymCmp512.CompleteCall.checked_call_unit).
Print Assumptions checked_cross_unit_chunk.
