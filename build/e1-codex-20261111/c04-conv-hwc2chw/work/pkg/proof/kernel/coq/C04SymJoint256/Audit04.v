Require C04AAudit.Audit04.
Require C04AssembledB256.Audit04.
Definition checked_cross_unit_chunk := conj C04AAudit.Audit04.checked_chunk C04AssembledB256.Audit04.checked_chunk.
Print Assumptions checked_cross_unit_chunk.
