# Review surface

- `../spec.c`: public equivalence caller and its complete memory contract.
- `compare.c`: executable numerical-or-both-NaN comparator, also used in QEMU.
- `../proof/coq/Model.v`: planar component lists (`cm_piece`, exact RVV lane values), `cm_len` (lengths only) and `fp_eqv` (lane-wise nan_eqv).
- `../proof/coq/Observation.v`: relation checked by the C comparator.
- `../proof/coq/Witness.v`: a positive-length, zero-valued nonempty numerical case.

The RVV postcondition is the exact `cm_piece` list. The NEON postcondition is
`exists Lr Li` with `fp_eqv(Lr, cm_piece 0 ..)` and `fp_eqv(Li, cm_piece 1 ..)`
(bit-identical or both NaN, per lane). There is no condition on input values
(the former C-017b NaN-freedom condition is removed). The original NaN
bit-pattern difference remains a separate, reproduced result.
