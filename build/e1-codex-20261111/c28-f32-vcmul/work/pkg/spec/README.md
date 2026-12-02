# Review surface

- `../spec.c`: public equivalence caller and its complete memory contract.
- `compare.c`: executable numerical-or-both-NaN comparator, also used in QEMU.
- `../proof/coq/Model.v`: planar component lists and the precise C-017b predicate.
- `../proof/coq/Observation.v`: relation checked by the C comparator.
- `../proof/coq/Witness.v`: a positive-length, zero-valued nonempty numerical case.

The two kernel postconditions both give exactly the same component lists.
The restriction excluding NaN throughout the active computation is authorized
by E1-BATCH-NSV section 6; it is not claimed to follow from an operator input
filter. The original NaN bit-pattern difference remains a separate result.
