# Reuse and new proof work

The old f32-vcmul package supplied the planar/padding analysis and the method
for deriving 64-bit address bounds from full/undef array resources. Those
small general memory lemmas were reused; old intrinsic contracts, B0 proofs,
and historical successful runs were not imported.

The c19 f32-vadd package supplied the exact FloatLib commutativity proofs,
the observation/comparator and memory-read lemmas, comparator VC scripts,
and array strategy patterns. The c22 package supplied the proved local-field
address equality and the organization of fresh replay/assumption closure.
All reused proofs are freshly compiled for this package.

New work includes planar component models, the precise no-NaN computation
condition, two-rounding multiply/add/subtract bridges, NEON component/tail
lemmas, RVV software-pipeline block identities and loop annotations, kernel
body obligations, and the package-specific replay and differential harness.
Roughly half the preparation design was avoided through reuse; this is an
engineering estimate, not a controlled cost comparison.
