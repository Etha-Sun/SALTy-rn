# E1 f32-maxpool: C-017 conditional proof package

Target: approved A_fixed (size_t remaining count and user-signed QCP007 alpha renaming) versus **original Bopt**, at RVV VLEN128/256/512, SEW32 LMUL8. Original A/Bopt NaN and large-count counterexamples remain independent primary results. The former Bopt NaN correction is withdrawn and absent from this package.

[VEKTO-C-017] requires all active input floating values and clamp parameters to be non-NaN. Padding and initial output cells remain unrestricted. Signed zero, infinities and subnormals are observed by exact bits. No ordered-bound or positive-K restriction is needed by the mathematical proof; XNNPACK's operator path independently checks bounds.

The public spec uses C-017. A retains its stronger, already proved contract without that restriction; the original Bopt contract requires C-017. Both return the same complete output-map specification including the unwritten frame. C-018 (input/output disjoint ownership), C-031 (both C calls defined, same-object pointer arithmetic and representable one-past addresses), and unified rulings 25/26 about unwritten cells remain explicit modeling premises.

Frozen originals are under impl/. The only variants are the approved A-side count patch and signed compatibility patch. No private intrinsic contracts are defined. The shared intrinsic library is pinned to v1.6.2; the package's frozen rule tool is v1.19.0. External proof/native executables are pinned in ledger.json; package-owned tool paths are relative and resolved at runtime. These external tool installations are prerequisites and are not vendored.

Run from this directory with a fresh destination:

```sh
python3 proof/check.py --jobs 32 --run-dir .runs/review-01
```

Each coqc has a 120-second outer limit and 32-GiB address-space limit; proof scripts contain no tactic-level timeout. A full success must replay original counterexamples, C017 native and lowered-copy differential tests, approved count changes, all model dependencies and assumptions, exact canonical contracts and mutants, complete main/caller interfaces, used intrinsic checks, a nonempty C017 call witness, compiler flags and B1 scanning. Partial/failed runs never return zero.

The guarantee is C-level QCP partial correctness relative to those premises and pinned intrinsic contracts/lowering. It does not establish machine-ISA refinement or a new termination theorem. Performance has not been measured. The C017 complete gate passed at .runs/c017-complete-03 (24 gates, rc=0). Copying only pkg source to /tmp/vekto-c05-c017-j8utd9r3/pkg and running from a new empty directory also passed all 24 gates, rc=0. The 607 copied sources remained byte-identical during replay. Evidence copies are in .runs/c017-relocation-evidence/. Historical repaired-pair success is not evidence for this target. A prior original QEMU7.2 command returned -11 with no output; its cause remains unassigned and all failed/successful runs are preserved.
