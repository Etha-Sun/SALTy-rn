# E1 c30 u8-vclamp

The original NEON A and optimized RVV Bopt are frozen in impl/. The original parameter-layout counterexample is the primary result. The supervisor-approved BOPT-001 variant changes only two parameter-field types, from uint8_t to uint32_t. The conditional comparison uses ordered byte-valued bounds (C-019), separated buffers (C-018), and batch defined input bytes followed by seven readable bytes that need not be initialized.

The read-only intrinsic library v1.7.6 and its MANIFEST are pinned in ledger.json. Its documented QCP-only alias selects the new mixed-byte vld1_u8 contract. The unchanged full-load contract remains in the library. Native differential tests execute the original intrinsic, the original generated copy helpers, and spec/compare.c.

Run from an empty output directory:

```
python3 proof/check.py --jobs 32 --run-dir /path/to/empty-run --repo /path/to/configured/repository
```

The gate rebuilds models and reliable strategies, reruns the pinned vendored lowering tool, QCP-checks both kernel bodies (RVV VLEN 128/256/512), checks exact callee contracts and mutations, scans for B1, proves every generated obligation, assembles checked VC modules, audits their assumptions, and reruns original/variant/lowering/intrinsic differential tests and negative controls. The comparison and concrete C witness are checked for all three VLEN profiles. There are no imported admitted proof stubs.

A complete successful run returns 0 with passed:true and partial:false. Any --stage selection returns 3 and cannot establish whole-kernel completion. A failed check returns 1. Commands, finite process budgets, logs and resource observations are retained in the run directory. QEMU 7.2 signal -11 permits one retry in a new directory; consecutive failures stop the gate.

Only pkg/ is needed for relocation; --repo or VEKTO_REPO_ROOT locates the configured external toolchain and pinned read-only library. Package files contain no worker-specific absolute paths. Historical development logs and stronger initialized-padding prototypes outside pkg/ are not delivery evidence.
