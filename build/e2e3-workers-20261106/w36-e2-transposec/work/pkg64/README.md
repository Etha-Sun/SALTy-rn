# x64-transposec package (E2-15): AVX 4x4 reuse-multi (source) versus RVV vlx4 strided-segment (target), VLEN 128/256/512

Entry point: `python3 proof/check.py --run-dir <EMPTY dir> --jobs 32` (gates g1-g12, see the docstring; writes `<run-dir>/status.json` with the full command line).

Status (11-20): the package is **ready but cannot pass yet**, by design, until two upstream items are published:
* intrinsic library **v1.7.3** (Int64 view of `_mm256_loadu_si256`; supervisor ruling 11-19, item L3): `LIBS` in `proof/x64/common.py` points at `intrinsics-v1.7.3`; g3 fails while it is missing, g11 rejects the provisional contract of `qcpo__mm256_loadu_si256` that the development unit uses (`XT_PROV=1`).
* rule tool **v1.23.7** (R17 under `--preprocessed`, item T14): g2 (flow A: shim `gcc -E` then the pinned tool with `--preprocessed`) fails with `REJECTED`; `proof/lowered/x86/` currently holds a development stand-in (route B output of the original source, never approved for packages).
After both are published: `python3 scratch/sync_pkg64.py` (XT_LIBS unset), regenerate the lowered x86 output and the ledger with `python3 scratch/mk_ledger64.py`, adapt the Coq lemmas that mention `x86_mm256_loadu_si256_i64` (`XtAvxProv.v` is replaced by the library function) and rerun.

Development runs (never a pass): `XT_LIBS=<library dir> python3 proof/check.py --run-dir runs64/tN --stages gK [--dev-reuse]` (`XT_DEV_BUDGET=<s>` stops starting new long steps; `XT_DEV_SKIP=x86` leaves the x86 unit out of g11).
Dev results with library v1.7.2 and the stand-in lowering (runs64/t2): g1 g4 g5 g6 g7 g8 g9 g10 PASS; g11 PASS for the three RVV units, x86 rejected for the provisional contract (as designed); g12: library drivers cover every AVX function used except the provisional one; the two original kernels are compared on 27072 domain cases (AVX gcc -O0/-O2 native, RVV zig cc -O0/-O2 under QEMU at VLEN 128/256/512 all print digest 4fc1deef...), and the original inequivalence at block_width = 0 is reproduced (7 of 17 edge cases differ).

Layout: `impl/` the two sources (the AVX one byte-identical to XNNPACK 867d5a34, the RVV one is the frozen new target); `spec.c`; `proof/coq/` library copies and shared Coq libraries; `x64/coq/XtLibG/` x64-specific Coq libraries (RVV and AVX); `x64/dev/{avx,rvv64}` unit generators, QCP runners, per-VC tactics; `x64/eq/` equivalence units; `proof/lowered`, `proof/bridge/contracts.json`, `proof/witness/NonEmpty.v`, `proof/x64/` helpers (common, call closure, witness, difftests); `ledger.json`.
