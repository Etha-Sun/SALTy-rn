# x8-packw-gemm-goi (x8c8): x86 AVX2 source == RVV target

Equivalence package (v2 layout) for the XNNPACK weight packer `xnn_x8_packw_gemm_goi_ukernel_x8c8__avx2` (pinned XNNPACK `867d5a34`,
`src/x8-packw/gen/x8-packw-x8c8-gemm-goi-avx2.c`, used byte for byte) and its newly written RISC-V Vector counterpart
`xnn_x8_packw_gemm_goi_ukernel_x8c8__rvv` (`impl/x8-packw-x8c8-gemm-goi-rvv.c`, checked at VLEN 128, 256 and 512).

    python3 proof/check.py --jobs 32 --run-dir <empty directory outside the package>

is the only final entry (exit code 0 iff every gate passes; `status.json` of the run directory records the full command line).
Everything is rebuilt in the run directory from a copy of the package sources.

## What is claimed

`spec.c::equivalent` runs both kernels on the same weights and bias into two packed buffers that start with the same contents and states
that the two packed buffers are related by `outputs_related` (`spec/observation.v`: equal byte for byte).  Both kernels are proved
against the same layout reference `pack_refh` (`proof/coq/PackwRef.v`, `PackwK.v`): per group, per block of 8 rows, a 32-byte bias
header, `ceil(kc/8)` tiles of 64 bytes, and `extra_bytes` that are never written.

Conditions (all in `spec.c`, listed in `ledger.json`): `[VEKTO-C-013]` equal initial buffer contents, `[VEKTO-C-018]` pairwise disjoint
regions, `[VEKTO-C-024]` no pointer wrap-around, and

* **`[VEKTO-C-xpw-align]` (signed by the user, 2026-11-20): `packed_weights % 4 == 0 && extra_bytes % 4 == 0` for the x86 source.**
  This is a restriction to the inputs on which the C source is defined, **not** a precondition that XNNPACK enforces: the NC-remainder
  block of the source stores 32-bit words through `((uint32_t*) out)[nb]` into an `int8_t` buffer, and a misaligned `uint32_t` store
  is undefined behaviour (C11 6.3.2.3p7).  No operator or config of the pinned XNNPACK uses this kernel (it is referenced only by
  `src/x8-packw/x8-packw.inc`, `test/x8-packw.cc`, `bench/x8-packw.cc`); the tests use 64-byte aligned buffers and `extra_bytes = 0`
  (`notes/align-evidence.md`).  The RVV target accesses memory byte-wise and does not need the condition; it is a conjunct of the contract
  of the x86 kernel only.

## Layout

| path | content |
|---|---|
| `impl/` | the two original kernels (x86: byte-identical to XNNPACK; RVV: the frozen target) |
| `spec.c`, `spec/observation.v` | the specification (`equivalent`, observation relation) |
| `proof/check.py`, `proof/lib/` | the gates; unit generators (`gen_unit_*.py`: only comments are added to the rule tool output), prover (`vcprove.py`), call closure and contract-equality gates, B1 scan, difftest and witness gates |
| `proof/vendor/rvv_ptr_lower/` | the rule tool (v1.23.7, pinned sha256; same file as the repository copy) |
| `proof/lowered/` | the committed output of the tool; `check.py` re-runs the tool and compares byte for byte |
| `proof/coq/` | Coq libraries: layout reference, block-step and byte-layout lemmas for RVV and x86, tactics |
| `proof/tactics/` | hand proofs (Python tables keyed by verification-condition name); every other obligation is closed by the generic tactic of its unit kind |
| `proof/strat/` | the QCP strategy rule (`[VEKTO-M strategy]`, id 22) and its soundness proof, compiled by `check.py` |
| `proof/witness/` | non-emptiness witness of the input domain of `equivalent` (one statement per VLEN) |
| `contracts/unified/` | the reviewed intrinsic contract library v1.7.2 (copied verbatim, pinned by `SHA256SUMS`) |
| `target-gen/` | differential test of the two kernels (x86 native, RVV under QEMU at three VLEN) |
| `notes/align-evidence.md` | evidence for `[VEKTO-C-xpw-align]` |
| `ledger.json` | environment premises, conditions, pins, sha256 of every file |

## Original non-equivalence

Not applicable: the RVV kernel is newly written for this migration (there is no XNNPACK RVV kernel of this layout), so there is no pair of
original kernels whose inequivalence could be reproduced.  The differential test (`target-gen/run_diff.sh`, 4356 cases per run) requires the
RVV kernel to produce byte-identical packed buffers at VLEN 128, 256 and 512.

## Trusted base

QCP 2.1.4 and Coq 8.20.1; the C model of QCP (axioms of the allowlist `proof/assumptions-allowlist.txt`); the intrinsic contract library
v1.7.2 (faithfulness evidence: differential tests against the real instructions, re-run by `check.py`, not a proof); the rule tool
(deterministic rewrite rules; pinned).  Environment premises: x86-64 little endian AVX2; RV64 little endian, VLEN 128/256/512,
vsetvl as in RVV 1.0 (three-section model, tail arbitrary).
