# E2-15 x24-transposec package (SSSE3 4x4 source versus RVV vlx1 target)

Entry point: `python3 proof/check.py --run-dir <EMPTY dir> [--jobs 32]` (gates g1..g12, see the docstring of `proof/check.py`; `status.json` in the run
directory records the full command line and every gate).

Layout (package v2): `impl/` originals (sha256 in `ledger.json`), `spec.c` (`equivalent` only), `proof/` (bridge, lowered, tool, units, witness, check.py,
Coq copies of the intrinsic library), `x24/` (Coq libraries `XtLibG*`, units, scripts, shims), `ledger.json`.

## `[VEKTO-M-local-aligned]` (user-signed 11-20)

An array declared `XNN_ALIGN(N)` / `__attribute__((aligned(N)))` is N-byte aligned.  The six tables `pos0..pos5` of the SSSE3 kernel are
`XNN_ALIGN(16) static const`; `_mm_load_si128` requires 16-byte alignment.  The proved unit carries one `qcp_assume_aligned(&posK[0], 16);` per
declaration (contract `Ensure p@pre % n@pre == 0 && emp`, text pinned in `ledger.json` under `local_aligned`).  Gate g11 checks mechanically that the
verified body equals the rule-tool output plus exactly these calls, one per `XNN_ALIGN(N) static const` declaration of the ORIGINAL source.

## Pending: tool rule R64b

The final lowering flow (`x24/shim`, XNNPACK's real `XNN_ALIGN` attribute, tool with `--local-aligned-sidefile`) is rejected by tool v1.23.8; the
development flow (`x24/shim-dev`, `XNN_ALIGN` empty) is what the committed `proof/lowered/x86` was made with and the calls are inserted by the unit
generator.  Gate g2 therefore ends PENDING and the run is NOT A PASS until the tool accepts the final flow (`REQUEST-TOOL-x24-aligned.md`).
