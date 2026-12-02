# Intrinsic contract library: size and growth

Source: `build/e2e3-workers-20261106/intrinsics-v1*/<isa>/*.h` (read-only), counted by `count_intrinsics.py` (raw output `intrinsics-counts.json`).
Unit: a named contract function declaration (`void qcp_*/qcpo_*/qcp_p_*(...) /*@ Require ... Ensure ... */;`, or `Q6_*`/NEON wrapper names) found at top level of the ISA headers. RVV is counted on the VLEN=256 header set only; the VLEN=128 and VLEN=512 header sets are generated from the same generator and carry the same number of names, so the RVV column is per VLEN, not x3. `common` = XNNPACK helper contracts (e.g. floor/unaligned helpers) shared by all ISAs. Not counted: Coq model files, strategies, aliases (`*_aliases.h`), baseline-*/ snapshots.
Caveats: this is a declaration count, not a count of distinct hardware instructions (type/LMUL/memory-view variants count separately, e.g. `_i8m2` and `_u8m2`, `qcp_copy_*` struct copies); counts by regex, cross-checked with `ops.json` (x86 v1.7.6: grep 147 vs ops.json 116 entries; RVV 340 ops in `rvv_ops.json` at its baseline vs 340 counted at v1.7.0).

## Latest version: intrinsics-v1.7.6

| ISA | contracts (declared) | note |
|---|---|---|
| X86 | 147 | SSE/AVX/AVX2/FMA3 + struct copies + named wrappers |
| NEON | 207 | AArch64 NEON incl. wrappers |
| RVV | 372 | per VLEN (128/256/512 identical counts); LMUL/SEW variants separate |
| HVX | 55 | HVX 128B incl. xnn_* wrapper contracts |
| COMMON | 8 | shared helpers |
| total (RVV counted once) | 789 | |

## Growth across versions

| version | x86 | NEON | RVV (per VLEN) | HVX | common | total | delta total |
|---|---|---|---|---|---|---|---|
| v1 | 111 | 108 | 90 | 24 | 2 | 335 |  |
| v1.1 | 111 | 132 | 136 | 24 | 2 | 405 | +70 |
| v1.2 | 111 | 132 | 149 | 24 | 2 | 418 | +13 |
| v1.3 | 111 | 132 | 152 | 24 | 2 | 421 | +3 |
| v1.4 | 111 | 132 | 152 | 24 | 2 | 421 | +0 |
| v1.5 | 111 | 132 | 152 | 24 | 2 | 421 | +0 |
| v1.6 | 111 | 195 | 248 | 24 | 2 | 580 | +159 |
| v1.6.1 | 111 | 197 | 248 | 24 | 2 | 582 | +2 |
| v1.6.2 | 111 | 197 | 252 | 24 | 2 | 586 | +4 |
| v1.6.4 | 111 | 197 | 254 | 24 | 3 | 589 | +3 |
| v1.6.5 | 111 | 197 | 254 | 24 | 5 | 591 | +2 |
| v1.6.6 | 111 | 197 | 254 | 24 | 5 | 591 | +0 |
| v1.6.7 | 111 | 197 | 254 | 24 | 5 | 591 | +0 |
| v1.7.0 | 147 | 197 | 340 | 37 | 7 | 728 | +137 |
| v1.7.1 | 147 | 197 | 340 | 55 | 8 | 747 | +19 |
| v1.7.2 | 147 | 197 | 341 | 55 | 8 | 748 | +1 |
| v1.7.3 | 147 | 197 | 341 | 55 | 8 | 748 | +0 |
| v1.7.4 | 147 | 205 | 372 | 55 | 8 | 787 | +39 |
| v1.7.5 | 147 | 206 | 372 | 55 | 8 | 788 | +1 |
| v1.7.6 | 147 | 207 | 372 | 55 | 8 | 789 | +1 |

## Provenance of growth
Established from the published README files: v1.7.0 is titled "E2 additions" (base v1.6.6, nothing existing changed; library maintainer w40, requests from w33-w39); v1.7.6 only adds `qcpo_vld1_u8_mixed` (NEON). v1 is the initial unified library (w30 x86, w31 NEON, w32 RVV+HVX). The reasons for the intermediate jumps (v1.1, v1.6, v1.7.4) were not extracted: NR. Which experiment (E1/E2/E3) caused each addition is therefore NR except v1.7.0-v1.7.3 (E2 requests, per w40 brief) and v1.7.6.
Each contract is paired with a named Coq model function and a differential test (QEMU/native) per COMMON-RULES; difftest case counts per version are in the per-version README (not tabulated).
