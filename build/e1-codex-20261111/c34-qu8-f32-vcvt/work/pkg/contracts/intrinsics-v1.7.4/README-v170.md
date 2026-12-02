# intrinsics v1.7.0 (E2 additions)

Base: published v1.6.6, copied byte for byte and then only extended. Nothing that existed in v1.6.6 changed its text or meaning:
the new memory-view variants are selected by new macros that are off by default, new contracts have new names, and every gate
checks the v1.6.6 baseline (`x86/baseline-v166/`, `common/ledger-v170.json`, the RVV/HVX baselines inside their gates).
The Codex common-library repin (v1.6.7, system libm pin only) is not included here; rebase `common/check.py` and
`common/ledger-v165.json` onto it (see REPORT.md).

## How to run the full gate

```
gate/run-gates.sh <package dir> <EMPTY run root>      # runs x86, common (v1.6.x), common170, rvvhvx in parallel
gate/mk_sums.sh <package dir>                         # regenerates SHA256SUMS
```

`gate/` holds the tool snapshots the gates need (`x86-tools/` = the x86 generator and checkers, `rvv-tools/`, the two inventories,
`rvv-check.py` = the RVV+HVX entry), so the package is self-contained apart from the pinned external tools
(`/srv/home/yuechunsun/tools/lean/.local/qcp`, zig, qemu, XNNPACK at `867d5a34`).

## x86 additions (generator: `gate/x86-tools/ops.py`, `gen_lib.py`; output `x86/X86Lib.v`, `x86/x86_contracts.h`, `x86/ops.json`)

32-bit-cell register model as before. New register types `__m256d` / `__m128d` (`unsigned int s[8]` / `s[4]`, 2 words per double)
and `qcp_copy___m256d` / `qcp_copy___m128d`.

| macro | effect |
|---|---|
| `VEKTO_X86_STORE_WORDS` | `_mm_storeu_si128` and `_mm_storel_epi64` get a 32-bit-word memory view (`UIntArray`, cell j = lane j) instead of the byte variants |
| `VEKTO_X86_MIXED_FULL` (with `VEKTO_X86_BYTES_CHAR` or `_UCHAR`) | `_mm_loadu_si128` and `_mm_load_si128` get the partially initialised window form: `CharArray/UCharArray::mixed_full(b, n, S)`, result `exists R, x86_mm_loadu_si128_mix_rel(i, S, R)`: a byte position with `Some v` is exact (`v mod 256`), a `None` position is an arbitrary byte (same convention as the NEON v1.5 `mixed_full` loads; `some_all` / `some_pre` are defined in `X86Base.v`). With `S = some_all T` the relation is equivalent to the full-form function (`x86_mm_loadu_si128_mix_rel_some_all`). |

New contracts without a flag: see REPORT.md (table).

## common additions (`common/common_contracts_v170.h`, `CommonLibV170.v`, `gen_common_v170.py`, `check_v170.py`, `ledger-v170.json`)

`unaligned_load_u64` (byte view, `VEKTO_COMMON_BYTES_CHAR` / `_UCHAR`, original XNNPACK body executed by the difftest) and libc `memcpy`
(`VEKTO_COMMON_MEMCPY_UU` / `_UC` / `_CU` / `_CC`: first letter = destination cells, second = source cells; U = `unsigned char`, C = `char`).
`unaligned_store_u64` was requested but does not exist in the pinned XNNPACK (`grep` over `src/` and `include/`: no hit; only
`unaligned_load_u64` at `src/xnnpack/unaligned.h:107`), so it is refused.

## RVV additions (`rvv/`, details in the work report REPORT-rvv.md)

86 new provider contracts at VLEN 128/256/512 (w39 qu8 chain, w38 f32m1 mul/add, w34 u32m8->u8m8 reinterpret, w35 i8m2/u8m2 max, w36 SEW 8/16/64 LMUL 1
strided/segment family with `_ustride`, w37 vlseg8e8 / vssseg8e8 with the sliced resource `rv_sliced_*` and the join lemma `rv_sliced_join8`).
The optional headers `rvv_sliced_contracts_vlen*.h` and `rvv_e2_aliases.h` are appended like the v1.6.6 sparse headers. `rvv/v170_baseline.json` pins the old text.

## HVX additions (`hvx/`, see `hvx/README-v170.md`)

Flags `VEKTO_HVX_VSTU_WORDS`, `VEKTO_HVX_VSTU_BYTEPTR`, `VEKTO_HVX_LOAD_MIXED`; new contracts for uint32/uint16/uint64/int8 UVector load/store, byte max/min,
`Q6_Vb_vsplat_R`; `hvx/hvx_v166_baseline.json` pins the old text. `vdelta/vrdelta/valign` are NOT implemented (waiting for the requester).
