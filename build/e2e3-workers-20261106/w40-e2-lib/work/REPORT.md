# W40 report: intrinsics v1.7.0 (E2 additions)

## Conclusion (2026-11-14)
**Complete.** Package `work/intrinsics-v1.7.0/` (rebased onto the published v1.6.7, regenerated `SHA256SUMS`, 424 files): the full library gate from an empty
directory passes: `gate/run-gates.sh intrinsics-v1.7.0 final-run` -> `x86=0 common=0 common170=0 rvvhvx=0` (run from `work/`, run root `work/final-run`, log
`logs/final-gates.log`, `final-run/rc.txt`, `final-run/commands.txt`, per-gate `status.json`). The v1.6.x common gate now passes with the v1.6.7 libm repin.
Not delivered / needs a ruling: `unaligned_store_u64` (does not exist in XNNPACK, refused) and HVX `vdelta/vrdelta/valign` (not implemented as the requester asked; probe: they
execute on v67 and v73 and match plain byte models on 703 cases). Not run: the NEON gate (NEON files are untouched, byte-identical to v1.6.7).

## Environment note
v1.6.7 appeared at the published path during the work; the package was rebased onto it (only `common/check.py`, `common/ledger-v165.json`, `common/LIBM-REPIN-v167.md` copied). Before that the
v1.6.6 common gate stopped with `pin tool libm` (glibc upgrade); I did not edit the pin.

## Evidence
| what | command (from `work/`) | rc | where |
|---|---|---|---|
| FINAL: all four gates from an empty run root | `intrinsics-v1.7.0/gate/run-gates.sh intrinsics-v1.7.0 final-run` (runs the four commands in `final-run/commands.txt`, each `--jobs 32`) | 0 | `final-run/{x86,common,common170,rvvhvx}/status.json`, logs in `final-run/logs/` |
| x86 gate counts | 113 register ops, 43158 cases, 321048 observations (6 builds); 4080 memory cases (guard pages); 220 cross-check lemmas of the approved packages still compile | 0 | `final-run/x86/status.json` |
| RVV+HVX gate | 27 PASS; RVV VLEN 128/256/512: 213331 / 196881 / 163759 cases on 317 ops, QEMU 7.2 = 11.1.3 = all-ones tail; HVX gate included | 0 | `final-run/rvvhvx/status.json` |
| baseline v1.6.6 x86 gate in this environment (before changes) | `ws-base/x86ws/lib/x86/check.py` | 0 | `logs/base-x86.log` |
| no drift | `SHA256SUMS` regenerated from the package after the final run equals the file | - | `scratch/sums_final.txt` |

## Compatibility with v1.6.6
x86: `gate/x86-tools/compat_check.py` (gate G1b) with the v1.6.6 files in `x86/baseline-v166/`: no baseline line of `X86Base.v`/`X86Lib.v`/`X86Range.v` is changed
(additions only); under five v1.6.6 macro configurations every baseline declaration block (111) and all 116 baseline Extern entries occur verbatim in the new header.
The byte variants of `_mm_storeu_si128`, `_mm_storel_epi64`, `_mm_loadu_si128`, `_mm_load_si128` only gained `&& !defined(new flag)` in their `#if` guards.
common: `common/ledger-v170.json` pins the v1.6.6 sha256 of every old common source; `common_contracts.h` is untouched, new items are in new files.

## Items (x86 and common; RVV/HVX rows: see the fork reports)
Difftest counts: register ops = cases / observations over 6 builds (gcc, clang x -O0/-O2/-O3, `-mavx2 -mfma`); full list in `logs/x86-new-op-counts.txt`.

| requester | name | status | location | difftest |
|---|---|---|---|---|
| w33 X1 | `_mm_storeu_si128` word view | delivered (flag `VEKTO_X86_STORE_WORDS`) | `x86_contracts.h`, `x86_store_words` | 720 memory obs. (guard page, frame check); call witness `x86/witness/words.c` |
| w33 X2 | `_mm_storel_epi64` word view | delivered (same flag) | same | 720 obs.; witness |
| w33 X3 | `_mm_set1_epi32` | delivered | `gate/x86-tools/ops.py` | 150 cases / 900 obs. |
| w34 R1 | `_mm_cvtsi32_si128` | delivered | ops.py | 150 / 900 |
| w35 B1 | `_mm_extract_epi16` (imm 0..7) | delivered (also w36) | ops.py | 1200 / 7200 |
| w35 B2 | `_mm_loadu_si128`, `_mm_load_si128` mixed_full, CHAR and UCHAR | delivered (flag `VEKTO_X86_MIXED_FULL` + BYTES_CHAR/UCHAR) | `x86_mm_loadu_si128_mix_rel`, equivalence with the full form for `some_all` proved (`x86_mm_loadu_si128_mix_rel_some_all`) | 1440 obs. each (guard page; None bytes carry random garbage); witness `mixed.c` |
| w35 C | `memcpy` | delivered in common (4 cell views `VEKTO_COMMON_MEMCPY_UU/UC/CU/CC`) | `common/common_contracts_v170.h` | 450 cases x 2 builds with the real libc memcpy, frame checked; QCP call witnesses for all 4 views |
| w36 A.1 | `_mm_unpacklo/hi_epi8/16/32`, `_mm_unpacklo_epi64`, `_mm_undefined_si128`, `_mm_or_si128`, `_mm_extract_epi16`, `_mm_bsrli_si128` (imm 0..255) | delivered (undefined: no observable result, parse + QCP only) | ops.py | 150 / 900 each; bsrli 21 imms, 3150 / 18900 |
| w36 A.2 | `_mm256_maskload_pd` (byte memory, only selected 64-bit lanes read), `_mm256_unpacklo/hi_pd`, `insertf128_pd`, `permute2f128_pd` (general imm, all 256 values), `extractf128_pd`, `castpd256_pd128`, `_mm256_storeu_pd`, `_mm_storeu_pd`, `_mm_storel_pd`, `_mm256_undefined_pd`, types `__m256d/__m128d`, `qcp_copy___m256d/__m128d` | delivered | ops.py / gen_lib.py | maskload 1440 obs.; stores 720 each; register ops 150-1536 cases |
| w37 4.1 | `_mm256_unpacklo/hi_epi64`, `_mm256_permute2f128_si256` (all 256 imms), `_mm256_set1_epi64x`, `_mm256_blend_epi32` (all 256 imms) | delivered | ops.py | 150 / 900; permute2f128_si256 and blend 1536 / 9216 |
| w37 4.1 | `unaligned_load_u64` | delivered (common, byte views CHAR/UCHAR) | `common_contracts_v170.h`, `CommonLibV170.v` | 414 cases x 2 builds, ORIGINAL body executed, guard page |
| w37 4.3 | `unaligned_store_u64` | **refused**: the function does not exist in the pinned XNNPACK (`grep -rn unaligned_store_u64 src include`: no hit; `unaligned.h` has only `unaligned_load_u64`, line 107). Without an original body there is nothing to difftest; the HVX target can use `unaligned_store_u32` twice or define its own function (then a normal function to prove) | | |
| w38 | `_mm_set1_ps`, `_mm_load_ps` (16-byte aligned), `_mm_min_ps` (SSE minps semantics, NaN and +-0 covered by the special-value grid, load-folded contexts) | delivered | ops.py, gen_lib.py | set1 150 / 900; min_ps 150 / 3600; load_ps4 720 obs. |
| w39 X1, X2 | `_mm256_cvtepu8_epi32`, `_mm_packus_epi16` | delivered | ops.py | 150 / 900 each |
| w39 R1-R7 | RVV vzext_vf4_u32m4, vreinterpret u32m4->i32m4, vmax_vx_i16m2, vreinterpret i16m2->u16m2, vnclipu_wx_u8m1, vse8_v_u8m1, vmv_v_x_i32m4 (3 VLENs) | delivered | `rvv/rvv_contracts_vlen*.h`, `RvvModel.v` | see REPORT-rvv.md: 317 ops, 213331/196881/163759 cases at VLEN 128/256/512 |
| w38 | RVV vfmul_vv_f32m1, vfadd_vv_f32m1 | delivered | same | same |
| w34 R2 | RVV vreinterpret_v_u32m8_u8m8 | delivered | same | same |
| w35 A | RVV vmax_vv_i8m2, vmaxu_vv_u8m2 | delivered | same | same |
| w36 B | RVV SEW 8/16/64 LMUL 1 strided/segment family (+_ustride, +byte flavour `_bytes` for 16/64) | delivered | same | same |
| w37 4.2 | RVV vlseg8e8, vssseg8e8 (sliced resource, join lemma `rv_sliced_join8`), vle8_tu, vmv u8m1/u8m2, vse8 u8m1 | delivered (no formal link between `rv_sliced_write` and the resource; hardware-checked) | `rvv_sliced_contracts_vlen*.h`, `RvvArray.v` | same |
| w33 H1, H2 | HVX store_HVX_UVector_uint32_t; vstu_variable word view (flag `VEKTO_HVX_VSTU_WORDS`) | delivered | `hvx/hvx_contracts.h` | 128 / 992 cases on qemu v67 and v73 identical (H2 calls the original polyfill) |
| w34 R3 | HVX vstu_variable byte-pointer variant `VEKTO_HVX_VSTU_BYTEPTR` + smoke callers + README note | delivered; v1.6.6 text confirmed to stop QCP ("unsupported sizeof type 0") | hvx | semantics = old `hvx_vstu_bytes` (3656 cases) |
| w35 C | HVX byte max/min (4), Q6_Vb_vsplat_R, int8 UVector load/store, mixed_full loads (flag `VEKTO_HVX_LOAD_MIXED`, with strategies) | delivered | hvx | 624 each / 567 / 268+512 / 3644 |
| w36 C | HVX load/store UVector uint16_t, uint64_t (byte memory) | delivered | hvx | 256+256 loads, 512+512 stores |
| w36 C | HVX vdelta/vrdelta/valign | not implemented (requester: not before confirmation); probe ok on v67/v73 (703 cases) | `hvx-scratch/probe_delta.*` | - |

Not requested but needed by the gate: `x86/witness/*.c` (QCP call witnesses), `x86/difftest/DiffBase.v` additions (`mixrelb_sound`), `gate/` tooling.
HVX `vdelta/vrdelta/valign` (w36, conditional): not implemented as the requester asked; probe result, if run, is in `REPORT-hvx.md`.

## Notes for requesters
* x86 `__m256d` / `__m128d` use 32-bit cells (8 / 4 words), like all other x86 registers.
* The RVV byte flavour is reached by calling the `_bytes` names (alias header `rvv_e2_aliases.h` untested); see REPORT-rvv.md.
* HVX units need the `where idx = ..., b = ..., n = ..., S = ...` bindings and `include strategies "hvx_array.strategies"` for the mixed loads (hvx/README-v170.md).
* Details of the fork work: `REPORT-rvv.md`, `REPORT-hvx.md`.
