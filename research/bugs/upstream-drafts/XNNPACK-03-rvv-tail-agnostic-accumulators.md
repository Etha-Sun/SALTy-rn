# RVV rminmax/rsum kernels update loop-carried accumulators with tail-agnostic ops, so tail lanes (including accumulated values) may be overwritten before the final reduction

**Target:** google/XNNPACK (issues) | **Severity:** medium (wrong result on hardware that sets tail elements to all ones; benign on QEMU default and on implementations that leave the tail undisturbed)

## Affected code
XNNPACK `867d5a344790802ee067be62f572c2e2722bf6fb`. Family of 8 templates, 26 generated files, 15 registered entries:

| Sub-item | Template | Generated files | Registered in `reduce-config.c` |
|---|---|---|---|
| a. rminmax s8/u8 | `src/s8-rminmax/rvv.c.in` | 6 | 6 (lines 144, 199, 256, 323, 375, 427) |
| b. rminmax f16 | `src/f16-rminmax/rvv.c.in` | 6 | 3 (783, 833, 881) |
| c. rsum f32 | `src/f32-rsum/rvv.c.in`, `f32-rsum2/rvv.c.in` | 6 | 2 (1187, 1265) |
| d. rsum f16 to f32 acc | `f16-f32acc-rsum{,2}/rvv.c.in` | 4 | 2 (676, 730) |
| e. rsum qs8/qu8 | `qs8-rsum/rvv.c.in`, `qu8-rsum/rvv.c.in` | 4 | 2 (552, 619) |

Example, `src/s8-rminmax/gen/s8-rmax-rvv-u8v.c`: the first block loads `vlmax = vsetvl(batch)` lanes into the accumulator; later blocks do `vmax = __riscv_vmax(vmax, vinput, vl);` (tail-agnostic); finally `vredmax(vmax, ..., vlmax)` reduces all `vlmax` lanes. When a later block has `vl < vlmax`, RVV 1.0 permits lanes `[vl, vlmax)` to be written with all ones, which destroys already accumulated values and feeds garbage into the reduction. (u8 rmin is affected too: all ones does not make the overwritten lane harmless, the true minimum held there is lost.) Contrast: `src/f32-rminmax/rvv.c.in` already uses `__riscv_vfmax_vv_f32m*_tu`.

## Environment
QEMU 11.1.3 (rminmax also on 7.2) with the CPU property `rvv_ta_all_1s=true` (tail-agnostic elements set to all ones), VLEN 128/256/512. With `rvv_ta_all_1s=false` (QEMU default) all results are correct, which is why the existing tests do not see it. Compiler flags: TODO (not recorded for this item).

## Reproducer
s8 rmax, `s8-rmax-rvv-u8v` (e8m8):
- VLEN = 128 (VLMAX = 128), `batch = 129`, every input byte `-128`, `output[0]` initial value `-128`
- Expected: `-128`. Actual with `rvv_ta_all_1s=true`: `-1`.
- Mismatches also found at the other two VLENs (9 mismatching configurations in total for this kernel).

Sum kernels: `n = VLMAX + 1` ones, expected sum `n`; f32 gives NaN, qs8 gives `-29` (expected `33`).

TODO: attach the standalone driver and the exact QEMU command line; per-file minimal counterexamples exist for every affected file but are not reproduced here.

## Reachability from the public API
All listed kernels are registered production kernels for RISC-V. `batch` is an arbitrary positive size and nothing excludes sizes of the form VLMAX + r. The rsum kernels are selected by the sum, mean, sum_squared operators and by the f16/f32 to qd8/qdu8 row-sum paths; any legal input with innermost reduction extent VLMAX + r triggers the pattern. Whether real silicon is affected depends on how it treats tail-agnostic elements (RVV 1.0 allows both behaviours). Which chips are affected is unknown.

## Suggested fix
Make the accumulator update tail-undisturbed. Patch for `s8-rmax-rvv-u8v.c`:
```diff
-    vmax = __riscv_vmax(vmax, vinput, vl);
+    vmax = __riscv_vmax_vv_i8m8_tu(vmax, vmax, vinput, vl);
```
The same one-line `_tu` change per template. With the fix, 0 mismatches in the same runs. Performance not measured. Not affected (checked by reading sources, may miss accumulators updated through helpers or macros): rdsum, rdminmax, raddstoreexpminusmax, dwconv2d-chw.
