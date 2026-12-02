# s8/u8 vclamp: SIMD tail code applies min/max in the opposite order to the main loop and the reference, so results differ by element position when `min > max`

**Target:** google/XNNPACK (issues) | **Severity:** low to medium (inconsistent output within one call; needs `output_min > output_max`, which the standalone clamp path does not reject)

## Affected code
XNNPACK commit `867d5a344790802ee067be62f572c2e2722bf6fb` (2026-03-24). Still present on upstream master as of 2026-11-05 (re-check, see INDEX).

The reference semantics are `y = min(max(x, lo), hi)` (`test/unary-ops.h:176-181`, scalar kernels `src/s8-vclamp/s8-vclamp-scalar-u4.c` / `src/u8-vclamp/u8-vclamp-scalar-u4.c`, RVV kernels). The main loops of the SIMD kernels follow this order, but the remainder code computes `y = max(min(x, hi), lo)`:

| Implementation | Main loop | Tail |
|---|---|---|
| scalar, RVV (s8/u8) | max, min | max, min |
| NEON u64 (s8/u8) | max, min | **min, max** (both the 8-element loop and the final partial block) |
| SSE2 u64, SSE4.1 u64, WAsm SIMD u64 (s8/u8) | max, min | **min, max** |
| AVX512SKX u256 (s8/u8) | max, min | **min, max** |
| AVX2 u128 s8 | max, min | **min, max** |
| AVX2 u128 u8 | max, min | max, min (consistent) |

Only NEON was actually executed; the other rows come from reading the sources (order of `_max_`/`_min_` calls). TODO: confirm exact file names of each kernel and re-verify the table on current HEAD.

## Environment
- Real NEON intrinsics, AArch64 under QEMU. TODO: record QEMU version and compiler flags used for this particular run (other runs of the same campaign used Zig 0.15.2 `-O2 -ffp-contract=off`, static musl, QEMU 8.2.2).

## Reproducer
For `lo <= hi` both orders agree; with `lo > hi` the main loop yields `hi`, the tail yields `lo`.

Input to the NEON s8 clamp microkernel (tail path): `batch = 1`, `input[0] = 0`, `output_min = 1`, `output_max = 0`.
- Expected (reference `min(max(x,lo),hi)`, scalar, RVV): `0`
- Actual (NEON): `1`

TODO: attach a standalone driver (the records keep only the input values, not the driver source). Not yet tested at operator level; a `xnn_define_clamp` graph with `output_min=1, output_max=0` is the intended end-to-end check.

## Reachability from the public API
The standalone clamp path performs no `min <= max` check: `xnn_define_clamp`/`xnn_define_unary` (`src/subgraph/unary.c:394-452`, only checks that params are non-null), then `xnn_create_unary_elementwise_nc`, then `xnn_init_qs8_clamp_scalar_params` / `xnn_init_qu8_clamp_scalar_params` (`src/microparams-init.c:738-762`, asserts only on quantization params), then the microkernel (asserts only batch and pointers). Other paths do reject it: the fused-activation path via `xnn_subgraph_check_output_min_max` (`src/subgraph/validation.c:159-181`), and `xnn_init_s8_minmax_scalar_params` (`assert(output_min < output_max)`, `src/microparams-init.c:791`). Quantization is monotone (`src/xnnpack/requantization.h:217-227`), so ordered float bounds stay ordered (`<=`) after quantization.
Related: #11745 (merged; f32 average pooling rejects reversed ranges) and #11339 (not merged; adds the same check to `xnn_define_clamp`). We found no existing report of the tail-order inconsistency.

## Suggested fix
Either swap the two lines in each SIMD tail so the order is max then min (as in the main loop), or reject `min > max` in the clamp API. Minimal patch for NEON s8 (same for u8):
```diff
   if XNN_UNLIKELY(batch != 0) {
     int8x8_t vacc = vld1_s8(input); input += 8;
 
-    vacc = vmin_s8(vacc, vget_low_s8(voutput_max));
     vacc = vmax_s8(vacc, vget_low_s8(voutput_min));
+    vacc = vmin_s8(vacc, vget_low_s8(voutput_max));
```
and the identical swap in the 8-element loop. Differential check after the fix: the fixed NEON kernel matches the RVV kernel on this input (output 0). Performance impact not measured (instruction count unchanged). Other ISAs from the table need the same swap (not yet tested).
