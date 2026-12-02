# u8-vclamp: locally defined `xnn_u8_minmax_params` uses `uint8_t` fields, but XNNPACK passes `uint32_t` fields, so clamp bounds are misread

**Target:** keaganchern/optimized-rvv-kernels | **Severity:** high for drop-in use with XNNPACK (wrong output), none if the kernel is only called with its own params layout

Hi, thanks for sharing these kernels. We noticed what looks like an ABI mismatch in `u8-vclamp.c` and wanted to check with you.

## Affected code
`u8-vclamp.c` lines 7-12 define `struct xnn_u8_minmax_params { struct { uint8_t min; uint8_t max; } scalar; }`. XNNPACK (`src/xnnpack/microparams.h:142-147`) defines `uint32_t min; uint32_t max;`, and `xnn_init_qu8_clamp_scalar_params` fills that layout. Fixed commit: none yet (TODO: confirm against current HEAD).

## Environment
- Source under test: `optimized-rvv-kernels` at `80feb4564cb470de301062109b6f89db672bdf9d`; reference: XNNPACK `867d5a344790802ee067be62f572c2e2722bf6fb` (scalar kernel and the NEON kernel).
QEMU 8.2.2 (RVV, VLEN 128/256/512), Zig 0.15.2 `-O2 -ffp-contract=off`, static musl. TODO: confirm these apply to this particular run (the record states the result without the build line).

## Reproducer
Parameters initialised with XNNPACK's `xnn_init_qu8_clamp_scalar_params` (little endian), so the 8 bytes are `min` = 00 00 00 00 and `max` = 01 00 00 00.
- `batch = 1`, `x = 1`, `min = 0`, `max = 1`
- Expected (XNNPACK NEON kernel and scalar kernel): `1`
- Actual (this kernel): `0`

Explanation: the kernel reads `scalar.min` = byte 0 of the uint32 `min` (0) and `scalar.max` = byte 1 of the uint32 `min` (0 when `min < 256`), so the upper bound becomes 0 and every output is 0.
TODO: attach the driver and logs (this mismatch is easy to hide in a harness that replaces the struct with XNNPACK's definition).

## Reachability
Any caller that initialises params with XNNPACK's initialiser, i.e. normal use of the kernel as a replacement XNNPACK microkernel.

## Suggested fix
Use XNNPACK's layout and truncate explicitly after reading, as the NEON kernel does:
```c
struct xnn_u8_minmax_params { struct { uint32_t min; uint32_t max; } scalar; };
...
const uint8_t vmin = (uint8_t) params->scalar.min;
const uint8_t vmax = (uint8_t) params->scalar.max;
```
Only the scalar parameter reads change; the vector body is untouched. A fixed variant passed the QEMU comparison; TODO: attach the exact patch and measure performance (expected negligible, parameters are read outside the loop). Note: the XNNPACK NEON clamp kernel has its own tail-order issue (see the separate XNNPACK report), so compare against the scalar kernel.
