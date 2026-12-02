# qu8-rdsum NEON: `rows` is truncated to `int`, so `rows >= 2^31` silently skips all computation

**Target:** google/XNNPACK (issues) | **Severity:** medium for affected shapes (silently wrong result, no error); requires an input with at least 2^31 rows (about 64 GiB for 32 channels)

## Affected code
XNNPACK `867d5a344790802ee067be62f572c2e2722bf6fb`. `src/qu8-rdsum/gen/qu8-rdsum-7p7x-neon-u32.c`: the bulk loop starts with `int r = rows;`, which becomes `INT32_MIN` for `rows = 2^31`, so `while (r > 0)` is skipped. The tail path has the same pattern (`num_batches` / `r`, `rows + 251` wrap). The default AArch64 variant `qu8-rdsum-7p7x-neon-u16` has the same root cause (rows 8 gives 1, rows 2^31 gives 0, reproduced). Also check the u64 variant and the template `neon.c.in` (TODO: confirm on HEAD).

## Environment
Real NEON intrinsics, AArch64, QEMU user mode (TODO: QEMU version; same campaign used 8.2.2), Zig 0.15.2 `-O2 -ffp-contract=off`, static musl. The 2^31-row input is a sparse anonymous mmap (virtual size 68,719,476,800 bytes, only the first byte touched).

## Reproducer
- `rows = 2147483648`, `channels = 32`, `input_stride = 32`
- output: 32 `uint32_t`, all zero; `zero[64]` all zero
- input: all bytes 0 except `input[0] = 1`; allocation `(rows-1)*stride + channels + 64` bytes
- Expected (matches `test/rdsum.cc:94-108`, which sums with a `size_t` row loop): `output[0] = 1`, rest 0
- Actual: all zero (`output[0] = 0`)
- Control: `rows = 8` gives `output[0] = 1`.

TODO: attach the standalone driver source (the records keep the input description and logs, not a driver to ship).

## Reachability from the public API
`xnn_create_reduce_nd` with QU8 sum/mean (`src/operators/reduce-nd.c:537-546`; QU8 uses the older reduce interface). Input shape `[2^31, 32]`, axes `[0]`. `xnn_normalize_reduction` (`src/normalization.c:284-375`) keeps the dimension (checked by compiling and running the unmodified normalization code: `nd=2 axes=1 axis0=0 shape=2147483648,32`). Reshape (`:153-222`) has no INT_MAX bound on dimensions; the large value ends up in `context.channels` (`:318`) and is passed as `rows` in `src/operator-run.c:1476-1501`, which does not split rows into sub-calls. Config selection: `src/configs/reduce-config.c:574-575` (32-bit ARM NEON picks u32) and `:584-585` (AArch64 picks u16). This is a source-level path audit plus standalone execution of the microkernel; the full operator was not run end to end.

## Suggested fix
Use `size_t` for the row counters. The fixed kernel changes three lines: the bulk `int r = rows;` becomes `size_t r = rows;`, and in the tail the `num_batches` and `r` declarations become `size_t` (keep the inner `current_batch` as `int`; it is bounded by 252 and subtracts 7 each step, so `size_t` would underflow). With this change both rows 8 and the 2^31 case return 1. TODO: regenerate the exact diff against upstream HEAD and the template `neon.c.in`; performance not measured. The scalar QU8 kernel also uses `int r`; not tested.
