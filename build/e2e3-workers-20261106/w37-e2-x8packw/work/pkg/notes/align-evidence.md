# Evidence for `[VEKTO-C-xpw-align]` (`packed_weights % 4 == 0 && extra_bytes % 4 == 0`) — x86 AVX2 `xnn_x8_packw_gemm_goi_ukernel_x8c8__avx2`

XNNPACK at `867d5a3447` (`benchmark/XNNPACK`). Paths below are relative to it.

## Where the condition is used

`src/x8-packw/gen/x8-packw-x8c8-gemm-goi-avx2.c`
- l.193 and l.352: `out = (int8_t*) ((uintptr_t) out + extra_bytes);` (after each 8-row block)
- l.234: `((uint32_t*) out)[nb] = b[nb];` — a `uint32_t` store through the `int8_t* out` of the NC-remainder block (1..7 rows) bias header.
`out` at that point is `packed_weights + (full blocks) * BLK` with `BLK = 32 + 64*ceil(kc/8) + extra_bytes`. So `out % 4 == 0` iff `packed_weights % 4 == 0` and `extra_bytes % 4 == 0` (32 and 64*… are multiples of 4). Without it the store is a misaligned `uint32_t` access (C11 6.3.2.3p7 UB; the AVX2 target tolerates it at run time, QCP's typed cell model does not).

## Who calls an `xnn_x8_packw_gemm_goi_*` function at this commit

1. **No operator or config reaches the `x8c8__avx2` variant.** `grep -rn xnn_x8_packw_gemm_goi_ukernel_x8c8__avx2 src` finds only
   - `src/x8-packw/x8-packw.inc:24` (`XNN_UKERNEL(xnn_arch_x86_avx2, xnn_x8_packw_gemm_goi_ukernel_x8c8__avx2, 8, 8, 1, 8, 1)`), `:25` (`_prfm`),
   - the generated source itself.
   The `.inc` is included by `src/xnnpack/packw.h:32` (declarations), `test/x8-packw.cc:37` and `:193`, `bench/x8-packw.cc:22`, and listed in `build_srcs.bzl:289`.
2. **Configs use other x8 packers.** `src/configs/gemm-config.c` assigns `xnn_x8_packw_gemm_goi_ukernel_x8__scalar_u2` / `x4__scalar_u2` / `x16__scalar_u2` / `x32__scalar_u2` to `f32_qc8w_gemm_config.pack_gemm_goi` (l.1940, 1948, 1983, 2012, …, 2140); the qs8 configs use `xnn_pack_qs8_gemm_goi_w` (l.4816, 5353) or `xnn_qs8_packw_*`/`xnn_qs8_to_qu8_packw_*` (l.5351, 5374). None selects an `x8c8` AVX2 packer.
3. **The only operator call site of a `pack_gemm_goi` pointer**: `src/operators/fully-connected-nc.c:330-333`
   `pack_gemm_goi_w(/*groups=*/1, output_channels, input_channels, nr, kr, sr, kernel, bias, /*scale=*/NULL, weights_ptr, nr * extra_weights_bytes, packing_params);`
   (also `batch-matrix-multiply-nc.c:120`, `dynamic-fully-connected-nc.c:117,138` obtain the pointer from the config).
   There `extra_bytes = nr * extra_weights_bytes`; `extra_weights_bytes` is `0`, `sizeof(float)` or `sizeof(float) * 2` (`fully-connected-nc.c:1061-1199`), so `extra_bytes` is a multiple of 4 whenever `nr` is an integer (it is a multiple of `nr*4`).
4. **`packed_weights` allocation (operator path):** `src/operator-utils.c:24-43` `xnn_get_pointer_to_write_weights`: `assert(aligned_weights_size % XNN_ALLOCATION_ALIGNMENT == 0)`; pointer from `weights_cache->reserve_space(...)` or `xnn_allocate_simd_memory(...)`. `XNN_ALLOCATION_ALIGNMENT` is 4 (wasm), 64 (x86, `src/xnnpack/common.h:386`), 128 (hexagon), 16 otherwise (`common.h:383-391`). With the weights cache the pointer is `cache base + offset`, the offsets are produced by `reserve_space` of aligned sizes (not audited further).
5. **Test and benchmark call sites (the only ones for this kernel):**
   - `test/packw-microkernel-tester.h:218-246` (`Test(xnn_x8_packw_gemm_goi_ukernel_fn)`): `packed_w` is `xnnpack::Buffer<int8_t, XNN_ALLOCATION_ALIGNMENT>` (64-byte aligned, `src/xnnpack/buffer.h:244-269`), `g=1`, `extra_bytes=0`.
   - `bench/packw-benchmark.h:50-65`: `packed_weights` is a 64-byte-aligned Buffer; call with `packed_weights.data() + buffer_index * batch * rounded_size` and `extra_bytes=0` (alignment of the slice requires `batch*rounded_size % 4 == 0`; `rounded_size` includes the 4-byte bias per row, not audited for all shapes).

## Reading

- Every call path that exists in the tree at this commit satisfies the condition: `extra_bytes ∈ {0} ∪ nr·{4, 8}` and a 64-byte-aligned (or 4-byte-aligned at worst) `packed_weights`. The condition is **not enforced by the kernel or its header** (`xnn_x8_packw_gemm_goi_ukernel_fn`, `src/xnnpack/microfnptr.h:636-639`, takes arbitrary `size_t extra_bytes` and `int8_t* packed_weights`).
- Because no operator reaches the AVX2 variant, the condition cannot be justified by an operator invariant; it is justified by the test/bench callers and by the API contract of the packing functions (`extra_bytes` is the per-block byte count of scale/zero-point data, always a multiple of 4 in practice). The signature decision (narrowing of the input domain) is the user's.
- The RVV/HVX targets of this package do not need it (their bias header is written by byte stores in the migrated targets; `history/target-generation.md`).
