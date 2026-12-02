# Question: NaN behaviour of several f32 operators is unspecified and differs between ISAs (vexp, vlog, rmax/rmin/rminmax, minmax gemm/dwconv/vmulcaddc). Is this intended?

**Target:** google/XNNPACK (issues) | **Severity:** low to medium, depending on the intended NaN contract (this is posed as a question, not a definite bug)

## Summary
While comparing implementations of the same operator on different ISAs, we found several cases where a NaN input gives a different result depending on the ISA, or a finite value instead of NaN. We understand maintainers have stated before that NaN behaviour of min/max is not guaranteed (google/XNNPACK#441), and we could not find a written NaN contract. We would like to know whether these cases are intentionally unspecified, and if so, whether a note in the documentation would be welcome; if not, whether the proposed small fixes are acceptable.

Common mechanism: x86 `max_ps`/`min_ps` return the second operand when either operand is NaN, scalar `a > b ? a : b` returns `b`, while NEON `vmaxq_f32` and wasm `max` propagate NaN. Code that puts the data operand first and the constant second therefore turns NaN into the constant on x86/scalar.

Environment: XNNPACK `867d5a344790802ee067be62f572c2e2722bf6fb`; x86 builds with gcc and clang, aarch64; results measured by running the kernels (HVX could not be tested). Exact compiler versions and flags: TODO.

## Findings

### 1. f32-vexp (rational-3-2 template)
`src/f32-vexp/rational-3-2.c.in:80/134/174`: `vz_prime = xnn_min_f32(xnn_max_f32(vz_prime, vm127), v128);`, data first.
- Input `0x7fc00000` (NaN): FMA3 kernel returns `+0.0`, NEON kernel returns NaN. All x86 variants (sse2, sse2fma, avx, fma3, avx512f) and the scalar fallback return `+0.0`; NEON and wasmsimd return NaN.
- Exhaustive C-level comparison over all 2^32 inputs: all differences are NaN inputs.
- Fix: swap the operands (constant first); then all vexp variants propagate NaN and all non-NaN inputs give bit-identical output (exhaustive over all 2^32 non-NaN patterns on x86).
- Tests only cover the domain `[-10, 10]` (`test/unary-ops.h:570`).

### 2. f32-vlog (rational-3-3 template)
`xnn_signed_getexp_f32` extracts the exponent with integer bit operations; for NaN and Inf the exponent field is 255, treated as 128.
- NaN input and `+Inf` input both produce `0x42b1903f` (about 88.78) on sse2, sse2fma, avx2, fma3 (div and nr), scalar, neon, wasmsimd. avx512f propagates NaN. hvx not tested.
- Registrations: `src/configs/unary-elementwise-config.c:1423-1474`. Test domain for Log is `{epsilon, 1000}`; `special_values` has no NaN/Inf.

### 3. f32 rmax/rmin/rminmax (x86 and scalar)
The accumulator is the first operand: `vmax = max(vmax, vt)`. On x86, if `vt` is NaN the second operand is returned, so NaN is dropped depending on its position.
- Over 441 (batch size, position) combinations, avx, avx512f and scalar keep NaN in only 17, sse in only 14; NEON keeps it in all 441.
- Registrations: `src/configs/reduce-config.c` lines 922, 927, 932, 936 (rmax), rmin and rminmax likewise.
- No simple operand-swap fix; we would prefer to ask what behaviour you want.

### 4. minmax clamp in f32 gemm/igemm/dwconv/vmulcaddc (sse and scalar)
- gemm/igemm sse: NaN becomes `output_max` (relu6 gives `6.0`; range (-1,1) gives `1.0`). Scalar: NaN becomes `output_min`.
- dwconv and vmulcaddc, sse and scalar: NaN becomes `output_min`.
- avx, fma3, avx512f and neon propagate NaN (constants first).
- Reachability: fully-connected and convolution pick minmax kernels whenever the output range is finite (relu, relu6, clamp) (`fully-connected-nc.c:659`, `convolution-nhwc.c:982`). Registrations: `gemm-config.c` 985-986, 1739 (sse), 698-699, 1084-1085, 1622, 1807 (scalar); `dwconv-config.c` 318, 323, 169-187; `vmulcaddc-config.c` 73, 77, 84.
- Proposed fix: constants first, `min(vmax, max(vmin, acc))`. Not yet measured. By reading only (not executed): ppmm, spmm, conv-hwc2chw, dwconv2d-chw, and wasm-x86-style `pmax` may be affected.

TODO: standalone drivers for items 2 to 4 are not attached (the records keep inputs and outputs, not driver sources).

## Reachability
NaN is accepted input at the operator level: operators filter only NaN clamp ranges, not data (random tests flush NaN to 0 in `buffer.h:973-979`, and operator Domains exclude NaN). `vunary-microkernel-tester.h:122` asserts NaN in gives NaN out, but that assertion never fires for NaN since NaN is never generated. Only vtanh and vrsqrt assert NaN to NaN in `special_values`; the other transcendental functions we tried (vsigmoid, vgelu, vsin/vcos, ...) propagate NaN.

## Suggestion
Either document that NaN results are unspecified, or apply the small fixes above (items 1 and 4) and add NaN to a few special-value tests. Happy to send patches if that direction is welcome.
