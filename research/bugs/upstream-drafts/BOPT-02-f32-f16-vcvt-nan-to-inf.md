# f32-f16-vcvt: quiet and signalling NaN inputs convert to infinity (`0x7c00`) instead of NaN (`0x7e00`)

**Target:** keaganchern/optimized-rvv-kernels | **Severity:** medium (NaN silently becomes Inf)

Hi, we found a small difference from the XNNPACK reference in `f32-f16-vcvt.c` and thought you would want to know.

## Affected code
`f32-f16-vcvt.c` (both the software-pipelined main loop and the final drain). The XNNPACK scalar kernel (`src/f32-f16-vcvt/gen/f32-f16-vcvt-scalar-bitcast-u1.c:38`) defines `vnanh = 0x7e00` and selects it when `vnonsignw > vexpw_max`. The kernel under test has no such NaN path, and RVV float arithmetic canonicalises the NaN before the bit-field extraction, which then yields `0x7c00`.

## Environment
- Source under test: `optimized-rvv-kernels` at `80feb4564cb470de301062109b6f89db672bdf9d`; reference: XNNPACK `867d5a344790802ee067be62f572c2e2722bf6fb` (scalar kernel and the NEON kernel).
RVV under QEMU with `frm=0`, VLEN 128/256/512; the reference NEON kernel under AArch64 QEMU, FPCR=0. Compiler and QEMU version: TODO (not recorded in the record text).

## Reproducer
`batch = 4` bytes (one float), input bit pattern `0x7fc00000`, output one `uint16_t`; `params` unused (NULL).

| Implementation | Output |
|---|---|
| XNNPACK NEON kernel | `0x7e00` (NaN) |
| XNNPACK scalar-bitcast-u1 | `0x7e00` (NaN) |
| this kernel, VLEN 128/256/512 | `0x7c00` (Inf) |

Negative qNaN and positive/negative sNaN also give Inf. Over 65536 deterministic random bit patterns there were 287 differences, all NaN inputs.

## Reachability
`xnn_create_unary_elementwise_nc` convert path (`src/operators/unary-elementwise-nc.c:95`, `:253`, `:440`; `src/operator-run.c:1357`) passes data straight to the microkernel; NaN is not filtered. `test/vunary-microkernel-tester.h:122` expects NaN in gives NaN out.

## Suggested fix
Restore the NaN classification in both the main loop and the final drain: compute the mask from the input absolute bits (`> 0x7f800000`) and select `0x7e00` for those lanes before attaching the sign. Fixing only the tail is not enough. Not yet implemented as a patch (TODO). Performance: not measured.
