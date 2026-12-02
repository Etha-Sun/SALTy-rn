# qs8-vcvt: multiplier pre-shift truncates to int16, and saturating to int8 before adding the output zero point loses values

**Target:** keaganchern/optimized-rvv-kernels | **Severity:** high (identity conversion with equal scales returns wrong values)

Hi, `qs8-vcvt` fails on the simplest requantisation (equal scales and zero points) and has a second, independent ordering issue.

## Affected code
`qs8-vcvt.c` (lines 19-20 of the extracted kernel source): the 7-bit shift is moved onto the multiplier and narrowed to int16, so `m = 256` becomes `256 << 7 = 32768`, truncated to `-32768`, and `m = 512` becomes 0. Lines 35-36 (tail: 52-53): `vnclip` to int8 first, then `vsadd` with the output zero point; the zero point should be added in a wider type before the final clip. TODO: confirm line numbers at HEAD.

## Environment
- Source under test: `optimized-rvv-kernels` at `80feb4564cb470de301062109b6f89db672bdf9d`; reference: XNNPACK `867d5a344790802ee067be62f572c2e2722bf6fb` (scalar kernel and the NEON kernel).
Zig 0.15.2 `-O2 -ffp-contract=off`, static musl, QEMU 8.2.2, RVV `rv64,v=true,vlen=128/256/512,elen=64,vext_spec=v1.0`. Parameters from the unmodified `xnn_init_qs8_cvt_scalar_params` (`src/microparams-init.c:1207-1226`).

## Reproducer
1. `n = 1`, `input = [1]`, zero points 0, input and output scale 1. Init gives `{izp=0, m=256, ozp=0}`.
   - Expected (XNNPACK scalar and NEON): `1`. Actual: `-1` (all VLENs).
2. Scale ratio 2 (`m = 512`), otherwise the same: expected `2`, actual `0`.
3. Saturation order: `n = 1`, `input = [127]`, `izp = -128`, `ozp = -100`, `input_scale = 255/256`, `output_scale = 1` (init `m = 255`). Expected `127` (254 - 100 = 154, then clip). Actual `27` (127 clip, then -100). This multiplier does not overflow int16, so it isolates the second cause.
The differences exceed the tester tolerance of 1 (`test/unary-ops.h:133-146`). Lengths tested: n = 1, 7, 8, 9, 64, 65, 128, 129, 256, 257, 769.
TODO: attach driver and parameter dump.

## Reachability
`xnn_create_unary_elementwise_nc` (`include/xnnpack.h:2627`), qint8 zero points in [-128,127] and finite positive normal scales accepted (`src/tensor.c:50-79,318-344`); path `src/operators/unary-elementwise-nc.c:316-358` to `src/operator-run.c:1357-1366`.

## Suggested fix
Do not pre-shift the multiplier into int16; keep the 7-bit shift on the 16-bit input difference, use `izp - x` with the negated multiplier and a rounding fractional multiply, add the output zero point on the 16-bit result (`vsadd`), then narrow to int8. Alternative: exact 32-bit multiply with a rounding shift right by 8. Both change the instruction sequence; cost not measured. Must cover m = 1/255/256/512/32768 and extreme zero points (m = 32768 also has a signed-left-shift hazard after the int16 narrowing). Patch: TODO (not written yet).
