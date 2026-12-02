# qs8-vlrelu: legal multiplier 32768 is narrowed to -32768, flipping the sign of the output

**Target:** keaganchern/optimized-rvv-kernels | **Severity:** high for affected parameters (output off by up to 255)

Hi, a case with the largest legal leaky-ReLU multiplier gives a wrong sign in `qs8-vlrelu`.

## Affected code
`qs8-vlrelu.c` (lines 32-33 of the extracted kernel source) narrows the multiplier to signed 16 bits, so `+32768` becomes `-32768`, but the code keeps the multiplication direction (`x - izp`, `vsmul` around line 60-63) that assumed an un-negated multiplier. The XNNPACK NEON kernel computes `izp - x` and negates the multiplier before narrowing. TODO: confirm line numbers at HEAD.

## Environment
- Source under test: `optimized-rvv-kernels` at `80feb4564cb470de301062109b6f89db672bdf9d`; reference: XNNPACK `867d5a344790802ee067be62f572c2e2722bf6fb` (scalar kernel and the NEON kernel).
Zig 0.15.2 `-O2 -ffp-contract=off`, static musl, QEMU 8.2.2, RVV `rv64,v=true,vlen=128/256/512,elen=64,vext_spec=v1.0`. Parameters come from the unmodified `xnn_init_qs8_lrelu_scalar_params` (`src/microparams-init.c:674-704`).

## Reproducer
1. `n = 1`, `input = [1]`, input/output zero point 0, `input_scale = 128`, `output_scale = 1`, `negative_slope = 0.5`. Init gives `{izp=0, pm=32768, nm=16384, ozp=0}`.
   - Expected (XNNPACK scalar and NEON): `127`. Actual: `-128` (all VLENs).
2. Negative branch: `n = 1`, `input = [-1]`, `input_scale = output_scale = 1`, `negative_slope = 128`. Init gives `{izp=0, pm=256, nm=32768, ozp=0}`.
   - Expected: `-128`. Actual: `127`.
The difference of 255 is well beyond the tester's tolerance of 1 (`test/unary-ops.h:302-328`). Checked with lengths n = 1, 7, 8, 9, 64, 65, 128, 129, 256, 257, 769.
TODO: attach driver and parameter dump.

## Reachability
Scale range [2^-8, 128] includes 128 and the positive multiplier maximum is 32768; qint8 tensor checks (`src/tensor.c:50-79,318-344`) accept these; path via `xnn_define_unary` (`src/subgraph/unary.c:372-459`) and `xnn_create_unary_elementwise_nc` (`src/operators/unary-elementwise-nc.c:316-358`) to the ukernel (`src/operator-run.c:1357-1366`) has no check excluding it.

## Suggested fix
Recreate the NEON arithmetic in every pipelined copy: compute the 16-bit difference as `izp - x`, negate positive/negative multipliers in int32 and then narrow to int16; keep the mask based on the original `x` and `izp`. Negating a legal multiplier cannot overflow int32. Cost: one extra vector negate or a reversed subtract; not measured. Patch: TODO (not written yet).
