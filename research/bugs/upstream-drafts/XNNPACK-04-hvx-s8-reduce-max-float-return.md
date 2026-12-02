# HVX `xnn_reduce_max_s8` returns `float` from an unsigned byte; assigning to `int8_t` is out-of-range conversion (undefined behaviour) for negative maxima

**Target:** google/XNNPACK (issues) | **Severity:** low today (compiled code happens to be correct), but undefined behaviour and a sanitizer failure

## Affected code
XNNPACK `867d5a344790802ee067be62f572c2e2722bf6fb`.
- `src/xnnpack/simd/s8-hvx.h:39-48`: `static XNN_INLINE float xnn_reduce_max_s8(xnn_simd_s8_t v)` ends with `return *((uint8_t*)&v);`. The value is the unsigned byte (0..255) converted to `float`.
- Caller `src/s8-rminmax/gen/s8-rmax-hvx-u256-acc2.c:54`: `int8_t max0 = xnn_reduce_max_s8(vmax0);`.
- For a negative maximum (byte 0x80..0xFF, float 128..255) the float to `int8_t` conversion is out of range, undefined behaviour per C11 6.3.1.4.
- Only `xnn_reduce_max_s8` is affected (s8 rmax and s8 rminmax); `xnn_reduce_min_s8` and the u8 HVX kernels are not.

## Environment
zig cc, target hexagon, `-O0` (UBSan is on by default there). Exact flags and version: TODO.

## Reproducer
`batch = 1` with `output[0] = -128` (the maximum is negative); any input whose maximum is negative triggers it. Exact input element: TODO (not recorded; the record says only that `batch=1, output[0]=-128` suffices).
- Actual under UBSan: `238 is outside the range of representable values of type 'signed char'`.
- With UBSan disabled, `-O0` and `-O1/-O2` produce the correct value via wraparound, so no wrong result is observed today.

## Reachability from the public API
Any legal s8 reduce-max or min/max input whose maximum is negative on an HVX build; XNNPACK does not exclude such inputs.

## Suggested fix
Read lane 0 as signed and return a signed type:
```c
static XNN_INLINE int8_t xnn_reduce_max_s8(xnn_simd_s8_t v) { ... return *((int8_t*)&v); }
```
(one-line change: read lane 0 as `int8_t`; return type `int8_t` or `int`). With this change there are 0 mismatches and no UBSan reports in the same runs. TODO: confirm exact diff on current HEAD.
