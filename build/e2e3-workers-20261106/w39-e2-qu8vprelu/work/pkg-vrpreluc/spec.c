/* qu8-vrpreluc: A = impl/qu8-vrpreluc-avx2-u16.c (x86 AVX2), B = target/qu8-vrpreluc-rvv-u1v.c (RVV, frozen target); both unmodified.
 * Review scope: input domain (Require), observation (Ensure + spec/observation.v), call sequence.
 *   Require: 0 < batch <= INT64_MAX; input_a is readable for batch + 16 bytes (the AVX2 kernel is XNN_OOB_READS: its tail
 *            iteration loads a full 16-byte block, so up to 15 bytes past the end are read; the bytes beyond `batch` are
 *            arbitrary and must not influence the result); input_b is exactly one readable byte (the scalar b operand);
 *            both outputs are distinct writable buffers of `batch` bytes with arbitrary initial content, distinct from the
 *            inputs [VEKTO-C-018]; one params struct shared by both kernels (read-only, restored on exit); every int32 zero
 *            point / min / max / float multiplier (NaN, Inf, denormal included) is allowed, except the candidate condition
 *            [VEKTO-C-010] below (no int32 overflow in the scalar prelude).
 *   Ensure : the two outputs are related by outputs_related (spec/observation.v: byte-wise equality).
 * The callees contracts are in dev/br/<kernel>/bridge.c; intrinsics come from the unified library intrinsics-v1.7.0
 * (ledger.json); proof/check.py checks the call closure.
 */
/*@ Import Coq Require Import PreluSpec.PreluSpec */
/*@ Import Coq Require Import VektoSpec.observation */
/*@ Import Coq Require Import VektoRvv.RvvModel */
/*@ Extern Coq (vsl_ok : Z -> (Z -> Z) -> Prop)
               (UCharArray::full : Z -> Z -> list Z -> Assertion)
               (UCharArray::undef_full: Z -> Z -> Assertion)
               (prelu_list : Z -> Z -> Z -> fp32 -> fp32 -> Z -> Z -> list Z -> list Z -> list Z)
               (preluc_list : Z -> Z -> Z -> fp32 -> fp32 -> Z -> Z -> list Z -> list Z)
               (rpreluc_list : Z -> Z -> Z -> fp32 -> fp32 -> Z -> Z -> list Z -> list Z)
               (outputs_related : list Z -> list Z -> Prop) */
typedef unsigned long long size_t;
typedef unsigned char uint8_t;
typedef int int32_t;
union xnn_qs8_vprelu_scalar_params {
  struct {
    int32_t input_zero_point;
    int32_t slope_zero_point;
    int32_t output_zero_point;
    float positive_multiplier;
    float rprelu_positive_multiplier;
    float negative_multiplier;
    int32_t output_min;
    int32_t output_max;
  } scalar;
};

/* [VEKTO-C-010] (candidate instance for qu8; supervisor-adopted for qs8, E2 W07): the int32 subtractions of the scalar prelude
 * shared by both kernels must not overflow: `mn - zpo`, `mx - zpo` (output_min/max - output_zero_point) and
 * `0x4B400000 - zpo` (= 1262485504 - zpo) lie in the int32 range; for vpreluc/vrpreluc also `(int32_t) *input_b - slope_zero_point`; otherwise the original sources
 * have C undefined behaviour (signed overflow). No uint8 range is assumed for the zero points: both kernels subtract the zero
 * points with wrapping vector arithmetic and the differential tests agree for arbitrary int32 zero points.
 * Origin: XNN_RUNTIME_ENFORCED / C undefined behaviour. Basis: xnn_init_qu8_vprelu_scalar_params (src/microparams-init.c:1027-1049)
 * fixes output_min=0 and output_max=255, and src/tensor.c:72-75 (check_zero_point) restricts quint8 zero points to [0,255].
 * Original non-equivalence: none.
 * [VEKTO-M-001] (candidate, source: XNNPACK API convention XNN_EXTRA_BYTES, include/xnnpack.h): the AVX2 kernel reads up to 15 bytes
 * past the end of input_a; modelled as readable batch + 16 bytes; the RVV target reads only `batch` bytes.
 * [VEKTO-C-018] (supervisor ruling 11-09): input and output buffers do not overlap; in-place calls are not covered. */
int equivalent(size_t batch, const uint8_t* input_a, const uint8_t* input_b, uint8_t* out_avx, uint8_t* out_rvv,
               const union xnn_qs8_vprelu_scalar_params* params)
/*@ With (zpa : Z) (zpb : Z) (zpo : Z) (pm : fp32) (nm : fp32) (rpm : fp32) (mn : Z) (mx : Z)
         (A : list Z) (b0 : Z) (vf : Z -> Z)
    Require 0 < batch && batch <= 9223372036854775807 && vsl_ok(@N@, vf) &&
            input_a != 0 && input_b != 0 && out_avx != 0 && out_rvv != 0 &&
            Zlength(A) == batch + 16 && 0 <= b0 && b0 <= 255 &&
            -2147483648 <= mn - zpo && mn - zpo <= 2147483647 && -2147483648 <= mx - zpo && mx - zpo <= 2147483647 &&
            -2147483648 <= 1262485504 - zpo && 1262485504 - zpo <= 2147483647 && -2147483648 <= b0 - zpb && b0 - zpb <= 2147483647 &&
            UCharArray::full(input_a, batch + 16, A) * store(input_b, unsigned char, b0) *
            UCharArray::undef_full(out_avx, batch) * UCharArray::undef_full(out_rvv, batch) *
            store(&(params->scalar.input_zero_point), int, zpa) * store(&(params->scalar.slope_zero_point), int, zpb) *
            store(&(params->scalar.output_zero_point), int, zpo) * store(&(params->scalar.positive_multiplier), float, pm) *
            store(&(params->scalar.rprelu_positive_multiplier), float, rpm) * store(&(params->scalar.negative_multiplier), float, nm) *
            store(&(params->scalar.output_min), int, mn) * store(&(params->scalar.output_max), int, mx)
    Ensure exists (X : list Z) (Y : list Z), __return == 1 && outputs_related(X, Y) &&
           UCharArray::full(input_a@pre, batch@pre + 16, A) * store(input_b@pre, unsigned char, b0) *
           UCharArray::full(out_avx@pre, batch@pre, X) * UCharArray::full(out_rvv@pre, batch@pre, Y) *
           store(&(params@pre->scalar.input_zero_point), int, zpa) * store(&(params@pre->scalar.slope_zero_point), int, zpb) *
            store(&(params@pre->scalar.output_zero_point), int, zpo) * store(&(params@pre->scalar.positive_multiplier), float, pm) *
            store(&(params@pre->scalar.rprelu_positive_multiplier), float, rpm) * store(&(params@pre->scalar.negative_multiplier), float, nm) *
            store(&(params@pre->scalar.output_min), int, mn) * store(&(params@pre->scalar.output_max), int, mx) */
{
  xnn_qu8_vrpreluc_ukernel__avx2_u16(batch, input_a, input_b, out_avx, params);
  xnn_qu8_vrpreluc_ukernel__rvv_u1v(batch, input_a, input_b, out_rvv, params);
  return compare_outputs(out_avx, out_rvv, batch);
}
