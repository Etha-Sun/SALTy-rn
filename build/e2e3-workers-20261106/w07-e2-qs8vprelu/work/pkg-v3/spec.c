/* qs8-vprelu: A = impl/qs8-vprelu-avx2-u16.c (x86 AVX2), B = target/qs8-vprelu-rvv-u1v.c (RVV, frozen target); both unmodified.
 * Review scope: input domain (Require), observation (Ensure + spec/observation.v), call sequence.
 *   Require: 0 < batch <= INT64_MAX; input_a / input_b are readable for batch + 16 bytes (the AVX2 kernel is XNN_OOB_READS:
 *            its tail iteration loads a full 16-byte block, so up to 15 bytes past the end are read; the bytes beyond `batch`
 *            are arbitrary and must not influence the result); both outputs are distinct writable buffers of `batch` bytes
 *            with arbitrary initial content; one params struct shared by both kernels (read-only, restored on exit);
 *            every int32 zero point / min / max / float multiplier (NaN, Inf, denormal included) is allowed,
 *            except the candidate condition C-010 below (no int32 overflow in the shared scalar prelude).
 *   Ensure : the two outputs are related by outputs_related (spec/observation.v: byte-wise equality).
 * The callees' contracts are in proof/bridge/bridge.c; intrinsics come from the shared per-ISA contract libraries
 * (ledger.json "intrinsic_contract_libraries"); proof/check.py checks the call closure.
 */
/*@ Import Coq Require Import PreluSpec.PreluSpec */
/*@ Import Coq Require Import VektoSpec.observation */
/*@ Extern Coq (CharArray::full : Z -> Z -> list Z -> Assertion)
               (CharArray::undef_full: Z -> Z -> Assertion)
               (prelu_list : Z -> Z -> Z -> fp32 -> fp32 -> Z -> Z -> list Z -> list Z -> list Z)
               (outputs_related : list Z -> list Z -> Prop) */
typedef unsigned long long size_t;
typedef signed char int8_t;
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

/* [VEKTO-C-候选] C-010 (supervisor ruling 11-07, narrowed to what the proofs use): the three int32 subtractions of the
 * scalar prelude shared by both kernels must not overflow: `mn - zpo`, `mx - zpo` (output_min/max - output_zero_point) and
 * `0x4B400000 - zpo` (= 1262485504 - zpo) lie in the int32 range; otherwise the original sources have C undefined behaviour
 * (signed overflow). No int8 range is assumed for zpa, zpb or zpo: both kernels subtract the zero points with wrapping vector
 * arithmetic and the differential tests agree for arbitrary int32 zero points. Original non-equivalence: none.
 * Basis: xnn_init_qs8_vprelu_scalar_params (microparams-init.c:937-960) always yields int8 zero points, which satisfy this. */
int equivalent(size_t batch, const int8_t* input_a, const int8_t* input_b, int8_t* out_avx, int8_t* out_rvv,
               const union xnn_qs8_vprelu_scalar_params* params)
/*@ With (zpa : Z) (zpb : Z) (zpo : Z) (pm : fp32) (nm : fp32) (rpm : fp32) (mn : Z) (mx : Z)
         (A : list Z) (B : list Z) (W1 : list Z) (W2 : list Z)
    Require 0 < batch && batch <= 9223372036854775807 &&
            input_a != 0 && input_b != 0 && out_avx != 0 && out_rvv != 0 &&
            Zlength(A) == batch + 16 && Zlength(B) == batch + 16 && Zlength(W1) == batch && Zlength(W2) == batch &&
            -2147483648 <= mn - zpo && mn - zpo <= 2147483647 && -2147483648 <= mx - zpo && mx - zpo <= 2147483647 &&
            -2147483648 <= 1262485504 - zpo && 1262485504 - zpo <= 2147483647 &&
            CharArray::full(input_a, batch + 16, A) * CharArray::full(input_b, batch + 16, B) *
            CharArray::full(out_avx, batch, W1) * CharArray::full(out_rvv, batch, W2) *
            store(&(params->scalar.input_zero_point), int, zpa) * store(&(params->scalar.slope_zero_point), int, zpb) *
            store(&(params->scalar.output_zero_point), int, zpo) * store(&(params->scalar.positive_multiplier), float, pm) *
            store(&(params->scalar.rprelu_positive_multiplier), float, rpm) * store(&(params->scalar.negative_multiplier), float, nm) *
            store(&(params->scalar.output_min), int, mn) * store(&(params->scalar.output_max), int, mx)
    Ensure exists (X : list Z) (Y : list Z), __return == 1 && outputs_related(X, Y) &&
           CharArray::full(input_a@pre, batch@pre + 16, A) * CharArray::full(input_b@pre, batch@pre + 16, B) *
           CharArray::full(out_avx@pre, batch@pre, X) * CharArray::full(out_rvv@pre, batch@pre, Y) *
           store(&(params@pre->scalar.input_zero_point), int, zpa) * store(&(params@pre->scalar.slope_zero_point), int, zpb) *
           store(&(params@pre->scalar.output_zero_point), int, zpo) * store(&(params@pre->scalar.positive_multiplier), float, pm) *
           store(&(params@pre->scalar.rprelu_positive_multiplier), float, rpm) * store(&(params@pre->scalar.negative_multiplier), float, nm) *
           store(&(params@pre->scalar.output_min), int, mn) * store(&(params@pre->scalar.output_max), int, mx) */
{
  xnn_qs8_vprelu_ukernel__avx2_u16(batch, input_a, input_b, out_avx, params);
  xnn_qs8_vprelu_ukernel__rvv_u1v(batch, input_a, input_b, out_rvv, params);
  return compare_outputs(out_avx, out_rvv, batch);
}
