/* Contracts of the two kernels called by spec.c::equivalent (both specified against PreluSpec.rpreluc_list).
 * AVX2 side: input_a is readable for batch + 16 bytes (XNN_OOB_READS tail load); the result depends only on the first batch bytes.
 * RVV side: input_a of exactly batch bytes. The comparator body is proof/bridge/compare.c. */
/*@ Import Coq Require Import PreluSpec.PreluSpec */
/*@ Import Coq Require Import VektoSpec.observation */

#define XNN_OOB_READS
void xnn_qu8_vrpreluc_ukernel__avx2_u16(size_t batch, const uint8_t* input_a, const uint8_t* input_b, uint8_t* output,
                                      const union xnn_qs8_vprelu_scalar_params* restrict params) XNN_OOB_READS
/*@ With (zpa : Z) (zpb : Z) (zpo : Z) (pm : fp32) (nm : fp32) (rpm : fp32) (mn : Z) (mx : Z)
         (A : list Z) (b0 : Z)
    Require 0 < batch && batch <= 9223372036854775807 && input_a != 0 && input_b != 0 && output != 0 &&
            Zlength(A) == batch + 16 && 0 <= b0 && b0 <= 255 &&
            -2147483648 <= mn - zpo && mn - zpo <= 2147483647 && -2147483648 <= mx - zpo && mx - zpo <= 2147483647 &&
            -2147483648 <= 1262485504 - zpo && 1262485504 - zpo <= 2147483647 && -2147483648 <= b0 - zpb && b0 - zpb <= 2147483647 &&
            UCharArray::full(input_a, batch + 16, A) * store(input_b, unsigned char, b0) * UCharArray::undef_full(output, batch) *
            store(&(params->scalar.input_zero_point), int, zpa) * store(&(params->scalar.slope_zero_point), int, zpb) *
            store(&(params->scalar.output_zero_point), int, zpo) * store(&(params->scalar.positive_multiplier), float, pm) *
            store(&(params->scalar.rprelu_positive_multiplier), float, rpm) * store(&(params->scalar.negative_multiplier), float, nm) *
            store(&(params->scalar.output_min), int, mn) * store(&(params->scalar.output_max), int, mx)
    Ensure UCharArray::full(input_a@pre, batch@pre + 16, A) * store(input_b@pre, unsigned char, b0) *
           UCharArray::full(output@pre, batch@pre, rpreluc_list(zpa, b0 - zpb, zpo, rpm, nm, mn, mx, sublist(0, batch@pre, A))) *
           store(&(params@pre->scalar.input_zero_point), int, zpa) * store(&(params@pre->scalar.slope_zero_point), int, zpb) *
            store(&(params@pre->scalar.output_zero_point), int, zpo) * store(&(params@pre->scalar.positive_multiplier), float, pm) *
            store(&(params@pre->scalar.rprelu_positive_multiplier), float, rpm) * store(&(params@pre->scalar.negative_multiplier), float, nm) *
            store(&(params@pre->scalar.output_min), int, mn) * store(&(params@pre->scalar.output_max), int, mx) */;

void xnn_qu8_vrpreluc_ukernel__rvv_u1v(size_t batch, const uint8_t* input_a, const uint8_t* input_b, uint8_t* output,
                                     const union xnn_qs8_vprelu_scalar_params* restrict params)
/*@ With (zpa : Z) (zpb : Z) (zpo : Z) (pm : fp32) (nm : fp32) (rpm : fp32) (mn : Z) (mx : Z)
         (A : list Z) (b0 : Z) (vf : Z -> Z)
    Require 0 < batch && batch <= INT64_MAX && vsl_ok(@N@, vf) && input_a != 0 && input_b != 0 && output != 0 &&
            Zlength(A) == batch && 0 <= b0 && b0 <= 255 &&
            -2147483648 <= mn - zpo && mn - zpo <= 2147483647 && -2147483648 <= mx - zpo && mx - zpo <= 2147483647 &&
            -2147483648 <= 1262485504 - zpo && 1262485504 - zpo <= 2147483647 && -2147483648 <= b0 - zpb && b0 - zpb <= 2147483647 &&
            UCharArray::full(input_a, batch, A) * store(input_b, unsigned char, b0) * UCharArray::undef_full(output, batch) *
            store(&(params->scalar.input_zero_point), int, zpa) * store(&(params->scalar.slope_zero_point), int, zpb) *
            store(&(params->scalar.output_zero_point), int, zpo) * store(&(params->scalar.positive_multiplier), float, pm) *
            store(&(params->scalar.rprelu_positive_multiplier), float, rpm) * store(&(params->scalar.negative_multiplier), float, nm) *
            store(&(params->scalar.output_min), int, mn) * store(&(params->scalar.output_max), int, mx)
    Ensure UCharArray::full(input_a@pre, batch@pre, A) * store(input_b@pre, unsigned char, b0) *
           UCharArray::full(output@pre, batch@pre, rpreluc_list(zpa, b0 - zpb, zpo, rpm, nm, mn, mx, A)) *
           store(&(params@pre->scalar.input_zero_point), int, zpa) * store(&(params@pre->scalar.slope_zero_point), int, zpb) *
            store(&(params@pre->scalar.output_zero_point), int, zpo) * store(&(params@pre->scalar.positive_multiplier), float, pm) *
            store(&(params@pre->scalar.rprelu_positive_multiplier), float, rpm) * store(&(params@pre->scalar.negative_multiplier), float, nm) *
            store(&(params@pre->scalar.output_min), int, mn) * store(&(params@pre->scalar.output_max), int, mx) */;
