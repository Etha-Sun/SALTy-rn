/* f32-qs8-vcvt: A = impl/src/f32-qs8-vcvt/gen/f32-qs8-vcvt-neonv8-u32.c (AArch64 NEON), B = .../f32-qs8-vcvt-rvv-u2v.c (RVV); both unmodified.
 * Review scope: input domain (Require), observation (Ensure + spec/observation.v), call sequence.
 *   Require: batch is a non-zero multiple of 4 (bytes of the float input = 4 * element count, as in XNNPACK);
 *            the input is readable for batch/4 + 4 floats (the NEON kernel is XNN_OOB_READS: its tail iteration loads whole
 *            4-float blocks, up to 3 floats past the end; the values beyond the end are arbitrary and must not influence the
 *            result); two distinct writable int8 output buffers of batch/4 bytes with arbitrary initial content;
 *            one params struct shared by both kernels (read-only, restored on exit);
 *            every float scale is allowed, the zero point is the int16 of the params struct, restricted by C-1 and the data by C-2.
 *   Ensure : the two outputs are related by outputs_related (spec/observation.v: exact element-wise equality of the int8 values).
 * The callees' contracts are in proof/bridge/bridge.c; intrinsics come from the shared per-ISA contract libraries
 * (ledger.json "intrinsic_contract_libraries"); proof/check.py checks the call closure.
 * NOT EQUIVALENT without C-1/C-2: see cex/Cex.v (NaN product: NEON 0+zp, RVV -128; zp outside [-32640,32640]: NEON saturates at 16 bit).
 */
/*@ Import Coq Require Import CvtLanes.RvvSpec */
/*@ Import Coq Require Import CvtLanes.NeonLanes */
/*@ Import Coq Require Import CvtLanes.CvtCond */
/*@ Import Coq Require Import VektoSpec.observation */
/*@ Extern Coq (FloatArray::full : Z -> Z -> list fp32 -> Assertion)
               (CharArray::full : Z -> Z -> list Z -> Assertion)
               (CharArray::undef_full: Z -> Z -> Assertion)
               (cvt_neon_list : Z -> fp32 -> list fp32 -> list Z)
               (cvt_rvv_list : Z -> fp32 -> list fp32 -> list Z)
               (no_nan_prod : fp32 -> list fp32 -> Prop)
               (outputs_related : list Z -> list Z -> Prop) */
typedef unsigned long long size_t;
typedef signed char int8_t;
typedef short int16_t;
struct xnn_f32_qs8_cvt_params {
  struct {
    float scale;
    int16_t output_zero_point;
  } scalar;
};

/* [VEKTO-C-候选] C-1: output_zero_point lies in the int8 range [-128, 127].
 *   Basis: the output tensor of an f32->qs8 conversion is a qint8 tensor; src/tensor.c:50-66 (check_zero_point, called at
 *   tensor.c:332/375/540) rejects every zero point outside [-128, 127] for xnn_datatype_qint8, and
 *   microparams-init.c:1143-1144 (xnn_init_f32_qs8_cvt_scalar_params) then stores scale = 1/output_scale (output_scale is
 *   finite, normal and positive: tensor.c:338) and the checked zero point as int16. The proof needs less
 *   (zp in [-32640, 32640], cex/Cex.v: NEON's saturating int16 add differs from RVV at zp 32641); the XNNPACK contract is used here.
 *   Original non-equivalence outside this range: kept (cex2_wide_zp).
 * [VEKTO-C-017] C-2 (input contains no NaN; user decision P-NaN, no simple fix exists): no_nan_prod(sc, A): no input element multiplied by the scale is a NaN (for the finite non-zero scale above:
 *   no NaN in the input).
 *   Basis: the operator takes float data as is and validates no input value; the two kernels disagree on a NaN element: NEON
 *   (FCVTNS: NaN -> 0, then + zp, saturating) gives sat(zp), RVV (vfmax.vf/vfmin.vf return the non-NaN operand, so the NaN is
 *   replaced by the lower clamp bound) gives -128. A NaN input has no defined quantisation in the operator contract; whether
 *   the operator should reject, or define, it is a design question left to the review.
 *   No simple fix: RVV's vfmax/vfmin ignore a NaN operand in either operand order (dev/nan_swap, logs/nan-swap.log: NaN -> -128 in both orders;
 *   min-before-max gives +127), NEON has no float clamp at all; making either kernel agree on NaN needs new compare/select or clamp instructions.
 *   Original non-equivalence: kept (cex1_nan).
 * Only the first batch/4 elements of A are read by the semantics; the 4 padding elements are unconstrained. */
int equivalent(size_t batch, const float* input, int8_t* out_neon, int8_t* out_rvv,
               const struct xnn_f32_qs8_cvt_params* params)
/*@ With (A : list fp32) (zp : Z) (sc : fp32)
    Require 0 <= batch && batch != 0 && batch % 4 == 0 && batch <= 9223372036854775807 &&
            input != 0 && out_neon != 0 && out_rvv != 0 && 0 <= input && input + 4 * ((batch >> 2) + 4) <= 2 * 9223372036854775807 + 2 &&
            Zlength(A) == (batch >> 2) + 4 &&
            -128 <= zp && zp <= 127 && no_nan_prod(sc, sublist(0, (batch >> 2), A)) &&
            FloatArray::full(input, (batch >> 2) + 4, A) *
            CharArray::undef_full(out_neon, (batch >> 2)) * CharArray::undef_full(out_rvv, (batch >> 2)) *
            store(&(params->scalar.scale), float, sc) * store(&(params->scalar.output_zero_point), short, zp)
    Ensure exists (X : list Z) (Y : list Z), __return == 1 && outputs_related(X, Y) &&
           FloatArray::full(input@pre, (batch@pre >> 2) + 4, A) *
           CharArray::full(out_neon@pre, (batch@pre >> 2), X) * CharArray::full(out_rvv@pre, (batch@pre >> 2), Y) *
           store(&(params@pre->scalar.scale), float, sc) * store(&(params@pre->scalar.output_zero_point), short, zp) */
{
  xnn_f32_qs8_vcvt_ukernel__neonv8_u32(batch, input, out_neon, params);
  xnn_f32_qs8_vcvt_ukernel__rvv_u2v(batch, input, out_rvv, params);
  return compare_outputs(out_neon, out_rvv, batch >> 2);
}
