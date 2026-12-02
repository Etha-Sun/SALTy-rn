/* C03 GEMM public specification under construction. Body VC closure is required
   before this interface can be treated as an established kernel contract.
   The two declarations below share one literal contract. */
#ifndef VEKTO_VLEN
#define VEKTO_VLEN 128
#endif
#if VEKTO_VLEN == 128
#define VEKTO_CAP2 8
#define VEKTO_CAP4 16
#elif VEKTO_VLEN == 256
#define VEKTO_CAP2 16
#define VEKTO_CAP4 32
#elif VEKTO_VLEN == 512
#define VEKTO_CAP2 32
#define VEKTO_CAP4 64
#else
#error Unsupported VLEN
#endif
typedef unsigned long long size_t;
typedef unsigned long long uintptr_t;
struct xnn_f32_minmax_params { struct { float min; float max; } scalar; };
/*@ Import Coq Require Import C03Gemm.KernelSpec C03Conditions.Conditions VektoRvv.RvvModel */
/*@ Extern Coq
 (problem_nan_free : Z -> Z -> Z -> list (list fp32) -> list fp32 -> fp32 -> fp32 -> Prop)
 (vsl_ok : Z -> (Z -> Z) -> Prop)
 (cn_aligned : Z -> Z -> Prop)
 (rows_disjoint : Z -> Z -> Z -> Z -> Prop)
 (packed_wf : Z -> Z -> list fp32 -> list Z -> Prop)
 (packed_heap : Z -> Z -> Z -> list fp32 -> list Z -> Assertion)
 (input_rows : Z -> Z -> Z -> Z -> list (list fp32) -> Assertion)
 (output_rows : Z -> Z -> Z -> Z -> Assertion)
 (output_done : Z -> Z -> Z -> Z -> Z -> list (list fp32) -> list fp32 -> fp32 -> fp32 -> Assertion) */
/* [VEKTO-C-018] Separation of A/W/params/output is expressed with *.
   [VEKTO-C-029] cn_aligned(nc,cn_stride) means nc>16 -> cn_stride%4==0.
   [VEKTO-C-030] rows_disjoint covers distinct ACTIVE output rows only.
   [VEKTO-C-candidate] a_stride>=kc and %4=0, cm_stride>=4*nc and %4=0,
   cn_stride==32: XNNPACK fully-connected checks/setup at 148-163, 372-373,
   2922-2929 (pinned source and SHA: cex/row-alias-sources.json).
   These retain padded input/output strides. [VEKTO-C-017b] problem_nan_free
   explicitly constrains the active logical inputs and every sequential FMA prefix;
   no finite-only approximation is assumed. Padding is not an active output.
   The declaration is a proof target, not an established C-body contract.
   M[g] records each NR8 group's defined prefix; its remaining cells are readable
   padding. All active weights/biases are defined; padding need not be initialized.
 */
void test_neon(size_t mr, size_t nc, size_t kc, const float *a, size_t a_stride,
 const float *w, float *c, size_t cm_stride, size_t cn_stride,
 const struct xnn_f32_minmax_params *params)
/*@ With (A:list (list fp32)) (W:list fp32) (M:list Z) (lo:fp32) (hi:fp32) (vf2:Z -> Z) (vf4:Z -> Z)
 Require problem_nan_free(mr,nc,kc/4,A,W,lo,hi) && vsl_ok(VEKTO_CAP2,vf2) && vsl_ok(VEKTO_CAP4,vf4) && 1<=mr && mr<=4 && 0<nc && 4<=kc && kc%4==0 &&
 a_stride>=kc && a_stride%4==0 && cm_stride>=4*nc && cm_stride%4==0 && cn_stride==32 &&
 cn_aligned(nc,cn_stride) && rows_disjoint(mr,nc,cm_stride,cn_stride) &&
 a!=0 && w!=0 && c!=0 && params!=0 &&
 (uintptr_t)a+(mr-1)*a_stride+kc<=18446744073709551615 &&
 (uintptr_t)c+(mr-1)*cm_stride+4*nc<=18446744073709551615 &&
 (uintptr_t)w+32*((nc+7)/8)*(kc/4+1)<=18446744073709551615 &&
 packed_wf(nc,kc/4,W,M) &&
 input_rows(mr,a,a_stride,kc/4,A) * packed_heap(w,nc,kc/4,W,M) *
 output_rows(mr,c,cm_stride,nc) *
 store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi)
 Ensure input_rows(mr@pre,a@pre,a_stride@pre,kc@pre/4,A) *
 packed_heap(w@pre,nc@pre,kc@pre/4,W,M) *
 output_done(mr@pre,c@pre,cm_stride@pre,nc@pre,kc@pre/4,A,W,lo,hi) *
 store(&(params@pre->scalar.min),float,lo) * store(&(params@pre->scalar.max),float,hi) */;

void test_rvv(size_t mr, size_t nc, size_t kc, const float *a, size_t a_stride,
 const float *w, float *c, size_t cm_stride, size_t cn_stride,
 const struct xnn_f32_minmax_params *params)
/*@ With (A:list (list fp32)) (W:list fp32) (M:list Z) (lo:fp32) (hi:fp32) (vf2:Z -> Z) (vf4:Z -> Z)
 Require problem_nan_free(mr,nc,kc/4,A,W,lo,hi) && vsl_ok(VEKTO_CAP2,vf2) && vsl_ok(VEKTO_CAP4,vf4) && 1<=mr && mr<=4 && 0<nc && 4<=kc && kc%4==0 &&
 a_stride>=kc && a_stride%4==0 && cm_stride>=4*nc && cm_stride%4==0 && cn_stride==32 &&
 cn_aligned(nc,cn_stride) && rows_disjoint(mr,nc,cm_stride,cn_stride) &&
 a!=0 && w!=0 && c!=0 && params!=0 &&
 (uintptr_t)a+(mr-1)*a_stride+kc<=18446744073709551615 &&
 (uintptr_t)c+(mr-1)*cm_stride+4*nc<=18446744073709551615 &&
 (uintptr_t)w+32*((nc+7)/8)*(kc/4+1)<=18446744073709551615 &&
 packed_wf(nc,kc/4,W,M) &&
 input_rows(mr,a,a_stride,kc/4,A) * packed_heap(w,nc,kc/4,W,M) *
 output_rows(mr,c,cm_stride,nc) *
 store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi)
 Ensure input_rows(mr@pre,a@pre,a_stride@pre,kc@pre/4,A) *
 packed_heap(w@pre,nc@pre,kc@pre/4,W,M) *
 output_done(mr@pre,c@pre,cm_stride@pre,nc@pre,kc@pre/4,A,W,lo,hi) *
 store(&(params@pre->scalar.min),float,lo) * store(&(params@pre->scalar.max),float,hi) */;
