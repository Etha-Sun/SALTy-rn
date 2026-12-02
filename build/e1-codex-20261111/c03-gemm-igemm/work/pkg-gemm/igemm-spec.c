/* IGEMM public contract target; actual Cbody/caller closure remains required. */
#ifndef VEKTO_VLEN
#define VEKTO_VLEN 128
#endif
#if VEKTO_VLEN == 128
#define VEKTO_CAP4 16
#elif VEKTO_VLEN == 256
#define VEKTO_CAP4 32
#elif VEKTO_VLEN == 512
#define VEKTO_CAP4 64
#else
#error Unsupported VLEN
#endif
typedef unsigned long long size_t;
typedef unsigned long long uintptr_t;
struct xnn_f32_minmax_params { struct { float min; float max; } scalar; };
/*@ Import Coq Require Import FloatIndirect.InputMapping C03Gemm.KernelSpec IgemmConditions */
/*@ Extern Coq (input_block :: *) (input_reference :: *) */
/*@ Extern Coq
 (Zlength : {A} -> list A -> Z)
 (cons : {A} -> A -> list A -> list A)
 (vsl_ok : Z -> (Z -> Z) -> Prop)
 (input_mapping : Z -> Z -> Z -> list Z -> list input_reference -> list input_block -> Prop)
 (total_depth : Z -> list input_reference -> Z)
 (flat_inputs : list input_block -> list input_reference -> Z -> list fp32)
 (input_pool : list input_block -> Assertion)
 (igemm_nan_free : Z -> Z -> Z -> list Z -> list input_reference -> list input_block -> list fp32 -> fp32 -> fp32 -> Prop)
 (packed_wf : Z -> Z -> list fp32 -> list Z -> Prop)
 (packed_heap : Z -> Z -> Z -> list fp32 -> list Z -> Assertion)
 (output_rows : Z -> Z -> Z -> Z -> Assertion)
 (output_done : Z -> Z -> Z -> Z -> Z -> list (list fp32) -> list fp32 -> fp32 -> fp32 -> Assertion) */
/* [VEKTO-C-017b] igemm_nan_free includes every logical FMA prefix and +0 zero entries.
   [VEKTO-C-018] input_pool permits repeated input references; output is separated.
   NR8 and zero padding follow the fixed XNNPACK setup documented in cex/REACHABILITY.md.
   mr==1 makes cm_stride irrelevant to the actual active writes. */
void test_neon(size_t mr, size_t nc, size_t kc, size_t ks, const float **a,
 const float *w, float *c, size_t cm_stride, size_t cn_stride, size_t a_offset,
 const float *zero, const struct xnn_f32_minmax_params *params)
/*@ With (Entries:list Z) (Refs:list input_reference) (Blocks:list input_block)
 (W:list fp32) (M:list Z) (lo:fp32) (hi:fp32) (vf4:Z -> Z)
 Require mr==1 && 0<nc && 4<=kc && kc%4==0 && 8<=ks && ks%8==0 &&
 a_offset%4==0 && cn_stride==32 && vsl_ok(VEKTO_CAP4,vf4) &&
 a!=0 && w!=0 && c!=0 && params!=0 &&
 Zlength(Entries)==ks/8 && Zlength(Refs)==ks/8 &&
 input_mapping(kc/4,zero,a_offset,Entries,Refs,Blocks) &&
 packed_wf(nc,total_depth(kc/4,Refs),W,M) &&
 igemm_nan_free(nc,kc/4,zero,Entries,Refs,Blocks,W,lo,hi) &&
 (uintptr_t)a+ks<=18446744073709551615 &&
 (uintptr_t)c+4*nc<=18446744073709551615 &&
 (uintptr_t)w+32*((nc+7)/8)*(total_depth(kc/4,Refs)+1)<=18446744073709551615 &&
 PtrArray::full(a,ks/8,Entries) * input_pool(Blocks) *
 packed_heap(w,nc,total_depth(kc/4,Refs),W,M) * output_rows(1,c,cm_stride,nc) *
 store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi)
 Ensure PtrArray::full(a@pre,ks@pre/8,Entries) * input_pool(Blocks) *
 packed_heap(w@pre,nc@pre,total_depth(kc@pre/4,Refs),W,M) *
 output_done(1,c@pre,cm_stride@pre,nc@pre,total_depth(kc@pre/4,Refs),
 cons(flat_inputs(Blocks,Refs,kc@pre/4),nil),W,lo,hi) *
 store(&(params@pre->scalar.min),float,lo) * store(&(params@pre->scalar.max),float,hi) */;

void test_rvv(size_t mr, size_t nc, size_t kc, size_t ks, const float **a,
 const float *w, float *c, size_t cm_stride, size_t cn_stride, size_t a_offset,
 const float *zero, const struct xnn_f32_minmax_params *params)
/*@ With (Entries:list Z) (Refs:list input_reference) (Blocks:list input_block)
 (W:list fp32) (M:list Z) (lo:fp32) (hi:fp32) (vf4:Z -> Z)
 Require mr==1 && 0<nc && 4<=kc && kc%4==0 && 8<=ks && ks%8==0 &&
 a_offset%4==0 && cn_stride==32 && vsl_ok(VEKTO_CAP4,vf4) &&
 a!=0 && w!=0 && c!=0 && params!=0 &&
 Zlength(Entries)==ks/8 && Zlength(Refs)==ks/8 &&
 input_mapping(kc/4,zero,a_offset,Entries,Refs,Blocks) &&
 packed_wf(nc,total_depth(kc/4,Refs),W,M) &&
 igemm_nan_free(nc,kc/4,zero,Entries,Refs,Blocks,W,lo,hi) &&
 (uintptr_t)a+ks<=18446744073709551615 &&
 (uintptr_t)c+4*nc<=18446744073709551615 &&
 (uintptr_t)w+32*((nc+7)/8)*(total_depth(kc/4,Refs)+1)<=18446744073709551615 &&
 PtrArray::full(a,ks/8,Entries) * input_pool(Blocks) *
 packed_heap(w,nc,total_depth(kc/4,Refs),W,M) * output_rows(1,c,cm_stride,nc) *
 store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi)
 Ensure PtrArray::full(a@pre,ks@pre/8,Entries) * input_pool(Blocks) *
 packed_heap(w@pre,nc@pre,total_depth(kc@pre/4,Refs),W,M) *
 output_done(1,c@pre,cm_stride@pre,nc@pre,total_depth(kc@pre/4,Refs),
 cons(flat_inputs(Blocks,Refs,kc@pre/4),nil),W,lo,hi) *
 store(&(params@pre->scalar.min),float,lo) * store(&(params@pre->scalar.max),float,hi) */;
