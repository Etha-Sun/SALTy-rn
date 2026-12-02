#define NEON_TYPES_H
#include "neon_contracts.h"
/*@ Import Coq Require Import FloatIndirect.InputMapping C03Gemm.RowsHeap IgemmCursor */
/*@ Extern Coq (input_block :: *) (input_reference :: *) */
/*@ Extern Coq
 (ig_cursor : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (Zlength : {A} -> list A -> Z) (Znth : {A} -> Z -> list A -> A -> A)
 (selected_address : Z -> Z -> Z -> Z)
 (input_mapping : Z -> Z -> Z -> list Z -> list input_reference -> list input_block -> Prop)
 (input_pool : list input_block -> Assertion)
 (input_address : list input_block -> list input_reference -> Z -> Z)
 (input_window : list input_block -> list input_reference -> Z -> Z -> list fp32)
 (input_window_frame : list input_block -> list input_reference -> Z -> Z -> Assertion)
 (output_rows : Z -> Z -> Z -> Z -> Assertion)
 (output_window_frame : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Assertion) */
/*@ include strategies "exact_array.strategies" */
/*@ include strategies "neon_array.strategies" */
void test_neon(
    size_t mr,
    size_t nc,
    size_t kc,
    size_t ks,
    const float** restrict a,
    const float* restrict w,
    float* restrict c,
    size_t cm_stride,
    size_t cn_stride,
    size_t a_offset,
    const float* zero,
    const struct xnn_f32_minmax_params* restrict params)
/*@ With (MR:Z) (N:Z) (KC:Z) (KS:Z) (BA:Z) (BW:Z) (BC:Z) (SC:Z) (CN:Z) (OF:Z) (ZE:Z) (BP:Z) (Entries:list Z) (Refs:list input_reference) (Blocks:list input_block) (Weights:list fp32) (lo:fp32) (hi:fp32) Require mr==MR && nc==N && kc==KC && ks==KS && a==BA && w==BW && c==BC && cm_stride==SC && cn_stride==CN && a_offset==OF && zero==ZE && params==BP && mr==MR && MR==1 && kc==KC && ks==KS && c==BC && cm_stride==SC && cn_stride==CN && CN==32 && a_offset==OF && zero==ZE && params==BP && 0<N && 4<=KC && KC%4==0 && 8<=KS && KS%8==0 && 0<=OF && OF%4==0 && 0<BA && 0<BW && 0<BC && 0<BP && Zlength(Entries)==(KS/8) && Zlength(Refs)==(KS/8) && input_mapping((KC/4),ZE,OF,Entries,Refs,Blocks) && BA+KS<=18446744073709551615 && BC+4*N<=18446744073709551615 && BW+4*(8*((N+7)/8)*((KS/8)*(KC/4)+1))<=18446744073709551615 && input_pool(Blocks) * PtrArray::full(BA,(KS/8),Entries) * FloatArray::full(BW,(8*((N+7)/8)*((KS/8)*(KC/4)+1)),Weights) * output_rows(1,BC,SC,N) * store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) Ensure input_pool(Blocks) * PtrArray::full(BA,(KS/8),Entries) * FloatArray::full(BW,(8*((N+7)/8)*((KS/8)*(KC/4)+1)),Weights) * output_rows(1,BC,SC,N) * store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) */
{
  qcp_assert(mr != 0);
  qcp_assert(mr <= 1);
  qcp_assert(nc != 0);
  qcp_assert(kc != 0);
  qcp_assert(kc % sizeof(float) == 0);
  qcp_assert(ks != 0);
  qcp_assert(ks % (1 * sizeof(void*)) == 0);
  qcp_assert(a_offset % sizeof(float) == 0);
  qcp_assert(a != ((void*)0));
  qcp_assert(w != ((void*)0));
  qcp_assert(c != ((void*)0));
  float* c0 = c;
/*@ nc==N && a==BA && w==BW && c0==BC && emp which implies nc==N && a==BA && w==BW && c0==BC && ig_cursor(N,(KC/4),(KS/8),BA,BW,BC,nc,a,w,c0) && emp */
  do {
/*@ 0<nc && nc<=N && ig_cursor(N,(KC/4),(KS/8),BA,BW,BC,nc,a,w,c0) && emp which implies 0<nc && nc<=N && (N-nc)%8==0 && c0==BC+4*(N-nc) && a==BA && w==BW+32*((KS/8)*(KC/4)+1)*((N-nc)/8) && emp */
    float32x4_t vacc0x0;
    qcpo_vld1q_f32(&vacc0x0, w) /*@ where base=BW, n=(8*((N+7)/8)*((KS/8)*(KC/4)+1)), m=(8*((N+7)/8)*((KS/8)*(KC/4)+1)), u=0, idx=((uintptr_t)w-(BW))/4, L=Weights */; w += 4;
    float32x4_t vacc0x1;
    qcpo_vld1q_f32(&vacc0x1, w) /*@ where base=BW, n=(8*((N+7)/8)*((KS/8)*(KC/4)+1)), m=(8*((N+7)/8)*((KS/8)*(KC/4)+1)), u=0, idx=((uintptr_t)w-(BW))/4, L=Weights */; w += 4;
    size_t p = ks;
    do {
      /*@ 0<=((KS-p)/8) && ((KS-p)/8)<(KS/8) && a==BA+8*((KS-p)/8) && PtrArray::full(BA,(KS/8),Entries) which implies 0<=((KS-p)/8) && ((KS-p)/8)<(KS/8) && a==BA+8*((KS-p)/8) && PtrArray::missing_i(BA,((KS-p)/8),0,(KS/8),Entries) * store(a+0,float*,Znth(((KS-p)/8),Entries,0)) */
/*@ input_mapping((KC/4),ZE,OF,Entries,Refs,Blocks) && 0<=((KS-p)/8) && ((KS-p)/8)<(KS/8) && emp which implies input_mapping((KC/4),ZE,OF,Entries,Refs,Blocks) && 0<=((KS-p)/8) && ((KS-p)/8)<(KS/8) && Znth(((KS-p)/8),Entries,0)!=0 && emp */
const float* restrict a0 = a[0];
/*@ 0<=((KS-p)/8) && ((KS-p)/8)<(KS/8) && a==BA+8*((KS-p)/8) && a0==Znth(((KS-p)/8),Entries,0) && PtrArray::missing_i(BA,((KS-p)/8),0,(KS/8),Entries) * store(a+0,float*,Znth(((KS-p)/8),Entries,0)) which implies 0<=((KS-p)/8) && ((KS-p)/8)<(KS/8) && a==BA+8*((KS-p)/8) && a0==Znth(((KS-p)/8),Entries,0) && PtrArray::full(BA,(KS/8),Entries) */
      qcp_assert(a0 != ((void*)0));
      if (a0 != zero) {
        a0 = (const float*) ((uintptr_t) a0 + a_offset);
      }
/*@ input_mapping((KC/4),ZE,OF,Entries,Refs,Blocks) && 0<=((KS-p)/8) && ((KS-p)/8)<(KS/8) && a0==selected_address(Znth(((KS-p)/8),Entries,0),ZE,OF) && input_pool(Blocks) which implies input_mapping((KC/4),ZE,OF,Entries,Refs,Blocks) && 0<=((KS-p)/8) && ((KS-p)/8)<(KS/8) && a0==input_address(Blocks,Refs,((KS-p)/8)) && FloatArray::full(input_address(Blocks,Refs,((KS-p)/8)),(KC/4),input_window(Blocks,Refs,(KC/4),((KS-p)/8))) * input_window_frame(Blocks,Refs,(KC/4),((KS-p)/8)) */
      a += 1;
      size_t k = kc;
/*@ Inv exists (V0:list Z) (V1:list Z), mr==MR && MR==1 && kc==KC && ks==KS && c==BC && cm_stride==SC && cn_stride==CN && CN==32 && a_offset==OF && zero==ZE && params==BP && 0<N && 4<=KC && KC%4==0 && 8<=KS && KS%8==0 && 0<=OF && OF%4==0 && 0<BA && 0<BW && 0<BC && 0<BP && Zlength(Entries)==(KS/8) && Zlength(Refs)==(KS/8) && input_mapping((KC/4),ZE,OF,Entries,Refs,Blocks) && BA+KS<=18446744073709551615 && BC+4*N<=18446744073709551615 && BW+4*(8*((N+7)/8)*((KS/8)*(KC/4)+1))<=18446744073709551615 && 0<nc && nc<=N && (N-nc)%8==0 && c0==BC+4*(N-nc) && 0<p && p<=KS && p%8==0 && 0<=((KS-p)/8) && ((KS-p)/8)<(KS/8) && a==BA+8*(((KS-p)/8)+1) && 0<=k && k<=KC && k%4==0 && (KC-k)%8==0 && a0==input_address(Blocks,Refs,((KS-p)/8))+KC-k && w==BW+32*((KS/8)*(KC/4)+1)*((N-nc)/8)+32+32*((KS-p)/8)*(KC/4)+8*(KC-k) && FloatArray::full(input_address(Blocks,Refs,((KS-p)/8)),(KC/4),input_window(Blocks,Refs,(KC/4),((KS-p)/8))) * input_window_frame(Blocks,Refs,(KC/4),((KS-p)/8)) * PtrArray::full(BA,(KS/8),Entries) * FloatArray::full(BW,(8*((N+7)/8)*((KS/8)*(KC/4)+1)),Weights) * output_rows(1,BC,SC,N) * store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) * UIntArray::full(vacc0x0.s,4,V0) * UIntArray::full(vacc0x1.s,4,V1) */
      for (; k >= 2 * sizeof(float); k -= 2 * sizeof(float)) {
        float32x2_t va0;
        qcpo_vld1_f32(&va0, a0) /*@ where base=input_address(Blocks,Refs,((KS-p)/8)), n=(KC/4), idx=((uintptr_t)a0-(input_address(Blocks,Refs,((KS-p)/8))))/4, L=input_window(Blocks,Refs,(KC/4),((KS-p)/8)) */; a0 += 2;
        float32x4_t vb0123c0;
        qcpo_vld1q_f32(&vb0123c0, w) /*@ where base=BW, n=(8*((N+7)/8)*((KS/8)*(KC/4)+1)), m=(8*((N+7)/8)*((KS/8)*(KC/4)+1)), u=0, idx=((uintptr_t)w-(BW))/4, L=Weights */; w += 4;
        float32x4_t vb4567c0;
        qcpo_vld1q_f32(&vb4567c0, w) /*@ where base=BW, n=(8*((N+7)/8)*((KS/8)*(KC/4)+1)), m=(8*((N+7)/8)*((KS/8)*(KC/4)+1)), u=0, idx=((uintptr_t)w-(BW))/4, L=Weights */; w += 4;
        float32x4_t va0c0;
        qcpo_vdupq_lane_f32(&va0c0, &va0, 0);
        {
          float32x4_t qcpv_t5;
          qcpo_vfmaq_f32(&qcpv_t5, &vacc0x0, &va0c0, &vb0123c0);
          qcp_copy_float32x4_t(&vacc0x0, &qcpv_t5);
        }
        {
          float32x4_t qcpv_t6;
          qcpo_vfmaq_f32(&qcpv_t6, &vacc0x1, &va0c0, &vb4567c0);
          qcp_copy_float32x4_t(&vacc0x1, &qcpv_t6);
        }
        float32x4_t vb0123c1;
        qcpo_vld1q_f32(&vb0123c1, w) /*@ where base=BW, n=(8*((N+7)/8)*((KS/8)*(KC/4)+1)), m=(8*((N+7)/8)*((KS/8)*(KC/4)+1)), u=0, idx=((uintptr_t)w-(BW))/4, L=Weights */; w += 4;
        float32x4_t vb4567c1;
        qcpo_vld1q_f32(&vb4567c1, w) /*@ where base=BW, n=(8*((N+7)/8)*((KS/8)*(KC/4)+1)), m=(8*((N+7)/8)*((KS/8)*(KC/4)+1)), u=0, idx=((uintptr_t)w-(BW))/4, L=Weights */; w += 4;
        float32x4_t va0c1;
        qcpo_vdupq_lane_f32(&va0c1, &va0, 1);
        {
          float32x4_t qcpv_t7;
          qcpo_vfmaq_f32(&qcpv_t7, &vacc0x0, &va0c1, &vb0123c1);
          qcp_copy_float32x4_t(&vacc0x0, &qcpv_t7);
        }
        {
          float32x4_t qcpv_t8;
          qcpo_vfmaq_f32(&qcpv_t8, &vacc0x1, &va0c1, &vb4567c1);
          qcp_copy_float32x4_t(&vacc0x1, &qcpv_t8);
        }
      }
      k = k;
      if (k != 0) {
        float32x4_t va0;
        qcpo_vld1q_dup_f32(&va0, a0) /*@ where base=input_address(Blocks,Refs,((KS-p)/8)), n=(KC/4), idx=((uintptr_t)a0-(input_address(Blocks,Refs,((KS-p)/8))))/4, L=input_window(Blocks,Refs,(KC/4),((KS-p)/8)) */;
        float32x4_t vb0123;
        qcpo_vld1q_f32(&vb0123, w) /*@ where base=BW, n=(8*((N+7)/8)*((KS/8)*(KC/4)+1)), m=(8*((N+7)/8)*((KS/8)*(KC/4)+1)), u=0, idx=((uintptr_t)w-(BW))/4, L=Weights */; w += 4;
        float32x4_t vb4567;
        qcpo_vld1q_f32(&vb4567, w) /*@ where base=BW, n=(8*((N+7)/8)*((KS/8)*(KC/4)+1)), m=(8*((N+7)/8)*((KS/8)*(KC/4)+1)), u=0, idx=((uintptr_t)w-(BW))/4, L=Weights */; w += 4;
        {
          float32x4_t qcpv_t9;
          qcpo_vfmaq_f32(&qcpv_t9, &vacc0x0, &va0, &vb0123);
          qcp_copy_float32x4_t(&vacc0x0, &qcpv_t9);
        }
        {
          float32x4_t qcpv_t10;
          qcpo_vfmaq_f32(&qcpv_t10, &vacc0x1, &va0, &vb4567);
          qcp_copy_float32x4_t(&vacc0x1, &qcpv_t10);
        }
      }
/*@ input_mapping((KC/4),ZE,OF,Entries,Refs,Blocks) && 0<=((KS-p)/8) && ((KS-p)/8)<(KS/8) && a0==input_address(Blocks,Refs,((KS-p)/8))+KC-k && FloatArray::full(input_address(Blocks,Refs,((KS-p)/8)),(KC/4),input_window(Blocks,Refs,(KC/4),((KS-p)/8))) * input_window_frame(Blocks,Refs,(KC/4),((KS-p)/8)) which implies input_mapping((KC/4),ZE,OF,Entries,Refs,Blocks) && 0<=((KS-p)/8) && ((KS-p)/8)<(KS/8) && a0==input_address(Blocks,Refs,((KS-p)/8))+KC-k && input_pool(Blocks) */
      p -= 1 * sizeof(void*);
    }
/*@ Inv exists (V0:list Z) (V1:list Z), mr==MR && MR==1 && kc==KC && ks==KS && c==BC && cm_stride==SC && cn_stride==CN && CN==32 && a_offset==OF && zero==ZE && params==BP && 0<N && 4<=KC && KC%4==0 && 8<=KS && KS%8==0 && 0<=OF && OF%4==0 && 0<BA && 0<BW && 0<BC && 0<BP && Zlength(Entries)==(KS/8) && Zlength(Refs)==(KS/8) && input_mapping((KC/4),ZE,OF,Entries,Refs,Blocks) && BA+KS<=18446744073709551615 && BC+4*N<=18446744073709551615 && BW+4*(8*((N+7)/8)*((KS/8)*(KC/4)+1))<=18446744073709551615 && 0<nc && nc<=N && (N-nc)%8==0 && c0==BC+4*(N-nc) && 0<=p && p<=KS && p%8==0 && a==BA+8*((KS-p)/8) && w==BW+32*((KS/8)*(KC/4)+1)*((N-nc)/8)+32+32*((KS-p)/8)*(KC/4) && input_pool(Blocks) * PtrArray::full(BA,(KS/8),Entries) * FloatArray::full(BW,(8*((N+7)/8)*((KS/8)*(KC/4)+1)),Weights) * output_rows(1,BC,SC,N) * store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) * UIntArray::full(vacc0x0.s,4,V0) * UIntArray::full(vacc0x1.s,4,V1) */
while (p != 0);
    float32x4_t vmax;
    qcpo_vdupq_n_f32(&vmax, params->scalar.max);
    {
      float32x4_t qcpv_t1;
      qcpo_vminq_f32(&qcpv_t1, &vacc0x0, &vmax);
      qcp_copy_float32x4_t(&vacc0x0, &qcpv_t1);
    }
    {
      float32x4_t qcpv_t2;
      qcpo_vminq_f32(&qcpv_t2, &vacc0x1, &vmax);
      qcp_copy_float32x4_t(&vacc0x1, &qcpv_t2);
    }
    float32x4_t vmin;
    qcpo_vdupq_n_f32(&vmin, params->scalar.min);
    {
      float32x4_t qcpv_t3;
      qcpo_vmaxq_f32(&qcpv_t3, &vacc0x0, &vmin);
      qcp_copy_float32x4_t(&vacc0x0, &qcpv_t3);
    }
    {
      float32x4_t qcpv_t4;
      qcpo_vmaxq_f32(&qcpv_t4, &vacc0x1, &vmin);
      qcp_copy_float32x4_t(&vacc0x1, &qcpv_t4);
    }
    if (nc >= 8) {
      /*@ 0<=((N-nc)) && ((N-nc))+4<=N && (uintptr_t)(c0)==BC+4*((N-nc)) && output_rows(1,BC,SC,N) which implies 0<=((N-nc)) && ((N-nc))+4<=N && (uintptr_t)(c0)==BC+4*((N-nc)) && FloatArray::undef_full(((uintptr_t)(c0)),4) * output_window_frame(1,BC,SC,N,0,((N-nc)),4) */
qcpo_vst1q_f32(c0, &vacc0x0) /*@ where m=4 */;
/*@ exists (Y:list fp32), 0<=((N-nc)) && ((N-nc))+4<=N && (uintptr_t)(c0)==BC+4*((N-nc)) && FloatArray::full(((uintptr_t)(c0)),4,Y) * output_window_frame(1,BC,SC,N,0,((N-nc)),4) which implies 0<=((N-nc)) && ((N-nc))+4<=N && (uintptr_t)(c0)==BC+4*((N-nc)) && output_rows(1,BC,SC,N) */
      /*@ 0<=((N-nc)+4) && ((N-nc)+4)+4<=N && (uintptr_t)(c0 + 4)==BC+4*((N-nc)+4) && output_rows(1,BC,SC,N) which implies 0<=((N-nc)+4) && ((N-nc)+4)+4<=N && (uintptr_t)(c0 + 4)==BC+4*((N-nc)+4) && FloatArray::undef_full(((uintptr_t)(c0 + 4)),4) * output_window_frame(1,BC,SC,N,0,((N-nc)+4),4) */
qcpo_vst1q_f32(c0 + 4, &vacc0x1) /*@ where m=4 */;
/*@ exists (Y:list fp32), 0<=((N-nc)+4) && ((N-nc)+4)+4<=N && (uintptr_t)(c0 + 4)==BC+4*((N-nc)+4) && FloatArray::full(((uintptr_t)(c0 + 4)),4,Y) * output_window_frame(1,BC,SC,N,0,((N-nc)+4),4) which implies 0<=((N-nc)+4) && ((N-nc)+4)+4<=N && (uintptr_t)(c0 + 4)==BC+4*((N-nc)+4) && output_rows(1,BC,SC,N) */
      c0 = (float*) ((uintptr_t) c0 + cn_stride);
      a = (const float**) ((uintptr_t) a - ks);
      nc -= 8;
    } else {
      if (nc & 4) {
        /*@ 0<=(N-nc) && (N-nc)+4<=N && (uintptr_t)(c0)==BC+4*(N-nc) && output_rows(1,BC,SC,N) which implies 0<=(N-nc) && (N-nc)+4<=N && (uintptr_t)(c0)==BC+4*(N-nc) && FloatArray::undef_full(((uintptr_t)(c0)),4) * output_window_frame(1,BC,SC,N,0,(N-nc),4) */
qcpo_vst1q_f32(c0, &vacc0x0) /*@ where m=4 */;
/*@ exists (Y:list fp32), 0<=(N-nc) && (N-nc)+4<=N && (uintptr_t)(c0)==BC+4*(N-nc) && FloatArray::full(((uintptr_t)(c0)),4,Y) * output_window_frame(1,BC,SC,N,0,(N-nc),4) which implies 0<=(N-nc) && (N-nc)+4<=N && (uintptr_t)(c0)==BC+4*(N-nc) && output_rows(1,BC,SC,N) */ c0 += 4;
        qcp_copy_float32x4_t(&vacc0x0, &vacc0x1);
      }
      float32x2_t vacc0;
      qcpo_vget_low_f32(&vacc0, &vacc0x0);
      if (nc & 2) {
        /*@ 0<=((N-nc)+4*(nc/4)) && ((N-nc)+4*(nc/4))+2<=N && (uintptr_t)(c0)==BC+4*((N-nc)+4*(nc/4)) && output_rows(1,BC,SC,N) which implies 0<=((N-nc)+4*(nc/4)) && ((N-nc)+4*(nc/4))+2<=N && (uintptr_t)(c0)==BC+4*((N-nc)+4*(nc/4)) && FloatArray::undef_full(((uintptr_t)(c0)),2) * output_window_frame(1,BC,SC,N,0,((N-nc)+4*(nc/4)),2) */
qcpo_vst1_f32(c0, &vacc0) /*@ where m=2 */;
/*@ exists (Y:list fp32), 0<=((N-nc)+4*(nc/4)) && ((N-nc)+4*(nc/4))+2<=N && (uintptr_t)(c0)==BC+4*((N-nc)+4*(nc/4)) && FloatArray::full(((uintptr_t)(c0)),2,Y) * output_window_frame(1,BC,SC,N,0,((N-nc)+4*(nc/4)),2) which implies 0<=((N-nc)+4*(nc/4)) && ((N-nc)+4*(nc/4))+2<=N && (uintptr_t)(c0)==BC+4*((N-nc)+4*(nc/4)) && output_rows(1,BC,SC,N) */ c0 += 2;
        qcpo_vget_high_f32(&vacc0, &vacc0x0);
      }
      if (nc & 1) {
        /*@ 0<=((N-nc)+2*(nc/2)) && ((N-nc)+2*(nc/2))+1<=N && (uintptr_t)(c0)==BC+4*((N-nc)+2*(nc/2)) && output_rows(1,BC,SC,N) which implies 0<=((N-nc)+2*(nc/2)) && ((N-nc)+2*(nc/2))+1<=N && (uintptr_t)(c0)==BC+4*((N-nc)+2*(nc/2)) && FloatArray::undef_full(((uintptr_t)(c0)),1) * output_window_frame(1,BC,SC,N,0,((N-nc)+2*(nc/2)),1) */
qcpo_vst1_lane_f32(c0, &vacc0, 0) /*@ where m=1 */;
/*@ exists (Y:list fp32), 0<=((N-nc)+2*(nc/2)) && ((N-nc)+2*(nc/2))+1<=N && (uintptr_t)(c0)==BC+4*((N-nc)+2*(nc/2)) && FloatArray::full(((uintptr_t)(c0)),1,Y) * output_window_frame(1,BC,SC,N,0,((N-nc)+2*(nc/2)),1) which implies 0<=((N-nc)+2*(nc/2)) && ((N-nc)+2*(nc/2))+1<=N && (uintptr_t)(c0)==BC+4*((N-nc)+2*(nc/2)) && output_rows(1,BC,SC,N) */
      }
      nc = 0;
    }
  }
/*@ Inv mr==MR && MR==1 && kc==KC && ks==KS && c==BC && cm_stride==SC && cn_stride==CN && CN==32 && a_offset==OF && zero==ZE && params==BP && 0<N && 4<=KC && KC%4==0 && 8<=KS && KS%8==0 && 0<=OF && OF%4==0 && 0<BA && 0<BW && 0<BC && 0<BP && Zlength(Entries)==(KS/8) && Zlength(Refs)==(KS/8) && input_mapping((KC/4),ZE,OF,Entries,Refs,Blocks) && BA+KS<=18446744073709551615 && BC+4*N<=18446744073709551615 && BW+4*(8*((N+7)/8)*((KS/8)*(KC/4)+1))<=18446744073709551615 && 0<=nc && nc<=N && ig_cursor(N,(KC/4),(KS/8),BA,BW,BC,nc,a,w,c0) && input_pool(Blocks) * PtrArray::full(BA,(KS/8),Entries) * FloatArray::full(BW,(8*((N+7)/8)*((KS/8)*(KC/4)+1)),Weights) * output_rows(1,BC,SC,N) * store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) */
while (nc != 0);
}
