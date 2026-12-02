#define NEON_TYPES_H
#include "neon_contracts.h"




/*@ Import Coq Require Import C03Gemm.KernelSpec C03Gemm.ProbeGeometry C03Gemm.CursorModel C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress VektoRvv.RvvModel */
/*@ Extern Coq
 (Znth : {A} -> Z -> list A -> A -> A) (sublist : {A} -> Z -> Z -> list A -> list A)
 (vsl_ok : Z -> (Z -> Z) -> Prop) (cn_aligned : Z -> Z -> Prop) (rows_disjoint : Z -> Z -> Z -> Z -> Prop)
 (row_alias : Z -> Z -> Z) (row_data : Z -> Z -> list (list fp32) -> list fp32)
 (probe_geometry : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (cursor_state : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (input_rows : Z -> Z -> Z -> Z -> list (list fp32) -> Assertion)
 (input_except : Z -> Z -> Z -> Z -> list (list fp32) -> Z -> Assertion)
 (output_rows : Z -> Z -> Z -> Z -> Assertion)
 (output_done : Z -> Z -> Z -> Z -> Z -> list (list fp32) -> list fp32 -> fp32 -> fp32 -> Assertion)
 (packed_wf : Z -> Z -> list fp32 -> list Z -> Prop)
 (packed_heap : Z -> Z -> Z -> list fp32 -> list Z -> Assertion)
 (packed_except : Z -> Z -> Z -> list fp32 -> list Z -> Z -> Assertion)
 (uniform : Z -> (Z -> Z)) (advance : (Z -> Z) -> Z -> Z -> (Z -> Z))
 (progress_at : (Z -> Z) -> Z -> Z)
 (out_state : Z -> Z -> Z -> Z -> Z -> list (list fp32) -> list fp32 -> fp32 -> fp32 -> (Z -> Z) -> Assertion)
 (out_frame : Z -> Z -> Z -> Z -> Z -> list (list fp32) -> list fp32 -> fp32 -> fp32 -> (Z -> Z) -> Z -> Z -> Z -> Assertion)
 (acc_vec : Z -> Z -> Z -> Z -> list fp32 -> list fp32 -> list Z -> Prop)
 (result_vec : Z -> Z -> Z -> Z -> list fp32 -> list fp32 -> list Z -> fp32 -> fp32 -> Prop) */
/*@ include strategies "exact_array.strategies" */
/*@ include strategies "neon_array.strategies" */
void test_neon(
    size_t mr,
    size_t nc,
    size_t kc,
    const float* restrict a,
    size_t a_stride,
    const float* restrict w,
    float* restrict c,
    size_t cm_stride,
    size_t cn_stride,
    const struct xnn_f32_minmax_params* restrict params)

/*@ With (A:list (list fp32)) (W:list fp32) (M:list Z) (vf2:Z -> Z) (vf4:Z -> Z) (lo:fp32) (hi:fp32) (MR0:Z) (N0:Z) (KC0:Z) (SA0:Z) (SC0:Z) (BA0:Z) (BW0:Z) (BC0:Z) (BP0:Z) (AB0:Z) (CB0:Z) (AB1:Z) (CB1:Z) (AB2:Z) (CB2:Z) (AB3:Z) (CB3:Z) Require mr==MR0 && nc==N0 && kc==KC0 && a_stride==SA0 && cm_stride==SC0 && a==BA0 && w==BW0 && c==BC0 && params==BP0 && 1<=MR0 && MR0<=4 && 0<N0 && 4<=KC0 && KC0%4==0 &&
 mr==MR0 && kc==KC0 && a==BA0 && c==BC0 && params==BP0 && a_stride==SA0 && cm_stride==SC0 && cn_stride==32 &&
 SA0>=KC0 && SA0%4==0 && SC0>=4*N0 && SC0%4==0 && 0<BA0 && 0<BW0 && 0<BC0 && 0<BP0 && probe_geometry(MR0,N0,KC0,SA0,SC0,BA0,BW0,BC0,BP0) && AB0==BA0+row_alias(MR0,0)*SA0 && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && AB1==BA0+row_alias(MR0,1)*SA0 && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && AB2==BA0+row_alias(MR0,2)*SA0 && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && AB3==BA0+row_alias(MR0,3)*SA0 && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && packed_wf(N0,(KC0/4),W,M) && vsl_ok(8,vf2) && vsl_ok(16,vf4) && cn_aligned(N0,32) && rows_disjoint(MR0,N0,SC0,32) && input_rows(MR0,BA0,SA0,(KC0/4),A) * packed_heap(BW0,N0,(KC0/4),W,M) * store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) * output_rows(MR0,BC0,SC0,N0) Ensure input_rows(MR0,BA0,SA0,(KC0/4),A) * packed_heap(BW0,N0,(KC0/4),W,M) * store(&(((struct xnn_f32_minmax_params*)BP0)->scalar.min),float,lo) * store(&(((struct xnn_f32_minmax_params*)BP0)->scalar.max),float,hi) * output_done(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi) */
{
/*@ 1<=MR0 && MR0<=4 && 0<=N0 && output_rows(MR0,BC0,SC0,N0) which implies out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform(0)) */
/*@ 1<=MR0 && MR0<=4 && AB0==BA0+row_alias(MR0,0)*SA0 && CB0==BC0+row_alias(MR0,0)*SC0 && AB1==BA0+row_alias(MR0,1)*SA0 && CB1==BC0+row_alias(MR0,1)*SC0 && AB2==BA0+row_alias(MR0,2)*SA0 && CB2==BC0+row_alias(MR0,2)*SC0 && AB3==BA0+row_alias(MR0,3)*SA0 && CB3==BC0+row_alias(MR0,3)*SC0 && emp which implies ((MR0==1 && AB0==BA0+0*SA0 && CB0==BC0+0*SC0 && AB1==BA0+0*SA0 && CB1==BC0+0*SC0 && AB2==BA0+0*SA0 && CB2==BC0+0*SC0 && AB3==BA0+0*SA0 && CB3==BC0+0*SC0) || (MR0==2 && AB0==BA0+0*SA0 && CB0==BC0+0*SC0 && AB1==BA0+1*SA0 && CB1==BC0+1*SC0 && AB2==BA0+1*SA0 && CB2==BC0+1*SC0 && AB3==BA0+1*SA0 && CB3==BC0+1*SC0) || (MR0==3 && AB0==BA0+0*SA0 && CB0==BC0+0*SC0 && AB1==BA0+1*SA0 && CB1==BC0+1*SC0 && AB2==BA0+2*SA0 && CB2==BC0+2*SC0 && AB3==BA0+2*SA0 && CB3==BC0+2*SC0) || (MR0==4 && AB0==BA0+0*SA0 && CB0==BC0+0*SC0 && AB1==BA0+1*SA0 && CB1==BC0+1*SC0 && AB2==BA0+2*SA0 && CB2==BC0+2*SC0 && AB3==BA0+3*SA0 && CB3==BC0+3*SC0)) && emp */


  qcp_assert(mr != 0);
  qcp_assert(mr <= 4);
  qcp_assert(nc != 0);
  qcp_assert(kc != 0);
  qcp_assert(kc % sizeof(float) == 0);
  qcp_assert(a != ((void*)0));
  qcp_assert(w != ((void*)0));
  qcp_assert(c != ((void*)0));
  const float* a0 = a;
  float* c0 = c;
  const float* a1 = (const float*) ((uintptr_t) a0 + a_stride);
  float* c1 = (float*) ((uintptr_t) c0 + cm_stride);
  if (mr < 2) {
    a1 = a0;
    c1 = c0;
  }
  const float* a2 = (const float*) ((uintptr_t) a1 + a_stride);
  float* c2 = (float*) ((uintptr_t) c1 + cm_stride);
  if (mr <= 2) {
    a2 = a1;
    c2 = c1;
  }
  const float* a3 = (const float*) ((uintptr_t) a2 + a_stride);
  float* c3 = (float*) ((uintptr_t) c2 + cm_stride);
  if (mr != 4) {
    a3 = a2;
    c3 = c2;
  }
  

/*@ Assert 1<=MR0 && MR0<=4 && 0<N0 && 4<=KC0 && KC0%4==0 &&
 mr==MR0 && kc==KC0 && a==BA0 && c==BC0 && params==BP0 && a_stride==SA0 && cm_stride==SC0 && cn_stride==32 &&
 SA0>=KC0 && SA0%4==0 && SC0>=4*N0 && SC0%4==0 && 0<BA0 && 0<BW0 && 0<BC0 && 0<BP0 && probe_geometry(MR0,N0,KC0,SA0,SC0,BA0,BW0,BC0,BP0) && AB0==BA0+row_alias(MR0,0)*SA0 && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && AB1==BA0+row_alias(MR0,1)*SA0 && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && AB2==BA0+row_alias(MR0,2)*SA0 && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && AB3==BA0+row_alias(MR0,3)*SA0 && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && packed_wf(N0,(KC0/4),W,M) && vsl_ok(8,vf2) && vsl_ok(16,vf4) && nc==N0 && w==BW0 && a0==AB0 && c0==CB0 && a1==AB1 && c1==CB1 && a2==AB2 && c2==CB2 && a3==AB3 && c3==CB3 && input_rows(MR0,BA0,SA0,(KC0/4),A) * packed_heap(BW0,N0,(KC0/4),W,M) * store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) * out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform(0)) */
/*@ 0<nc && nc<=N0 && (N0-nc)%8==0 && a0==AB0 && c0==CB0+4*(N0-nc) && a1==AB1 && c1==CB1+4*(N0-nc) && a2==AB2 && c2==CB2+4*(N0-nc) && a3==AB3 && c3==CB3+4*(N0-nc) && w==BW0+32*((KC0/4)+1)*((N0-nc)/8) && emp which implies 0<nc && nc<=N0 && (N0-nc)%8==0 && a0==AB0 && c0==CB0+4*(N0-nc) && a1==AB1 && c1==CB1+4*(N0-nc) && a2==AB2 && c2==CB2+4*(N0-nc) && a3==AB3 && c3==CB3+4*(N0-nc) && w==BW0+32*((KC0/4)+1)*((N0-nc)/8) && cursor_state(N0,(KC0/4),BW0,AB0,AB1,AB2,AB3,CB0,CB1,CB2,CB3,nc,w,a0,a1,a2,a3,c0,c1,c2,c3) && emp */
/*@ nc==N0 && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform(0)) which implies nc==N0 && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform((N0-nc))) */
  do {
/*@ 0<nc && nc<=N0 && cursor_state(N0,(KC0/4),BW0,AB0,AB1,AB2,AB3,CB0,CB1,CB2,CB3,nc,w,a0,a1,a2,a3,c0,c1,c2,c3) && emp which implies 0<nc && nc<=N0 && (N0-nc)%8==0 && a0==AB0 && c0==CB0+4*(N0-nc) && a1==AB1 && c1==CB1+4*(N0-nc) && a2==AB2 && c2==CB2+4*(N0-nc) && a3==AB3 && c3==CB3+4*(N0-nc) && w==BW0+32*((KC0/4)+1)*((N0-nc)/8) && emp */

    float32x4_t vacc0x0;
    /*@ packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)) && ((N0-nc)/8*((KC0/4)+1))<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)))+4*0 && packed_heap(BW0,N0,(KC0/4),W,M) which implies packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)) && ((N0-nc)/8*((KC0/4)+1))<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)))+4*0 && 0<=Znth(((N0-nc)/8*((KC0/4)+1)),M,0) && Znth(((N0-nc)/8*((KC0/4)+1)),M,0)<=8 && FloatArray::full((BW0+32*((N0-nc)/8*((KC0/4)+1))),Znth(((N0-nc)/8*((KC0/4)+1)),M,0),sublist(8*((N0-nc)/8*((KC0/4)+1)),8*((N0-nc)/8*((KC0/4)+1))+Znth(((N0-nc)/8*((KC0/4)+1)),M,0),W)) * FloatArray::undef_full((BW0+32*((N0-nc)/8*((KC0/4)+1)))+4*Znth(((N0-nc)/8*((KC0/4)+1)),M,0),8-Znth(((N0-nc)/8*((KC0/4)+1)),M,0)) * packed_except(BW0,N0,(KC0/4),W,M,((N0-nc)/8*((KC0/4)+1))) */
qcpo_vld1q_f32(&vacc0x0, w)  /*@ where base=(BW0+32*((N0-nc)/8*((KC0/4)+1))), n=8, m=Znth(((N0-nc)/8*((KC0/4)+1)),M,0), u=8-Znth(((N0-nc)/8*((KC0/4)+1)),M,0), idx=0, L=sublist(8*((N0-nc)/8*((KC0/4)+1)),8*((N0-nc)/8*((KC0/4)+1))+Znth(((N0-nc)/8*((KC0/4)+1)),M,0),W) */;
/*@ packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)) && ((N0-nc)/8*((KC0/4)+1))<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)))+4*0 && 0<=Znth(((N0-nc)/8*((KC0/4)+1)),M,0) && Znth(((N0-nc)/8*((KC0/4)+1)),M,0)<=8 && FloatArray::full((BW0+32*((N0-nc)/8*((KC0/4)+1))),Znth(((N0-nc)/8*((KC0/4)+1)),M,0),sublist(8*((N0-nc)/8*((KC0/4)+1)),8*((N0-nc)/8*((KC0/4)+1))+Znth(((N0-nc)/8*((KC0/4)+1)),M,0),W)) * FloatArray::undef_full((BW0+32*((N0-nc)/8*((KC0/4)+1)))+4*Znth(((N0-nc)/8*((KC0/4)+1)),M,0),8-Znth(((N0-nc)/8*((KC0/4)+1)),M,0)) * packed_except(BW0,N0,(KC0/4),W,M,((N0-nc)/8*((KC0/4)+1))) which implies packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)) && ((N0-nc)/8*((KC0/4)+1))<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)))+4*0 && packed_heap(BW0,N0,(KC0/4),W,M) */ w += 4;
    float32x4_t vacc0x1;
    /*@ packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)) && ((N0-nc)/8*((KC0/4)+1))<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)))+4*4 && packed_heap(BW0,N0,(KC0/4),W,M) which implies packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)) && ((N0-nc)/8*((KC0/4)+1))<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)))+4*4 && 0<=Znth(((N0-nc)/8*((KC0/4)+1)),M,0) && Znth(((N0-nc)/8*((KC0/4)+1)),M,0)<=8 && FloatArray::full((BW0+32*((N0-nc)/8*((KC0/4)+1))),Znth(((N0-nc)/8*((KC0/4)+1)),M,0),sublist(8*((N0-nc)/8*((KC0/4)+1)),8*((N0-nc)/8*((KC0/4)+1))+Znth(((N0-nc)/8*((KC0/4)+1)),M,0),W)) * FloatArray::undef_full((BW0+32*((N0-nc)/8*((KC0/4)+1)))+4*Znth(((N0-nc)/8*((KC0/4)+1)),M,0),8-Znth(((N0-nc)/8*((KC0/4)+1)),M,0)) * packed_except(BW0,N0,(KC0/4),W,M,((N0-nc)/8*((KC0/4)+1))) */
qcpo_vld1q_f32(&vacc0x1, w)  /*@ where base=(BW0+32*((N0-nc)/8*((KC0/4)+1))), n=8, m=Znth(((N0-nc)/8*((KC0/4)+1)),M,0), u=8-Znth(((N0-nc)/8*((KC0/4)+1)),M,0), idx=4, L=sublist(8*((N0-nc)/8*((KC0/4)+1)),8*((N0-nc)/8*((KC0/4)+1))+Znth(((N0-nc)/8*((KC0/4)+1)),M,0),W) */;
/*@ packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)) && ((N0-nc)/8*((KC0/4)+1))<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)))+4*4 && 0<=Znth(((N0-nc)/8*((KC0/4)+1)),M,0) && Znth(((N0-nc)/8*((KC0/4)+1)),M,0)<=8 && FloatArray::full((BW0+32*((N0-nc)/8*((KC0/4)+1))),Znth(((N0-nc)/8*((KC0/4)+1)),M,0),sublist(8*((N0-nc)/8*((KC0/4)+1)),8*((N0-nc)/8*((KC0/4)+1))+Znth(((N0-nc)/8*((KC0/4)+1)),M,0),W)) * FloatArray::undef_full((BW0+32*((N0-nc)/8*((KC0/4)+1)))+4*Znth(((N0-nc)/8*((KC0/4)+1)),M,0),8-Znth(((N0-nc)/8*((KC0/4)+1)),M,0)) * packed_except(BW0,N0,(KC0/4),W,M,((N0-nc)/8*((KC0/4)+1))) which implies packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)) && ((N0-nc)/8*((KC0/4)+1))<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)))+4*4 && packed_heap(BW0,N0,(KC0/4),W,M) */ w += 4;
    float32x4_t vacc1x0;
    qcp_copy_float32x4_t(&vacc1x0, &vacc0x0);
    float32x4_t vacc1x1;
    qcp_copy_float32x4_t(&vacc1x1, &vacc0x1);
    float32x4_t vacc2x0;
    qcp_copy_float32x4_t(&vacc2x0, &vacc0x0);
    float32x4_t vacc2x1;
    qcp_copy_float32x4_t(&vacc2x1, &vacc0x1);
    float32x4_t vacc3x0;
    qcp_copy_float32x4_t(&vacc3x0, &vacc0x0);
    float32x4_t vacc3x1;
    qcp_copy_float32x4_t(&vacc3x1, &vacc0x1);
    size_t k = kc;

/*@ Inv exists (V0:list Z) (V1:list Z) (V2:list Z) (V3:list Z) (V4:list Z) (V5:list Z) (V6:list Z) (V7:list Z), 1<=MR0 && MR0<=4 && 0<N0 && 4<=KC0 && KC0%4==0 &&
 mr==MR0 && kc==KC0 && a==BA0 && c==BC0 && params==BP0 && a_stride==SA0 && cm_stride==SC0 && cn_stride==32 &&
 SA0>=KC0 && SA0%4==0 && SC0>=4*N0 && SC0%4==0 && 0<BA0 && 0<BW0 && 0<BC0 && 0<BP0 && probe_geometry(MR0,N0,KC0,SA0,SC0,BA0,BW0,BC0,BP0) && AB0==BA0+row_alias(MR0,0)*SA0 && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && AB1==BA0+row_alias(MR0,1)*SA0 && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && AB2==BA0+row_alias(MR0,2)*SA0 && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && AB3==BA0+row_alias(MR0,3)*SA0 && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && packed_wf(N0,(KC0/4),W,M) && vsl_ok(8,vf2) && vsl_ok(16,vf4) && 0<nc && nc<=N0 && (N0-nc)%8==0 && 0<=k && k<=KC0 && k%4==0 && ((KC0-k)/4)%2==0 && a0==AB0+KC0-k && c0==CB0+4*(N0-nc) && a1==AB1+KC0-k && c1==CB1+4*(N0-nc) && a2==AB2+KC0-k && c2==CB2+4*(N0-nc) && a3==AB3+KC0-k && c3==CB3+4*(N0-nc) && w==BW0+32*((KC0/4)+1)*((N0-nc)/8)+32+8*(KC0-k) && acc_vec(N0,(KC0/4),((KC0-k)/4),(N0-nc)+0,row_data(MR0,0,A),W,V0) && acc_vec(N0,(KC0/4),((KC0-k)/4),(N0-nc)+4,row_data(MR0,0,A),W,V1) && acc_vec(N0,(KC0/4),((KC0-k)/4),(N0-nc)+0,row_data(MR0,1,A),W,V2) && acc_vec(N0,(KC0/4),((KC0-k)/4),(N0-nc)+4,row_data(MR0,1,A),W,V3) && acc_vec(N0,(KC0/4),((KC0-k)/4),(N0-nc)+0,row_data(MR0,2,A),W,V4) && acc_vec(N0,(KC0/4),((KC0-k)/4),(N0-nc)+4,row_data(MR0,2,A),W,V5) && acc_vec(N0,(KC0/4),((KC0-k)/4),(N0-nc)+0,row_data(MR0,3,A),W,V6) && acc_vec(N0,(KC0/4),((KC0-k)/4),(N0-nc)+4,row_data(MR0,3,A),W,V7) && input_rows(MR0,BA0,SA0,(KC0/4),A) * packed_heap(BW0,N0,(KC0/4),W,M) * store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) * out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform((N0-nc))) * UIntArray::full(vacc0x0.s,4,V0) * UIntArray::full(vacc0x1.s,4,V1) * UIntArray::full(vacc1x0.s,4,V2) * UIntArray::full(vacc1x1.s,4,V3) * UIntArray::full(vacc2x0.s,4,V4) * UIntArray::full(vacc2x1.s,4,V5) * UIntArray::full(vacc3x0.s,4,V6) * UIntArray::full(vacc3x1.s,4,V7) */
    for (; k >= 2 * sizeof(float); k -= 2 * sizeof(float)) {
      float32x2_t va0;
      
/*@ AB0==BA0+row_alias(MR0,0)*SA0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && input_rows(MR0,BA0,SA0,(KC0/4),A) which implies AB0==BA0+row_alias(MR0,0)*SA0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && FloatArray::full(AB0,(KC0/4),row_data(MR0,0,A)) * input_except(MR0,BA0,SA0,(KC0/4),A,row_alias(MR0,0)) */
qcpo_vld1_f32(&va0, a0)  /*@ where base=AB0, n=(KC0/4), idx=((uintptr_t)a0-AB0)/4, L=row_data(MR0,0,A) */;
/*@ AB0==BA0+row_alias(MR0,0)*SA0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && FloatArray::full(AB0,(KC0/4),row_data(MR0,0,A)) * input_except(MR0,BA0,SA0,(KC0/4),A,row_alias(MR0,0)) which implies AB0==BA0+row_alias(MR0,0)*SA0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && input_rows(MR0,BA0,SA0,(KC0/4),A) */
 a0 += 2;
      float32x2_t va1;
      
/*@ AB1==BA0+row_alias(MR0,1)*SA0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && input_rows(MR0,BA0,SA0,(KC0/4),A) which implies AB1==BA0+row_alias(MR0,1)*SA0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && FloatArray::full(AB1,(KC0/4),row_data(MR0,1,A)) * input_except(MR0,BA0,SA0,(KC0/4),A,row_alias(MR0,1)) */
qcpo_vld1_f32(&va1, a1)  /*@ where base=AB1, n=(KC0/4), idx=((uintptr_t)a1-AB1)/4, L=row_data(MR0,1,A) */;
/*@ AB1==BA0+row_alias(MR0,1)*SA0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && FloatArray::full(AB1,(KC0/4),row_data(MR0,1,A)) * input_except(MR0,BA0,SA0,(KC0/4),A,row_alias(MR0,1)) which implies AB1==BA0+row_alias(MR0,1)*SA0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && input_rows(MR0,BA0,SA0,(KC0/4),A) */
 a1 += 2;
      float32x2_t va2;
      
/*@ AB2==BA0+row_alias(MR0,2)*SA0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && input_rows(MR0,BA0,SA0,(KC0/4),A) which implies AB2==BA0+row_alias(MR0,2)*SA0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && FloatArray::full(AB2,(KC0/4),row_data(MR0,2,A)) * input_except(MR0,BA0,SA0,(KC0/4),A,row_alias(MR0,2)) */
qcpo_vld1_f32(&va2, a2)  /*@ where base=AB2, n=(KC0/4), idx=((uintptr_t)a2-AB2)/4, L=row_data(MR0,2,A) */;
/*@ AB2==BA0+row_alias(MR0,2)*SA0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && FloatArray::full(AB2,(KC0/4),row_data(MR0,2,A)) * input_except(MR0,BA0,SA0,(KC0/4),A,row_alias(MR0,2)) which implies AB2==BA0+row_alias(MR0,2)*SA0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && input_rows(MR0,BA0,SA0,(KC0/4),A) */
 a2 += 2;
      float32x2_t va3;
      
/*@ AB3==BA0+row_alias(MR0,3)*SA0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && input_rows(MR0,BA0,SA0,(KC0/4),A) which implies AB3==BA0+row_alias(MR0,3)*SA0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && FloatArray::full(AB3,(KC0/4),row_data(MR0,3,A)) * input_except(MR0,BA0,SA0,(KC0/4),A,row_alias(MR0,3)) */
qcpo_vld1_f32(&va3, a3)  /*@ where base=AB3, n=(KC0/4), idx=((uintptr_t)a3-AB3)/4, L=row_data(MR0,3,A) */;
/*@ AB3==BA0+row_alias(MR0,3)*SA0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && FloatArray::full(AB3,(KC0/4),row_data(MR0,3,A)) * input_except(MR0,BA0,SA0,(KC0/4),A,row_alias(MR0,3)) which implies AB3==BA0+row_alias(MR0,3)*SA0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && input_rows(MR0,BA0,SA0,(KC0/4),A) */
 a3 += 2;
      float32x4_t vb0123c0;
      /*@ packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*0 && packed_heap(BW0,N0,(KC0/4),W,M) which implies packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*0 && 0<=Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0) && Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0)<=8 && FloatArray::full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)),Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),sublist(8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)+Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),W)) * FloatArray::undef_full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),8-Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0)) * packed_except(BW0,N0,(KC0/4),W,M,((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)) */
qcpo_vld1q_f32(&vb0123c0, w)  /*@ where base=(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)), n=8, m=Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0), u=8-Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0), idx=0, L=sublist(8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)+Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),W) */;
/*@ packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*0 && 0<=Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0) && Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0)<=8 && FloatArray::full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)),Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),sublist(8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)+Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),W)) * FloatArray::undef_full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),8-Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0)) * packed_except(BW0,N0,(KC0/4),W,M,((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)) which implies packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*0 && packed_heap(BW0,N0,(KC0/4),W,M) */ w += 4;
      float32x4_t vb4567c0;
      /*@ packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*4 && packed_heap(BW0,N0,(KC0/4),W,M) which implies packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*4 && 0<=Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0) && Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0)<=8 && FloatArray::full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)),Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),sublist(8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)+Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),W)) * FloatArray::undef_full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),8-Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0)) * packed_except(BW0,N0,(KC0/4),W,M,((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)) */
qcpo_vld1q_f32(&vb4567c0, w)  /*@ where base=(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)), n=8, m=Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0), u=8-Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0), idx=4, L=sublist(8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)+Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),W) */;
/*@ packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*4 && 0<=Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0) && Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0)<=8 && FloatArray::full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)),Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),sublist(8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)+Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),W)) * FloatArray::undef_full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),8-Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0)) * packed_except(BW0,N0,(KC0/4),W,M,((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)) which implies packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*4 && packed_heap(BW0,N0,(KC0/4),W,M) */ w += 4;
      float32x4_t vb0123c1;
      /*@ packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1))+4*0 && packed_heap(BW0,N0,(KC0/4),W,M) which implies packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1))+4*0 && 0<=Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0) && Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0)<=8 && FloatArray::full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)),Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0),sublist(8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)+Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0),W)) * FloatArray::undef_full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1))+4*Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0),8-Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0)) * packed_except(BW0,N0,(KC0/4),W,M,((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)) */
qcpo_vld1q_f32(&vb0123c1, w)  /*@ where base=(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)), n=8, m=Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0), u=8-Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0), idx=0, L=sublist(8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)+Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0),W) */;
/*@ packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1))+4*0 && 0<=Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0) && Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0)<=8 && FloatArray::full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)),Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0),sublist(8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)+Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0),W)) * FloatArray::undef_full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1))+4*Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0),8-Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0)) * packed_except(BW0,N0,(KC0/4),W,M,((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)) which implies packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1))+4*0 && packed_heap(BW0,N0,(KC0/4),W,M) */ w += 4;
      float32x4_t vb4567c1;
      /*@ packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1))+4*4 && packed_heap(BW0,N0,(KC0/4),W,M) which implies packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1))+4*4 && 0<=Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0) && Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0)<=8 && FloatArray::full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)),Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0),sublist(8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)+Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0),W)) * FloatArray::undef_full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1))+4*Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0),8-Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0)) * packed_except(BW0,N0,(KC0/4),W,M,((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)) */
qcpo_vld1q_f32(&vb4567c1, w)  /*@ where base=(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)), n=8, m=Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0), u=8-Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0), idx=4, L=sublist(8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)+Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0),W) */;
/*@ packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1))+4*4 && 0<=Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0) && Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0)<=8 && FloatArray::full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)),Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0),sublist(8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)+Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0),W)) * FloatArray::undef_full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1))+4*Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0),8-Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1),M,0)) * packed_except(BW0,N0,(KC0/4),W,M,((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)) which implies packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+1))+4*4 && packed_heap(BW0,N0,(KC0/4),W,M) */ w += 4;
      float32x4_t va0c0;
      qcpo_vdupq_lane_f32(&va0c0, &va0, 0);
      float32x4_t va1c0;
      qcpo_vdupq_lane_f32(&va1c0, &va1, 0);
      float32x4_t va2c0;
      qcpo_vdupq_lane_f32(&va2c0, &va2, 0);
      float32x4_t va3c0;
      qcpo_vdupq_lane_f32(&va3c0, &va3, 0);
      {
        float32x4_t qcpv_t17;
        qcpo_vfmaq_f32(&qcpv_t17, &vacc0x0, &va0c0, &vb0123c0);
        qcp_copy_float32x4_t(&vacc0x0, &qcpv_t17);
      }
      {
        float32x4_t qcpv_t18;
        qcpo_vfmaq_f32(&qcpv_t18, &vacc1x0, &va1c0, &vb0123c0);
        qcp_copy_float32x4_t(&vacc1x0, &qcpv_t18);
      }
      {
        float32x4_t qcpv_t19;
        qcpo_vfmaq_f32(&qcpv_t19, &vacc2x0, &va2c0, &vb0123c0);
        qcp_copy_float32x4_t(&vacc2x0, &qcpv_t19);
      }
      {
        float32x4_t qcpv_t20;
        qcpo_vfmaq_f32(&qcpv_t20, &vacc3x0, &va3c0, &vb0123c0);
        qcp_copy_float32x4_t(&vacc3x0, &qcpv_t20);
      }
      {
        float32x4_t qcpv_t21;
        qcpo_vfmaq_f32(&qcpv_t21, &vacc0x1, &va0c0, &vb4567c0);
        qcp_copy_float32x4_t(&vacc0x1, &qcpv_t21);
      }
      {
        float32x4_t qcpv_t22;
        qcpo_vfmaq_f32(&qcpv_t22, &vacc1x1, &va1c0, &vb4567c0);
        qcp_copy_float32x4_t(&vacc1x1, &qcpv_t22);
      }
      {
        float32x4_t qcpv_t23;
        qcpo_vfmaq_f32(&qcpv_t23, &vacc2x1, &va2c0, &vb4567c0);
        qcp_copy_float32x4_t(&vacc2x1, &qcpv_t23);
      }
      {
        float32x4_t qcpv_t24;
        qcpo_vfmaq_f32(&qcpv_t24, &vacc3x1, &va3c0, &vb4567c0);
        qcp_copy_float32x4_t(&vacc3x1, &qcpv_t24);
      }
      float32x4_t va0c1;
      qcpo_vdupq_lane_f32(&va0c1, &va0, 1);
      float32x4_t va1c1;
      qcpo_vdupq_lane_f32(&va1c1, &va1, 1);
      float32x4_t va2c1;
      qcpo_vdupq_lane_f32(&va2c1, &va2, 1);
      float32x4_t va3c1;
      qcpo_vdupq_lane_f32(&va3c1, &va3, 1);
      {
        float32x4_t qcpv_t25;
        qcpo_vfmaq_f32(&qcpv_t25, &vacc0x0, &va0c1, &vb0123c1);
        qcp_copy_float32x4_t(&vacc0x0, &qcpv_t25);
      }
      {
        float32x4_t qcpv_t26;
        qcpo_vfmaq_f32(&qcpv_t26, &vacc1x0, &va1c1, &vb0123c1);
        qcp_copy_float32x4_t(&vacc1x0, &qcpv_t26);
      }
      {
        float32x4_t qcpv_t27;
        qcpo_vfmaq_f32(&qcpv_t27, &vacc2x0, &va2c1, &vb0123c1);
        qcp_copy_float32x4_t(&vacc2x0, &qcpv_t27);
      }
      {
        float32x4_t qcpv_t28;
        qcpo_vfmaq_f32(&qcpv_t28, &vacc3x0, &va3c1, &vb0123c1);
        qcp_copy_float32x4_t(&vacc3x0, &qcpv_t28);
      }
      {
        float32x4_t qcpv_t29;
        qcpo_vfmaq_f32(&qcpv_t29, &vacc0x1, &va0c1, &vb4567c1);
        qcp_copy_float32x4_t(&vacc0x1, &qcpv_t29);
      }
      {
        float32x4_t qcpv_t30;
        qcpo_vfmaq_f32(&qcpv_t30, &vacc1x1, &va1c1, &vb4567c1);
        qcp_copy_float32x4_t(&vacc1x1, &qcpv_t30);
      }
      {
        float32x4_t qcpv_t31;
        qcpo_vfmaq_f32(&qcpv_t31, &vacc2x1, &va2c1, &vb4567c1);
        qcp_copy_float32x4_t(&vacc2x1, &qcpv_t31);
      }
      {
        float32x4_t qcpv_t32;
        qcpo_vfmaq_f32(&qcpv_t32, &vacc3x1, &va3c1, &vb4567c1);
        qcp_copy_float32x4_t(&vacc3x1, &qcpv_t32);
      }
    }
    k = k;
    if (k != 0) {
      float32x4_t va0;
      
/*@ AB0==BA0+row_alias(MR0,0)*SA0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && input_rows(MR0,BA0,SA0,(KC0/4),A) which implies AB0==BA0+row_alias(MR0,0)*SA0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && FloatArray::full(AB0,(KC0/4),row_data(MR0,0,A)) * input_except(MR0,BA0,SA0,(KC0/4),A,row_alias(MR0,0)) */
qcpo_vld1q_dup_f32(&va0, a0)  /*@ where base=AB0, n=(KC0/4), idx=((uintptr_t)a0-AB0)/4, L=row_data(MR0,0,A) */;
/*@ AB0==BA0+row_alias(MR0,0)*SA0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && FloatArray::full(AB0,(KC0/4),row_data(MR0,0,A)) * input_except(MR0,BA0,SA0,(KC0/4),A,row_alias(MR0,0)) which implies AB0==BA0+row_alias(MR0,0)*SA0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && input_rows(MR0,BA0,SA0,(KC0/4),A) */
 a0 += 1;
      float32x4_t va1;
      
/*@ AB1==BA0+row_alias(MR0,1)*SA0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && input_rows(MR0,BA0,SA0,(KC0/4),A) which implies AB1==BA0+row_alias(MR0,1)*SA0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && FloatArray::full(AB1,(KC0/4),row_data(MR0,1,A)) * input_except(MR0,BA0,SA0,(KC0/4),A,row_alias(MR0,1)) */
qcpo_vld1q_dup_f32(&va1, a1)  /*@ where base=AB1, n=(KC0/4), idx=((uintptr_t)a1-AB1)/4, L=row_data(MR0,1,A) */;
/*@ AB1==BA0+row_alias(MR0,1)*SA0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && FloatArray::full(AB1,(KC0/4),row_data(MR0,1,A)) * input_except(MR0,BA0,SA0,(KC0/4),A,row_alias(MR0,1)) which implies AB1==BA0+row_alias(MR0,1)*SA0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && input_rows(MR0,BA0,SA0,(KC0/4),A) */
 a1 += 1;
      float32x4_t va2;
      
/*@ AB2==BA0+row_alias(MR0,2)*SA0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && input_rows(MR0,BA0,SA0,(KC0/4),A) which implies AB2==BA0+row_alias(MR0,2)*SA0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && FloatArray::full(AB2,(KC0/4),row_data(MR0,2,A)) * input_except(MR0,BA0,SA0,(KC0/4),A,row_alias(MR0,2)) */
qcpo_vld1q_dup_f32(&va2, a2)  /*@ where base=AB2, n=(KC0/4), idx=((uintptr_t)a2-AB2)/4, L=row_data(MR0,2,A) */;
/*@ AB2==BA0+row_alias(MR0,2)*SA0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && FloatArray::full(AB2,(KC0/4),row_data(MR0,2,A)) * input_except(MR0,BA0,SA0,(KC0/4),A,row_alias(MR0,2)) which implies AB2==BA0+row_alias(MR0,2)*SA0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && input_rows(MR0,BA0,SA0,(KC0/4),A) */
 a2 += 1;
      float32x4_t va3;
      
/*@ AB3==BA0+row_alias(MR0,3)*SA0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && input_rows(MR0,BA0,SA0,(KC0/4),A) which implies AB3==BA0+row_alias(MR0,3)*SA0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && FloatArray::full(AB3,(KC0/4),row_data(MR0,3,A)) * input_except(MR0,BA0,SA0,(KC0/4),A,row_alias(MR0,3)) */
qcpo_vld1q_dup_f32(&va3, a3)  /*@ where base=AB3, n=(KC0/4), idx=((uintptr_t)a3-AB3)/4, L=row_data(MR0,3,A) */;
/*@ AB3==BA0+row_alias(MR0,3)*SA0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && FloatArray::full(AB3,(KC0/4),row_data(MR0,3,A)) * input_except(MR0,BA0,SA0,(KC0/4),A,row_alias(MR0,3)) which implies AB3==BA0+row_alias(MR0,3)*SA0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && input_rows(MR0,BA0,SA0,(KC0/4),A) */
 a3 += 1;
      float32x4_t vb0123;
      /*@ packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*0 && packed_heap(BW0,N0,(KC0/4),W,M) which implies packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*0 && 0<=Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0) && Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0)<=8 && FloatArray::full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)),Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),sublist(8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)+Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),W)) * FloatArray::undef_full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),8-Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0)) * packed_except(BW0,N0,(KC0/4),W,M,((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)) */
qcpo_vld1q_f32(&vb0123, w)  /*@ where base=(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)), n=8, m=Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0), u=8-Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0), idx=0, L=sublist(8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)+Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),W) */;
/*@ packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*0 && 0<=Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0) && Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0)<=8 && FloatArray::full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)),Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),sublist(8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)+Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),W)) * FloatArray::undef_full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),8-Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0)) * packed_except(BW0,N0,(KC0/4),W,M,((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)) which implies packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*0 && packed_heap(BW0,N0,(KC0/4),W,M) */ w += 4;
      float32x4_t vb4567;
      /*@ packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*4 && packed_heap(BW0,N0,(KC0/4),W,M) which implies packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*4 && 0<=Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0) && Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0)<=8 && FloatArray::full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)),Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),sublist(8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)+Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),W)) * FloatArray::undef_full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),8-Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0)) * packed_except(BW0,N0,(KC0/4),W,M,((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)) */
qcpo_vld1q_f32(&vb4567, w)  /*@ where base=(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)), n=8, m=Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0), u=8-Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0), idx=4, L=sublist(8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)+Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),W) */;
/*@ packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*4 && 0<=Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0) && Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0)<=8 && FloatArray::full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)),Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),sublist(8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),8*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)+Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),W)) * FloatArray::undef_full((BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0),8-Znth(((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0),M,0)) * packed_except(BW0,N0,(KC0/4),W,M,((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)) which implies packed_wf(N0,(KC0/4),W,M) && 0<=((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0) && ((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0)<(((N0+7)/8)*((KC0/4)+1)) && (uintptr_t)w==(BW0+32*((N0-nc)/8*((KC0/4)+1)+1+(KC0-k)/4+0))+4*4 && packed_heap(BW0,N0,(KC0/4),W,M) */ w += 4;
      {
        float32x4_t qcpv_t33;
        qcpo_vfmaq_f32(&qcpv_t33, &vacc0x0, &va0, &vb0123);
        qcp_copy_float32x4_t(&vacc0x0, &qcpv_t33);
      }
      {
        float32x4_t qcpv_t34;
        qcpo_vfmaq_f32(&qcpv_t34, &vacc1x0, &va1, &vb0123);
        qcp_copy_float32x4_t(&vacc1x0, &qcpv_t34);
      }
      {
        float32x4_t qcpv_t35;
        qcpo_vfmaq_f32(&qcpv_t35, &vacc2x0, &va2, &vb0123);
        qcp_copy_float32x4_t(&vacc2x0, &qcpv_t35);
      }
      {
        float32x4_t qcpv_t36;
        qcpo_vfmaq_f32(&qcpv_t36, &vacc3x0, &va3, &vb0123);
        qcp_copy_float32x4_t(&vacc3x0, &qcpv_t36);
      }
      {
        float32x4_t qcpv_t37;
        qcpo_vfmaq_f32(&qcpv_t37, &vacc0x1, &va0, &vb4567);
        qcp_copy_float32x4_t(&vacc0x1, &qcpv_t37);
      }
      {
        float32x4_t qcpv_t38;
        qcpo_vfmaq_f32(&qcpv_t38, &vacc1x1, &va1, &vb4567);
        qcp_copy_float32x4_t(&vacc1x1, &qcpv_t38);
      }
      {
        float32x4_t qcpv_t39;
        qcpo_vfmaq_f32(&qcpv_t39, &vacc2x1, &va2, &vb4567);
        qcp_copy_float32x4_t(&vacc2x1, &qcpv_t39);
      }
      {
        float32x4_t qcpv_t40;
        qcpo_vfmaq_f32(&qcpv_t40, &vacc3x1, &va3, &vb4567);
        qcp_copy_float32x4_t(&vacc3x1, &qcpv_t40);
      }
    }

/*@ Assert exists (V0:list Z) (V1:list Z) (V2:list Z) (V3:list Z) (V4:list Z) (V5:list Z) (V6:list Z) (V7:list Z), 1<=MR0 && MR0<=4 && 0<N0 && 4<=KC0 && KC0%4==0 &&
 mr==MR0 && kc==KC0 && a==BA0 && c==BC0 && params==BP0 && a_stride==SA0 && cm_stride==SC0 && cn_stride==32 &&
 SA0>=KC0 && SA0%4==0 && SC0>=4*N0 && SC0%4==0 && 0<BA0 && 0<BW0 && 0<BC0 && 0<BP0 && probe_geometry(MR0,N0,KC0,SA0,SC0,BA0,BW0,BC0,BP0) && AB0==BA0+row_alias(MR0,0)*SA0 && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && AB1==BA0+row_alias(MR0,1)*SA0 && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && AB2==BA0+row_alias(MR0,2)*SA0 && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && AB3==BA0+row_alias(MR0,3)*SA0 && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && packed_wf(N0,(KC0/4),W,M) && vsl_ok(8,vf2) && vsl_ok(16,vf4) && 0<nc && nc<=N0 && (N0-nc)%8==0 && 0<=k && k<8 && k%4==0 && a0==AB0+KC0 && c0==CB0+4*(N0-nc) && a1==AB1+KC0 && c1==CB1+4*(N0-nc) && a2==AB2+KC0 && c2==CB2+4*(N0-nc) && a3==AB3+KC0 && c3==CB3+4*(N0-nc) && w==BW0+32*((KC0/4)+1)*((N0-nc)/8+1) && acc_vec(N0,(KC0/4),(KC0/4),(N0-nc)+0,row_data(MR0,0,A),W,V0) && acc_vec(N0,(KC0/4),(KC0/4),(N0-nc)+4,row_data(MR0,0,A),W,V1) && acc_vec(N0,(KC0/4),(KC0/4),(N0-nc)+0,row_data(MR0,1,A),W,V2) && acc_vec(N0,(KC0/4),(KC0/4),(N0-nc)+4,row_data(MR0,1,A),W,V3) && acc_vec(N0,(KC0/4),(KC0/4),(N0-nc)+0,row_data(MR0,2,A),W,V4) && acc_vec(N0,(KC0/4),(KC0/4),(N0-nc)+4,row_data(MR0,2,A),W,V5) && acc_vec(N0,(KC0/4),(KC0/4),(N0-nc)+0,row_data(MR0,3,A),W,V6) && acc_vec(N0,(KC0/4),(KC0/4),(N0-nc)+4,row_data(MR0,3,A),W,V7) && input_rows(MR0,BA0,SA0,(KC0/4),A) * packed_heap(BW0,N0,(KC0/4),W,M) * store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) * out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform((N0-nc))) * UIntArray::full(vacc0x0.s,4,V0) * UIntArray::full(vacc0x1.s,4,V1) * UIntArray::full(vacc1x0.s,4,V2) * UIntArray::full(vacc1x1.s,4,V3) * UIntArray::full(vacc2x0.s,4,V4) * UIntArray::full(vacc2x1.s,4,V5) * UIntArray::full(vacc3x0.s,4,V6) * UIntArray::full(vacc3x1.s,4,V7) */
    float32x4_t vmax;
    qcpo_vdupq_n_f32(&vmax, params->scalar.max);
    {
      float32x4_t qcpv_t1;
      qcpo_vminq_f32(&qcpv_t1, &vacc0x0, &vmax);
      qcp_copy_float32x4_t(&vacc0x0, &qcpv_t1);
    }
    {
      float32x4_t qcpv_t2;
      qcpo_vminq_f32(&qcpv_t2, &vacc1x0, &vmax);
      qcp_copy_float32x4_t(&vacc1x0, &qcpv_t2);
    }
    {
      float32x4_t qcpv_t3;
      qcpo_vminq_f32(&qcpv_t3, &vacc2x0, &vmax);
      qcp_copy_float32x4_t(&vacc2x0, &qcpv_t3);
    }
    {
      float32x4_t qcpv_t4;
      qcpo_vminq_f32(&qcpv_t4, &vacc3x0, &vmax);
      qcp_copy_float32x4_t(&vacc3x0, &qcpv_t4);
    }
    {
      float32x4_t qcpv_t5;
      qcpo_vminq_f32(&qcpv_t5, &vacc0x1, &vmax);
      qcp_copy_float32x4_t(&vacc0x1, &qcpv_t5);
    }
    {
      float32x4_t qcpv_t6;
      qcpo_vminq_f32(&qcpv_t6, &vacc1x1, &vmax);
      qcp_copy_float32x4_t(&vacc1x1, &qcpv_t6);
    }
    {
      float32x4_t qcpv_t7;
      qcpo_vminq_f32(&qcpv_t7, &vacc2x1, &vmax);
      qcp_copy_float32x4_t(&vacc2x1, &qcpv_t7);
    }
    {
      float32x4_t qcpv_t8;
      qcpo_vminq_f32(&qcpv_t8, &vacc3x1, &vmax);
      qcp_copy_float32x4_t(&vacc3x1, &qcpv_t8);
    }
    float32x4_t vmin;
    qcpo_vdupq_n_f32(&vmin, params->scalar.min);
    {
      float32x4_t qcpv_t9;
      qcpo_vmaxq_f32(&qcpv_t9, &vacc0x0, &vmin);
      qcp_copy_float32x4_t(&vacc0x0, &qcpv_t9);
    }
    {
      float32x4_t qcpv_t10;
      qcpo_vmaxq_f32(&qcpv_t10, &vacc1x0, &vmin);
      qcp_copy_float32x4_t(&vacc1x0, &qcpv_t10);
    }
    {
      float32x4_t qcpv_t11;
      qcpo_vmaxq_f32(&qcpv_t11, &vacc2x0, &vmin);
      qcp_copy_float32x4_t(&vacc2x0, &qcpv_t11);
    }
    {
      float32x4_t qcpv_t12;
      qcpo_vmaxq_f32(&qcpv_t12, &vacc3x0, &vmin);
      qcp_copy_float32x4_t(&vacc3x0, &qcpv_t12);
    }
    {
      float32x4_t qcpv_t13;
      qcpo_vmaxq_f32(&qcpv_t13, &vacc0x1, &vmin);
      qcp_copy_float32x4_t(&vacc0x1, &qcpv_t13);
    }
    {
      float32x4_t qcpv_t14;
      qcpo_vmaxq_f32(&qcpv_t14, &vacc1x1, &vmin);
      qcp_copy_float32x4_t(&vacc1x1, &qcpv_t14);
    }
    {
      float32x4_t qcpv_t15;
      qcpo_vmaxq_f32(&qcpv_t15, &vacc2x1, &vmin);
      qcp_copy_float32x4_t(&vacc2x1, &qcpv_t15);
    }
    {
      float32x4_t qcpv_t16;
      qcpo_vmaxq_f32(&qcpv_t16, &vacc3x1, &vmin);
      qcp_copy_float32x4_t(&vacc3x1, &qcpv_t16);
    }
/*@ Assert exists (V0:list Z) (V1:list Z) (V2:list Z) (V3:list Z) (V4:list Z) (V5:list Z) (V6:list Z) (V7:list Z), 1<=MR0 && MR0<=4 && 0<N0 && 4<=KC0 && KC0%4==0 &&
 mr==MR0 && kc==KC0 && a==BA0 && c==BC0 && params==BP0 && a_stride==SA0 && cm_stride==SC0 && cn_stride==32 &&
 SA0>=KC0 && SA0%4==0 && SC0>=4*N0 && SC0%4==0 && 0<BA0 && 0<BW0 && 0<BC0 && 0<BP0 && probe_geometry(MR0,N0,KC0,SA0,SC0,BA0,BW0,BC0,BP0) && AB0==BA0+row_alias(MR0,0)*SA0 && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && AB1==BA0+row_alias(MR0,1)*SA0 && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && AB2==BA0+row_alias(MR0,2)*SA0 && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && AB3==BA0+row_alias(MR0,3)*SA0 && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && packed_wf(N0,(KC0/4),W,M) && vsl_ok(8,vf2) && vsl_ok(16,vf4) && 0<nc && nc<=N0 && (N0-nc)%8==0 && 0<=k && k<8 && k%4==0 && a0==AB0+KC0 && c0==CB0+4*(N0-nc) && a1==AB1+KC0 && c1==CB1+4*(N0-nc) && a2==AB2+KC0 && c2==CB2+4*(N0-nc) && a3==AB3+KC0 && c3==CB3+4*(N0-nc) && w==BW0+32*((KC0/4)+1)*((N0-nc)/8+1) && result_vec(4,N0,(KC0/4),(N0-nc)+0,row_data(MR0,0,A),W,V0,lo,hi) && result_vec(4,N0,(KC0/4),(N0-nc)+4,row_data(MR0,0,A),W,V1,lo,hi) && result_vec(4,N0,(KC0/4),(N0-nc)+0,row_data(MR0,1,A),W,V2,lo,hi) && result_vec(4,N0,(KC0/4),(N0-nc)+4,row_data(MR0,1,A),W,V3,lo,hi) && result_vec(4,N0,(KC0/4),(N0-nc)+0,row_data(MR0,2,A),W,V4,lo,hi) && result_vec(4,N0,(KC0/4),(N0-nc)+4,row_data(MR0,2,A),W,V5,lo,hi) && result_vec(4,N0,(KC0/4),(N0-nc)+0,row_data(MR0,3,A),W,V6,lo,hi) && result_vec(4,N0,(KC0/4),(N0-nc)+4,row_data(MR0,3,A),W,V7,lo,hi) && input_rows(MR0,BA0,SA0,(KC0/4),A) * packed_heap(BW0,N0,(KC0/4),W,M) * store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) * out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform((N0-nc))) * UIntArray::full(vacc0x0.s,4,V0) * UIntArray::full(vacc0x1.s,4,V1) * UIntArray::full(vacc1x0.s,4,V2) * UIntArray::full(vacc1x1.s,4,V3) * UIntArray::full(vacc2x0.s,4,V4) * UIntArray::full(vacc2x1.s,4,V5) * UIntArray::full(vacc3x0.s,4,V6) * UIntArray::full(vacc3x1.s,4,V7) * UIntArray::full(vmax.s,4,n_vdupq_n_f32(hi)) * UIntArray::full(vmin.s,4,n_vdupq_n_f32(lo)) */
    if (nc >= 8) {
      
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)),row_data(MR0,0,A),W,V,lo,hi) && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)) && ((N0-nc))+4<=N0 && (uintptr_t)(c0)==CB0+4*((N0-nc)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform((N0-nc))) * UIntArray::full(vacc0x0.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)),row_data(MR0,0,A),W,V,lo,hi) && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)) && ((N0-nc))+4<=N0 && (uintptr_t)(c0)==CB0+4*((N0-nc)) && 0<=((N0-nc)) && ((N0-nc))<=progress_at(uniform((N0-nc)),row_alias(MR0,0)) && FloatArray::undef_full(((uintptr_t)(c0)),4) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform((N0-nc)),row_alias(MR0,0),((N0-nc)),4) * UIntArray::full(vacc0x0.s,4,V) */
qcpo_vst1q_f32(c0, &vacc0x0)  /*@ where m=4 */;
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)),row_data(MR0,0,A),W,V,lo,hi) && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)) && ((N0-nc))+4<=N0 && (uintptr_t)(c0)==CB0+4*((N0-nc)) && 0<=((N0-nc)) && ((N0-nc))<=progress_at(uniform((N0-nc)),row_alias(MR0,0)) && FloatArray::full(((uintptr_t)(c0)),4,n_vst1q_f32(V)) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform((N0-nc)),row_alias(MR0,0),((N0-nc)),4) * UIntArray::full(vacc0x0.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)),row_data(MR0,0,A),W,V,lo,hi) && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)) && ((N0-nc))+4<=N0 && (uintptr_t)(c0)==CB0+4*((N0-nc)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4))) * UIntArray::full(vacc0x0.s,4,V) */

      
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)+4),row_data(MR0,0,A),W,V,lo,hi) && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4) && ((N0-nc)+4)+4<=N0 && (uintptr_t)(c0 + 4)==CB0+4*((N0-nc)+4) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4))) * UIntArray::full(vacc0x1.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)+4),row_data(MR0,0,A),W,V,lo,hi) && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4) && ((N0-nc)+4)+4<=N0 && (uintptr_t)(c0 + 4)==CB0+4*((N0-nc)+4) && 0<=((N0-nc)+4) && ((N0-nc)+4)<=progress_at(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0)) && FloatArray::undef_full(((uintptr_t)(c0 + 4)),4) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),((N0-nc)+4),4) * UIntArray::full(vacc0x1.s,4,V) */
qcpo_vst1q_f32(c0 + 4, &vacc0x1)  /*@ where m=4 */;
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)+4),row_data(MR0,0,A),W,V,lo,hi) && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4) && ((N0-nc)+4)+4<=N0 && (uintptr_t)(c0 + 4)==CB0+4*((N0-nc)+4) && 0<=((N0-nc)+4) && ((N0-nc)+4)<=progress_at(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0)) && FloatArray::full(((uintptr_t)(c0 + 4)),4,n_vst1q_f32(V)) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),((N0-nc)+4),4) * UIntArray::full(vacc0x1.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)+4),row_data(MR0,0,A),W,V,lo,hi) && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4) && ((N0-nc)+4)+4<=N0 && (uintptr_t)(c0 + 4)==CB0+4*((N0-nc)+4) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4))) * UIntArray::full(vacc0x1.s,4,V) */

      c0 = (float*) ((uintptr_t) c0 + cn_stride);
      
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)),row_data(MR0,1,A),W,V,lo,hi) && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)) && ((N0-nc))+4<=N0 && (uintptr_t)(c1)==CB1+4*((N0-nc)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4))) * UIntArray::full(vacc1x0.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)),row_data(MR0,1,A),W,V,lo,hi) && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)) && ((N0-nc))+4<=N0 && (uintptr_t)(c1)==CB1+4*((N0-nc)) && 0<=((N0-nc)) && ((N0-nc))<=progress_at(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1)) && FloatArray::undef_full(((uintptr_t)(c1)),4) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),((N0-nc)),4) * UIntArray::full(vacc1x0.s,4,V) */
qcpo_vst1q_f32(c1, &vacc1x0)  /*@ where m=4 */;
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)),row_data(MR0,1,A),W,V,lo,hi) && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)) && ((N0-nc))+4<=N0 && (uintptr_t)(c1)==CB1+4*((N0-nc)) && 0<=((N0-nc)) && ((N0-nc))<=progress_at(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1)) && FloatArray::full(((uintptr_t)(c1)),4,n_vst1q_f32(V)) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),((N0-nc)),4) * UIntArray::full(vacc1x0.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)),row_data(MR0,1,A),W,V,lo,hi) && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)) && ((N0-nc))+4<=N0 && (uintptr_t)(c1)==CB1+4*((N0-nc)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4))) * UIntArray::full(vacc1x0.s,4,V) */

      
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)+4),row_data(MR0,1,A),W,V,lo,hi) && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4) && ((N0-nc)+4)+4<=N0 && (uintptr_t)(c1 + 4)==CB1+4*((N0-nc)+4) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4))) * UIntArray::full(vacc1x1.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)+4),row_data(MR0,1,A),W,V,lo,hi) && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4) && ((N0-nc)+4)+4<=N0 && (uintptr_t)(c1 + 4)==CB1+4*((N0-nc)+4) && 0<=((N0-nc)+4) && ((N0-nc)+4)<=progress_at(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1)) && FloatArray::undef_full(((uintptr_t)(c1 + 4)),4) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),((N0-nc)+4),4) * UIntArray::full(vacc1x1.s,4,V) */
qcpo_vst1q_f32(c1 + 4, &vacc1x1)  /*@ where m=4 */;
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)+4),row_data(MR0,1,A),W,V,lo,hi) && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4) && ((N0-nc)+4)+4<=N0 && (uintptr_t)(c1 + 4)==CB1+4*((N0-nc)+4) && 0<=((N0-nc)+4) && ((N0-nc)+4)<=progress_at(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1)) && FloatArray::full(((uintptr_t)(c1 + 4)),4,n_vst1q_f32(V)) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),((N0-nc)+4),4) * UIntArray::full(vacc1x1.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)+4),row_data(MR0,1,A),W,V,lo,hi) && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4) && ((N0-nc)+4)+4<=N0 && (uintptr_t)(c1 + 4)==CB1+4*((N0-nc)+4) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4))) * UIntArray::full(vacc1x1.s,4,V) */

      c1 = (float*) ((uintptr_t) c1 + cn_stride);
      
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)),row_data(MR0,2,A),W,V,lo,hi) && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)) && ((N0-nc))+4<=N0 && (uintptr_t)(c2)==CB2+4*((N0-nc)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4))) * UIntArray::full(vacc2x0.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)),row_data(MR0,2,A),W,V,lo,hi) && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)) && ((N0-nc))+4<=N0 && (uintptr_t)(c2)==CB2+4*((N0-nc)) && 0<=((N0-nc)) && ((N0-nc))<=progress_at(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2)) && FloatArray::undef_full(((uintptr_t)(c2)),4) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),((N0-nc)),4) * UIntArray::full(vacc2x0.s,4,V) */
qcpo_vst1q_f32(c2, &vacc2x0)  /*@ where m=4 */;
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)),row_data(MR0,2,A),W,V,lo,hi) && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)) && ((N0-nc))+4<=N0 && (uintptr_t)(c2)==CB2+4*((N0-nc)) && 0<=((N0-nc)) && ((N0-nc))<=progress_at(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2)) && FloatArray::full(((uintptr_t)(c2)),4,n_vst1q_f32(V)) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),((N0-nc)),4) * UIntArray::full(vacc2x0.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)),row_data(MR0,2,A),W,V,lo,hi) && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)) && ((N0-nc))+4<=N0 && (uintptr_t)(c2)==CB2+4*((N0-nc)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),(((N0-nc))+4))) * UIntArray::full(vacc2x0.s,4,V) */

      
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)+4),row_data(MR0,2,A),W,V,lo,hi) && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4) && ((N0-nc)+4)+4<=N0 && (uintptr_t)(c2 + 4)==CB2+4*((N0-nc)+4) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),(((N0-nc))+4))) * UIntArray::full(vacc2x1.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)+4),row_data(MR0,2,A),W,V,lo,hi) && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4) && ((N0-nc)+4)+4<=N0 && (uintptr_t)(c2 + 4)==CB2+4*((N0-nc)+4) && 0<=((N0-nc)+4) && ((N0-nc)+4)<=progress_at(advance(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),(((N0-nc))+4)),row_alias(MR0,2)) && FloatArray::undef_full(((uintptr_t)(c2 + 4)),4) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),(((N0-nc))+4)),row_alias(MR0,2),((N0-nc)+4),4) * UIntArray::full(vacc2x1.s,4,V) */
qcpo_vst1q_f32(c2 + 4, &vacc2x1)  /*@ where m=4 */;
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)+4),row_data(MR0,2,A),W,V,lo,hi) && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4) && ((N0-nc)+4)+4<=N0 && (uintptr_t)(c2 + 4)==CB2+4*((N0-nc)+4) && 0<=((N0-nc)+4) && ((N0-nc)+4)<=progress_at(advance(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),(((N0-nc))+4)),row_alias(MR0,2)) && FloatArray::full(((uintptr_t)(c2 + 4)),4,n_vst1q_f32(V)) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),(((N0-nc))+4)),row_alias(MR0,2),((N0-nc)+4),4) * UIntArray::full(vacc2x1.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)+4),row_data(MR0,2,A),W,V,lo,hi) && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4) && ((N0-nc)+4)+4<=N0 && (uintptr_t)(c2 + 4)==CB2+4*((N0-nc)+4) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),(((N0-nc))+4)),row_alias(MR0,2),(((N0-nc)+4)+4))) * UIntArray::full(vacc2x1.s,4,V) */

      c2 = (float*) ((uintptr_t) c2 + cn_stride);
      
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)),row_data(MR0,3,A),W,V,lo,hi) && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)) && ((N0-nc))+4<=N0 && (uintptr_t)(c3)==CB3+4*((N0-nc)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),(((N0-nc))+4)),row_alias(MR0,2),(((N0-nc)+4)+4))) * UIntArray::full(vacc3x0.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)),row_data(MR0,3,A),W,V,lo,hi) && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)) && ((N0-nc))+4<=N0 && (uintptr_t)(c3)==CB3+4*((N0-nc)) && 0<=((N0-nc)) && ((N0-nc))<=progress_at(advance(advance(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),(((N0-nc))+4)),row_alias(MR0,2),(((N0-nc)+4)+4)),row_alias(MR0,3)) && FloatArray::undef_full(((uintptr_t)(c3)),4) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),(((N0-nc))+4)),row_alias(MR0,2),(((N0-nc)+4)+4)),row_alias(MR0,3),((N0-nc)),4) * UIntArray::full(vacc3x0.s,4,V) */
qcpo_vst1q_f32(c3, &vacc3x0)  /*@ where m=4 */;
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)),row_data(MR0,3,A),W,V,lo,hi) && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)) && ((N0-nc))+4<=N0 && (uintptr_t)(c3)==CB3+4*((N0-nc)) && 0<=((N0-nc)) && ((N0-nc))<=progress_at(advance(advance(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),(((N0-nc))+4)),row_alias(MR0,2),(((N0-nc)+4)+4)),row_alias(MR0,3)) && FloatArray::full(((uintptr_t)(c3)),4,n_vst1q_f32(V)) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),(((N0-nc))+4)),row_alias(MR0,2),(((N0-nc)+4)+4)),row_alias(MR0,3),((N0-nc)),4) * UIntArray::full(vacc3x0.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)),row_data(MR0,3,A),W,V,lo,hi) && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)) && ((N0-nc))+4<=N0 && (uintptr_t)(c3)==CB3+4*((N0-nc)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),(((N0-nc))+4)),row_alias(MR0,2),(((N0-nc)+4)+4)),row_alias(MR0,3),(((N0-nc))+4))) * UIntArray::full(vacc3x0.s,4,V) */

      
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)+4),row_data(MR0,3,A),W,V,lo,hi) && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4) && ((N0-nc)+4)+4<=N0 && (uintptr_t)(c3 + 4)==CB3+4*((N0-nc)+4) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),(((N0-nc))+4)),row_alias(MR0,2),(((N0-nc)+4)+4)),row_alias(MR0,3),(((N0-nc))+4))) * UIntArray::full(vacc3x1.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)+4),row_data(MR0,3,A),W,V,lo,hi) && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4) && ((N0-nc)+4)+4<=N0 && (uintptr_t)(c3 + 4)==CB3+4*((N0-nc)+4) && 0<=((N0-nc)+4) && ((N0-nc)+4)<=progress_at(advance(advance(advance(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),(((N0-nc))+4)),row_alias(MR0,2),(((N0-nc)+4)+4)),row_alias(MR0,3),(((N0-nc))+4)),row_alias(MR0,3)) && FloatArray::undef_full(((uintptr_t)(c3 + 4)),4) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),(((N0-nc))+4)),row_alias(MR0,2),(((N0-nc)+4)+4)),row_alias(MR0,3),(((N0-nc))+4)),row_alias(MR0,3),((N0-nc)+4),4) * UIntArray::full(vacc3x1.s,4,V) */
qcpo_vst1q_f32(c3 + 4, &vacc3x1)  /*@ where m=4 */;
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)+4),row_data(MR0,3,A),W,V,lo,hi) && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4) && ((N0-nc)+4)+4<=N0 && (uintptr_t)(c3 + 4)==CB3+4*((N0-nc)+4) && 0<=((N0-nc)+4) && ((N0-nc)+4)<=progress_at(advance(advance(advance(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),(((N0-nc))+4)),row_alias(MR0,2),(((N0-nc)+4)+4)),row_alias(MR0,3),(((N0-nc))+4)),row_alias(MR0,3)) && FloatArray::full(((uintptr_t)(c3 + 4)),4,n_vst1q_f32(V)) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),(((N0-nc))+4)),row_alias(MR0,2),(((N0-nc)+4)+4)),row_alias(MR0,3),(((N0-nc))+4)),row_alias(MR0,3),((N0-nc)+4),4) * UIntArray::full(vacc3x1.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),((N0-nc)+4),row_data(MR0,3,A),W,V,lo,hi) && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4) && ((N0-nc)+4)+4<=N0 && (uintptr_t)(c3 + 4)==CB3+4*((N0-nc)+4) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),(((N0-nc))+4)),row_alias(MR0,2),(((N0-nc)+4)+4)),row_alias(MR0,3),(((N0-nc))+4)),row_alias(MR0,3),(((N0-nc)+4)+4))) * UIntArray::full(vacc3x1.s,4,V) */
/*@ 1<=MR0 && MR0<=4 && 0<nc && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),(((N0-nc))+4)),row_alias(MR0,0),(((N0-nc)+4)+4)),row_alias(MR0,1),(((N0-nc))+4)),row_alias(MR0,1),(((N0-nc)+4)+4)),row_alias(MR0,2),(((N0-nc))+4)),row_alias(MR0,2),(((N0-nc)+4)+4)),row_alias(MR0,3),(((N0-nc))+4)),row_alias(MR0,3),(((N0-nc)+4)+4))) which implies 0<nc && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform(((N0-nc)+8))) */

      c3 = (float*) ((uintptr_t) c3 + cn_stride);
      a0 = (const float*) ((uintptr_t) a0 - kc);
      a1 = (const float*) ((uintptr_t) a1 - kc);
      a2 = (const float*) ((uintptr_t) a2 - kc);
      a3 = (const float*) ((uintptr_t) a3 - kc);
      nc -= 8;
    } else {
/*@ 0<nc && nc<8 && emp which implies (nc==1 || nc==2 || nc==3 || nc==4 || nc==5 || nc==6 || nc==7) && emp */
      if (nc & 4) {
        
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),(N0-nc),row_data(MR0,0,A),W,V,lo,hi) && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && 0<=(N0-nc) && 0<=(N0-nc) && (N0-nc)+4<=N0 && (uintptr_t)(c0)==CB0+4*(N0-nc) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform((N0-nc))) * UIntArray::full(vacc0x0.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),(N0-nc),row_data(MR0,0,A),W,V,lo,hi) && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && 0<=(N0-nc) && 0<=(N0-nc) && (N0-nc)+4<=N0 && (uintptr_t)(c0)==CB0+4*(N0-nc) && 0<=(N0-nc) && (N0-nc)<=progress_at(uniform((N0-nc)),row_alias(MR0,0)) && FloatArray::undef_full(((uintptr_t)(c0)),4) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform((N0-nc)),row_alias(MR0,0),(N0-nc),4) * UIntArray::full(vacc0x0.s,4,V) */
qcpo_vst1q_f32(c0, &vacc0x0)  /*@ where m=4 */;
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),(N0-nc),row_data(MR0,0,A),W,V,lo,hi) && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && 0<=(N0-nc) && 0<=(N0-nc) && (N0-nc)+4<=N0 && (uintptr_t)(c0)==CB0+4*(N0-nc) && 0<=(N0-nc) && (N0-nc)<=progress_at(uniform((N0-nc)),row_alias(MR0,0)) && FloatArray::full(((uintptr_t)(c0)),4,n_vst1q_f32(V)) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform((N0-nc)),row_alias(MR0,0),(N0-nc),4) * UIntArray::full(vacc0x0.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),(N0-nc),row_data(MR0,0,A),W,V,lo,hi) && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && 0<=(N0-nc) && 0<=(N0-nc) && (N0-nc)+4<=N0 && (uintptr_t)(c0)==CB0+4*(N0-nc) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(uniform((N0-nc)),row_alias(MR0,0),((N0-nc)+4))) * UIntArray::full(vacc0x0.s,4,V) */
 c0 += 4;
        
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),(N0-nc),row_data(MR0,1,A),W,V,lo,hi) && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && 0<=(N0-nc) && 0<=(N0-nc) && (N0-nc)+4<=N0 && (uintptr_t)(c1)==CB1+4*(N0-nc) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(uniform((N0-nc)),row_alias(MR0,0),((N0-nc)+4))) * UIntArray::full(vacc1x0.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),(N0-nc),row_data(MR0,1,A),W,V,lo,hi) && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && 0<=(N0-nc) && 0<=(N0-nc) && (N0-nc)+4<=N0 && (uintptr_t)(c1)==CB1+4*(N0-nc) && 0<=(N0-nc) && (N0-nc)<=progress_at(advance(uniform((N0-nc)),row_alias(MR0,0),((N0-nc)+4)),row_alias(MR0,1)) && FloatArray::undef_full(((uintptr_t)(c1)),4) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(uniform((N0-nc)),row_alias(MR0,0),((N0-nc)+4)),row_alias(MR0,1),(N0-nc),4) * UIntArray::full(vacc1x0.s,4,V) */
qcpo_vst1q_f32(c1, &vacc1x0)  /*@ where m=4 */;
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),(N0-nc),row_data(MR0,1,A),W,V,lo,hi) && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && 0<=(N0-nc) && 0<=(N0-nc) && (N0-nc)+4<=N0 && (uintptr_t)(c1)==CB1+4*(N0-nc) && 0<=(N0-nc) && (N0-nc)<=progress_at(advance(uniform((N0-nc)),row_alias(MR0,0),((N0-nc)+4)),row_alias(MR0,1)) && FloatArray::full(((uintptr_t)(c1)),4,n_vst1q_f32(V)) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(uniform((N0-nc)),row_alias(MR0,0),((N0-nc)+4)),row_alias(MR0,1),(N0-nc),4) * UIntArray::full(vacc1x0.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),(N0-nc),row_data(MR0,1,A),W,V,lo,hi) && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && 0<=(N0-nc) && 0<=(N0-nc) && (N0-nc)+4<=N0 && (uintptr_t)(c1)==CB1+4*(N0-nc) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(uniform((N0-nc)),row_alias(MR0,0),((N0-nc)+4)),row_alias(MR0,1),((N0-nc)+4))) * UIntArray::full(vacc1x0.s,4,V) */
 c1 += 4;
        
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),(N0-nc),row_data(MR0,2,A),W,V,lo,hi) && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && 0<=(N0-nc) && 0<=(N0-nc) && (N0-nc)+4<=N0 && (uintptr_t)(c2)==CB2+4*(N0-nc) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(uniform((N0-nc)),row_alias(MR0,0),((N0-nc)+4)),row_alias(MR0,1),((N0-nc)+4))) * UIntArray::full(vacc2x0.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),(N0-nc),row_data(MR0,2,A),W,V,lo,hi) && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && 0<=(N0-nc) && 0<=(N0-nc) && (N0-nc)+4<=N0 && (uintptr_t)(c2)==CB2+4*(N0-nc) && 0<=(N0-nc) && (N0-nc)<=progress_at(advance(advance(uniform((N0-nc)),row_alias(MR0,0),((N0-nc)+4)),row_alias(MR0,1),((N0-nc)+4)),row_alias(MR0,2)) && FloatArray::undef_full(((uintptr_t)(c2)),4) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(uniform((N0-nc)),row_alias(MR0,0),((N0-nc)+4)),row_alias(MR0,1),((N0-nc)+4)),row_alias(MR0,2),(N0-nc),4) * UIntArray::full(vacc2x0.s,4,V) */
qcpo_vst1q_f32(c2, &vacc2x0)  /*@ where m=4 */;
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),(N0-nc),row_data(MR0,2,A),W,V,lo,hi) && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && 0<=(N0-nc) && 0<=(N0-nc) && (N0-nc)+4<=N0 && (uintptr_t)(c2)==CB2+4*(N0-nc) && 0<=(N0-nc) && (N0-nc)<=progress_at(advance(advance(uniform((N0-nc)),row_alias(MR0,0),((N0-nc)+4)),row_alias(MR0,1),((N0-nc)+4)),row_alias(MR0,2)) && FloatArray::full(((uintptr_t)(c2)),4,n_vst1q_f32(V)) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(uniform((N0-nc)),row_alias(MR0,0),((N0-nc)+4)),row_alias(MR0,1),((N0-nc)+4)),row_alias(MR0,2),(N0-nc),4) * UIntArray::full(vacc2x0.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),(N0-nc),row_data(MR0,2,A),W,V,lo,hi) && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && 0<=(N0-nc) && 0<=(N0-nc) && (N0-nc)+4<=N0 && (uintptr_t)(c2)==CB2+4*(N0-nc) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),((N0-nc)+4)),row_alias(MR0,1),((N0-nc)+4)),row_alias(MR0,2),((N0-nc)+4))) * UIntArray::full(vacc2x0.s,4,V) */
 c2 += 4;
        
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),(N0-nc),row_data(MR0,3,A),W,V,lo,hi) && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && 0<=(N0-nc) && 0<=(N0-nc) && (N0-nc)+4<=N0 && (uintptr_t)(c3)==CB3+4*(N0-nc) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),((N0-nc)+4)),row_alias(MR0,1),((N0-nc)+4)),row_alias(MR0,2),((N0-nc)+4))) * UIntArray::full(vacc3x0.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),(N0-nc),row_data(MR0,3,A),W,V,lo,hi) && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && 0<=(N0-nc) && 0<=(N0-nc) && (N0-nc)+4<=N0 && (uintptr_t)(c3)==CB3+4*(N0-nc) && 0<=(N0-nc) && (N0-nc)<=progress_at(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),((N0-nc)+4)),row_alias(MR0,1),((N0-nc)+4)),row_alias(MR0,2),((N0-nc)+4)),row_alias(MR0,3)) && FloatArray::undef_full(((uintptr_t)(c3)),4) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),((N0-nc)+4)),row_alias(MR0,1),((N0-nc)+4)),row_alias(MR0,2),((N0-nc)+4)),row_alias(MR0,3),(N0-nc),4) * UIntArray::full(vacc3x0.s,4,V) */
qcpo_vst1q_f32(c3, &vacc3x0)  /*@ where m=4 */;
/*@ exists (V:list Z), result_vec(4,N0,(KC0/4),(N0-nc),row_data(MR0,3,A),W,V,lo,hi) && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && 0<=(N0-nc) && 0<=(N0-nc) && (N0-nc)+4<=N0 && (uintptr_t)(c3)==CB3+4*(N0-nc) && 0<=(N0-nc) && (N0-nc)<=progress_at(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),((N0-nc)+4)),row_alias(MR0,1),((N0-nc)+4)),row_alias(MR0,2),((N0-nc)+4)),row_alias(MR0,3)) && FloatArray::full(((uintptr_t)(c3)),4,n_vst1q_f32(V)) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),((N0-nc)+4)),row_alias(MR0,1),((N0-nc)+4)),row_alias(MR0,2),((N0-nc)+4)),row_alias(MR0,3),(N0-nc),4) * UIntArray::full(vacc3x0.s,4,V) which implies exists (V:list Z), result_vec(4,N0,(KC0/4),(N0-nc),row_data(MR0,3,A),W,V,lo,hi) && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && 0<=(N0-nc) && 0<=(N0-nc) && (N0-nc)+4<=N0 && (uintptr_t)(c3)==CB3+4*(N0-nc) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),((N0-nc)+4)),row_alias(MR0,1),((N0-nc)+4)),row_alias(MR0,2),((N0-nc)+4)),row_alias(MR0,3),((N0-nc)+4))) * UIntArray::full(vacc3x0.s,4,V) */
/*@ 1<=MR0 && MR0<=4 && 0<nc && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(uniform((N0-nc)),row_alias(MR0,0),((N0-nc)+4)),row_alias(MR0,1),((N0-nc)+4)),row_alias(MR0,2),((N0-nc)+4)),row_alias(MR0,3),((N0-nc)+4))) which implies 0<nc && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform(((N0-nc)+4))) */
 c3 += 4;
        qcp_copy_float32x4_t(&vacc0x0, &vacc0x1);
        qcp_copy_float32x4_t(&vacc1x0, &vacc1x1);
        qcp_copy_float32x4_t(&vacc2x0, &vacc2x1);
        qcp_copy_float32x4_t(&vacc3x0, &vacc3x1);
      }
/*@ Assert exists (V0:list Z) (V1:list Z) (V2:list Z) (V3:list Z) (V4:list Z) (V5:list Z) (V6:list Z) (V7:list Z), 1<=MR0 && MR0<=4 && 0<N0 && 4<=KC0 && KC0%4==0 &&
 mr==MR0 && kc==KC0 && a==BA0 && c==BC0 && params==BP0 && a_stride==SA0 && cm_stride==SC0 && cn_stride==32 &&
 SA0>=KC0 && SA0%4==0 && SC0>=4*N0 && SC0%4==0 && 0<BA0 && 0<BW0 && 0<BC0 && 0<BP0 && probe_geometry(MR0,N0,KC0,SA0,SC0,BA0,BW0,BC0,BP0) && AB0==BA0+row_alias(MR0,0)*SA0 && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && AB1==BA0+row_alias(MR0,1)*SA0 && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && AB2==BA0+row_alias(MR0,2)*SA0 && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && AB3==BA0+row_alias(MR0,3)*SA0 && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && packed_wf(N0,(KC0/4),W,M) && vsl_ok(8,vf2) && vsl_ok(16,vf4) && 0<nc && nc<=N0 && nc<8 && (N0-nc)%8==0 && 0<=k && k<8 && k%4==0 && a0==AB0+KC0 && c0==CB0+4*((N0-nc)+4*(nc/4)) && a1==AB1+KC0 && c1==CB1+4*((N0-nc)+4*(nc/4)) && a2==AB2+KC0 && c2==CB2+4*((N0-nc)+4*(nc/4)) && a3==AB3+KC0 && c3==CB3+4*((N0-nc)+4*(nc/4)) && w==BW0+32*((KC0/4)+1)*((N0-nc)/8+1) && result_vec(4,N0,(KC0/4),((N0-nc)+4*(nc/4)),row_data(MR0,0,A),W,V0,lo,hi) && result_vec(4,N0,(KC0/4),(N0-nc)+4,row_data(MR0,0,A),W,V1,lo,hi) && result_vec(4,N0,(KC0/4),((N0-nc)+4*(nc/4)),row_data(MR0,1,A),W,V2,lo,hi) && result_vec(4,N0,(KC0/4),(N0-nc)+4,row_data(MR0,1,A),W,V3,lo,hi) && result_vec(4,N0,(KC0/4),((N0-nc)+4*(nc/4)),row_data(MR0,2,A),W,V4,lo,hi) && result_vec(4,N0,(KC0/4),(N0-nc)+4,row_data(MR0,2,A),W,V5,lo,hi) && result_vec(4,N0,(KC0/4),((N0-nc)+4*(nc/4)),row_data(MR0,3,A),W,V6,lo,hi) && result_vec(4,N0,(KC0/4),(N0-nc)+4,row_data(MR0,3,A),W,V7,lo,hi) && input_rows(MR0,BA0,SA0,(KC0/4),A) * packed_heap(BW0,N0,(KC0/4),W,M) * store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) * out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform(((N0-nc)+4*(nc/4)))) * UIntArray::full(vacc0x0.s,4,V0) * UIntArray::full(vacc0x1.s,4,V1) * UIntArray::full(vacc1x0.s,4,V2) * UIntArray::full(vacc1x1.s,4,V3) * UIntArray::full(vacc2x0.s,4,V4) * UIntArray::full(vacc2x1.s,4,V5) * UIntArray::full(vacc3x0.s,4,V6) * UIntArray::full(vacc3x1.s,4,V7) * UIntArray::full(vmax.s,4,n_vdupq_n_f32(hi)) * UIntArray::full(vmin.s,4,n_vdupq_n_f32(lo)) */
      float32x2_t vacc0;
      qcpo_vget_low_f32(&vacc0, &vacc0x0);
      float32x2_t vacc1;
      qcpo_vget_low_f32(&vacc1, &vacc1x0);
      float32x2_t vacc2;
      qcpo_vget_low_f32(&vacc2, &vacc2x0);
      float32x2_t vacc3;
      qcpo_vget_low_f32(&vacc3, &vacc3x0);
      if (nc & 2) {
        
/*@ exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+4*(nc/4)),row_data(MR0,0,A),W,V,lo,hi) && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))+2<=N0 && (uintptr_t)(c0)==CB0+4*((N0-nc)+4*(nc/4)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform(((N0-nc)+4*(nc/4)))) * UIntArray::full(vacc0.s,2,V) which implies exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+4*(nc/4)),row_data(MR0,0,A),W,V,lo,hi) && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))+2<=N0 && (uintptr_t)(c0)==CB0+4*((N0-nc)+4*(nc/4)) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))<=progress_at(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0)) && FloatArray::undef_full(((uintptr_t)(c0)),2) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),((N0-nc)+4*(nc/4)),2) * UIntArray::full(vacc0.s,2,V) */
qcpo_vst1_f32(c0, &vacc0)  /*@ where m=2 */;
/*@ exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+4*(nc/4)),row_data(MR0,0,A),W,V,lo,hi) && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))+2<=N0 && (uintptr_t)(c0)==CB0+4*((N0-nc)+4*(nc/4)) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))<=progress_at(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0)) && FloatArray::full(((uintptr_t)(c0)),2,n_vst1_f32(V)) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),((N0-nc)+4*(nc/4)),2) * UIntArray::full(vacc0.s,2,V) which implies exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+4*(nc/4)),row_data(MR0,0,A),W,V,lo,hi) && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))+2<=N0 && (uintptr_t)(c0)==CB0+4*((N0-nc)+4*(nc/4)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),(((N0-nc)+4*(nc/4))+2))) * UIntArray::full(vacc0.s,2,V) */
 c0 += 2;
        
/*@ exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+4*(nc/4)),row_data(MR0,1,A),W,V,lo,hi) && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))+2<=N0 && (uintptr_t)(c1)==CB1+4*((N0-nc)+4*(nc/4)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),(((N0-nc)+4*(nc/4))+2))) * UIntArray::full(vacc1.s,2,V) which implies exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+4*(nc/4)),row_data(MR0,1,A),W,V,lo,hi) && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))+2<=N0 && (uintptr_t)(c1)==CB1+4*((N0-nc)+4*(nc/4)) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))<=progress_at(advance(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,1)) && FloatArray::undef_full(((uintptr_t)(c1)),2) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,1),((N0-nc)+4*(nc/4)),2) * UIntArray::full(vacc1.s,2,V) */
qcpo_vst1_f32(c1, &vacc1)  /*@ where m=2 */;
/*@ exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+4*(nc/4)),row_data(MR0,1,A),W,V,lo,hi) && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))+2<=N0 && (uintptr_t)(c1)==CB1+4*((N0-nc)+4*(nc/4)) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))<=progress_at(advance(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,1)) && FloatArray::full(((uintptr_t)(c1)),2,n_vst1_f32(V)) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,1),((N0-nc)+4*(nc/4)),2) * UIntArray::full(vacc1.s,2,V) which implies exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+4*(nc/4)),row_data(MR0,1,A),W,V,lo,hi) && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))+2<=N0 && (uintptr_t)(c1)==CB1+4*((N0-nc)+4*(nc/4)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,1),(((N0-nc)+4*(nc/4))+2))) * UIntArray::full(vacc1.s,2,V) */
 c1 += 2;
        
/*@ exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+4*(nc/4)),row_data(MR0,2,A),W,V,lo,hi) && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))+2<=N0 && (uintptr_t)(c2)==CB2+4*((N0-nc)+4*(nc/4)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,1),(((N0-nc)+4*(nc/4))+2))) * UIntArray::full(vacc2.s,2,V) which implies exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+4*(nc/4)),row_data(MR0,2,A),W,V,lo,hi) && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))+2<=N0 && (uintptr_t)(c2)==CB2+4*((N0-nc)+4*(nc/4)) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))<=progress_at(advance(advance(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,1),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,2)) && FloatArray::undef_full(((uintptr_t)(c2)),2) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,1),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,2),((N0-nc)+4*(nc/4)),2) * UIntArray::full(vacc2.s,2,V) */
qcpo_vst1_f32(c2, &vacc2)  /*@ where m=2 */;
/*@ exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+4*(nc/4)),row_data(MR0,2,A),W,V,lo,hi) && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))+2<=N0 && (uintptr_t)(c2)==CB2+4*((N0-nc)+4*(nc/4)) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))<=progress_at(advance(advance(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,1),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,2)) && FloatArray::full(((uintptr_t)(c2)),2,n_vst1_f32(V)) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,1),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,2),((N0-nc)+4*(nc/4)),2) * UIntArray::full(vacc2.s,2,V) which implies exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+4*(nc/4)),row_data(MR0,2,A),W,V,lo,hi) && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))+2<=N0 && (uintptr_t)(c2)==CB2+4*((N0-nc)+4*(nc/4)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,1),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,2),(((N0-nc)+4*(nc/4))+2))) * UIntArray::full(vacc2.s,2,V) */
 c2 += 2;
        
/*@ exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+4*(nc/4)),row_data(MR0,3,A),W,V,lo,hi) && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))+2<=N0 && (uintptr_t)(c3)==CB3+4*((N0-nc)+4*(nc/4)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,1),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,2),(((N0-nc)+4*(nc/4))+2))) * UIntArray::full(vacc3.s,2,V) which implies exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+4*(nc/4)),row_data(MR0,3,A),W,V,lo,hi) && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))+2<=N0 && (uintptr_t)(c3)==CB3+4*((N0-nc)+4*(nc/4)) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))<=progress_at(advance(advance(advance(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,1),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,2),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,3)) && FloatArray::undef_full(((uintptr_t)(c3)),2) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,1),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,2),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,3),((N0-nc)+4*(nc/4)),2) * UIntArray::full(vacc3.s,2,V) */
qcpo_vst1_f32(c3, &vacc3)  /*@ where m=2 */;
/*@ exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+4*(nc/4)),row_data(MR0,3,A),W,V,lo,hi) && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))+2<=N0 && (uintptr_t)(c3)==CB3+4*((N0-nc)+4*(nc/4)) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))<=progress_at(advance(advance(advance(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,1),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,2),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,3)) && FloatArray::full(((uintptr_t)(c3)),2,n_vst1_f32(V)) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,1),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,2),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,3),((N0-nc)+4*(nc/4)),2) * UIntArray::full(vacc3.s,2,V) which implies exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+4*(nc/4)),row_data(MR0,3,A),W,V,lo,hi) && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+4*(nc/4)) && ((N0-nc)+4*(nc/4))+2<=N0 && (uintptr_t)(c3)==CB3+4*((N0-nc)+4*(nc/4)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,1),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,2),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,3),(((N0-nc)+4*(nc/4))+2))) * UIntArray::full(vacc3.s,2,V) */
/*@ 1<=MR0 && MR0<=4 && 0<nc && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(uniform(((N0-nc)+4*(nc/4))),row_alias(MR0,0),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,1),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,2),(((N0-nc)+4*(nc/4))+2)),row_alias(MR0,3),(((N0-nc)+4*(nc/4))+2))) which implies 0<nc && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform(((N0-nc)+4*(nc/4)+2))) */
 c3 += 2;
        qcpo_vget_high_f32(&vacc0, &vacc0x0);
        qcpo_vget_high_f32(&vacc1, &vacc1x0);
        qcpo_vget_high_f32(&vacc2, &vacc2x0);
        qcpo_vget_high_f32(&vacc3, &vacc3x0);
      }
/*@ Assert exists (V0:list Z) (V1:list Z) (V2:list Z) (V3:list Z) (V4:list Z) (V5:list Z) (V6:list Z) (V7:list Z) (T0:list Z) (T1:list Z) (T2:list Z) (T3:list Z), 1<=MR0 && MR0<=4 && 0<N0 && 4<=KC0 && KC0%4==0 &&
 mr==MR0 && kc==KC0 && a==BA0 && c==BC0 && params==BP0 && a_stride==SA0 && cm_stride==SC0 && cn_stride==32 &&
 SA0>=KC0 && SA0%4==0 && SC0>=4*N0 && SC0%4==0 && 0<BA0 && 0<BW0 && 0<BC0 && 0<BP0 && probe_geometry(MR0,N0,KC0,SA0,SC0,BA0,BW0,BC0,BP0) && AB0==BA0+row_alias(MR0,0)*SA0 && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && AB1==BA0+row_alias(MR0,1)*SA0 && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && AB2==BA0+row_alias(MR0,2)*SA0 && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && AB3==BA0+row_alias(MR0,3)*SA0 && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && packed_wf(N0,(KC0/4),W,M) && vsl_ok(8,vf2) && vsl_ok(16,vf4) && 0<nc && nc<=N0 && nc<8 && (N0-nc)%8==0 && 0<=k && k<8 && k%4==0 && a0==AB0+KC0 && c0==CB0+4*((N0-nc)+2*(nc/2)) && a1==AB1+KC0 && c1==CB1+4*((N0-nc)+2*(nc/2)) && a2==AB2+KC0 && c2==CB2+4*((N0-nc)+2*(nc/2)) && a3==AB3+KC0 && c3==CB3+4*((N0-nc)+2*(nc/2)) && w==BW0+32*((KC0/4)+1)*((N0-nc)/8+1) && result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,0,A),W,T0,lo,hi) && result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,1,A),W,T1,lo,hi) && result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,2,A),W,T2,lo,hi) && result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,3,A),W,T3,lo,hi) && input_rows(MR0,BA0,SA0,(KC0/4),A) * packed_heap(BW0,N0,(KC0/4),W,M) * store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) * out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform(((N0-nc)+2*(nc/2)))) * UIntArray::full(vacc0x0.s,4,V0) * UIntArray::full(vacc0x1.s,4,V1) * UIntArray::full(vacc1x0.s,4,V2) * UIntArray::full(vacc1x1.s,4,V3) * UIntArray::full(vacc2x0.s,4,V4) * UIntArray::full(vacc2x1.s,4,V5) * UIntArray::full(vacc3x0.s,4,V6) * UIntArray::full(vacc3x1.s,4,V7) * UIntArray::full(vmax.s,4,n_vdupq_n_f32(hi)) * UIntArray::full(vmin.s,4,n_vdupq_n_f32(lo)) * UIntArray::full(vacc0.s,2,T0) * UIntArray::full(vacc1.s,2,T1) * UIntArray::full(vacc2.s,2,T2) * UIntArray::full(vacc3.s,2,T3) */
      if (nc & 1) {
        
/*@ exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,0,A),W,V,lo,hi) && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))+1<=N0 && (uintptr_t)(c0)==CB0+4*((N0-nc)+2*(nc/2)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform(((N0-nc)+2*(nc/2)))) * UIntArray::full(vacc0.s,2,V) which implies exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,0,A),W,V,lo,hi) && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))+1<=N0 && (uintptr_t)(c0)==CB0+4*((N0-nc)+2*(nc/2)) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))<=progress_at(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0)) && FloatArray::undef_full(((uintptr_t)(c0)),1) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),((N0-nc)+2*(nc/2)),1) * UIntArray::full(vacc0.s,2,V) */
qcpo_vst1_lane_f32(c0, &vacc0, 0)  /*@ where m=1 */;
/*@ exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,0,A),W,V,lo,hi) && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))+1<=N0 && (uintptr_t)(c0)==CB0+4*((N0-nc)+2*(nc/2)) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))<=progress_at(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0)) && FloatArray::full(((uintptr_t)(c0)),1,n_vst1_lane_f32(V,0)) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),((N0-nc)+2*(nc/2)),1) * UIntArray::full(vacc0.s,2,V) which implies exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,0,A),W,V,lo,hi) && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))+1<=N0 && (uintptr_t)(c0)==CB0+4*((N0-nc)+2*(nc/2)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),(((N0-nc)+2*(nc/2))+1))) * UIntArray::full(vacc0.s,2,V) */

        
/*@ exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,1,A),W,V,lo,hi) && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))+1<=N0 && (uintptr_t)(c1)==CB1+4*((N0-nc)+2*(nc/2)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),(((N0-nc)+2*(nc/2))+1))) * UIntArray::full(vacc1.s,2,V) which implies exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,1,A),W,V,lo,hi) && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))+1<=N0 && (uintptr_t)(c1)==CB1+4*((N0-nc)+2*(nc/2)) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))<=progress_at(advance(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,1)) && FloatArray::undef_full(((uintptr_t)(c1)),1) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,1),((N0-nc)+2*(nc/2)),1) * UIntArray::full(vacc1.s,2,V) */
qcpo_vst1_lane_f32(c1, &vacc1, 0)  /*@ where m=1 */;
/*@ exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,1,A),W,V,lo,hi) && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))+1<=N0 && (uintptr_t)(c1)==CB1+4*((N0-nc)+2*(nc/2)) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))<=progress_at(advance(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,1)) && FloatArray::full(((uintptr_t)(c1)),1,n_vst1_lane_f32(V,0)) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,1),((N0-nc)+2*(nc/2)),1) * UIntArray::full(vacc1.s,2,V) which implies exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,1,A),W,V,lo,hi) && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))+1<=N0 && (uintptr_t)(c1)==CB1+4*((N0-nc)+2*(nc/2)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,1),(((N0-nc)+2*(nc/2))+1))) * UIntArray::full(vacc1.s,2,V) */

        
/*@ exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,2,A),W,V,lo,hi) && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))+1<=N0 && (uintptr_t)(c2)==CB2+4*((N0-nc)+2*(nc/2)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,1),(((N0-nc)+2*(nc/2))+1))) * UIntArray::full(vacc2.s,2,V) which implies exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,2,A),W,V,lo,hi) && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))+1<=N0 && (uintptr_t)(c2)==CB2+4*((N0-nc)+2*(nc/2)) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))<=progress_at(advance(advance(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,1),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,2)) && FloatArray::undef_full(((uintptr_t)(c2)),1) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,1),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,2),((N0-nc)+2*(nc/2)),1) * UIntArray::full(vacc2.s,2,V) */
qcpo_vst1_lane_f32(c2, &vacc2, 0)  /*@ where m=1 */;
/*@ exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,2,A),W,V,lo,hi) && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))+1<=N0 && (uintptr_t)(c2)==CB2+4*((N0-nc)+2*(nc/2)) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))<=progress_at(advance(advance(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,1),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,2)) && FloatArray::full(((uintptr_t)(c2)),1,n_vst1_lane_f32(V,0)) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,1),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,2),((N0-nc)+2*(nc/2)),1) * UIntArray::full(vacc2.s,2,V) which implies exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,2,A),W,V,lo,hi) && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))+1<=N0 && (uintptr_t)(c2)==CB2+4*((N0-nc)+2*(nc/2)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,1),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,2),(((N0-nc)+2*(nc/2))+1))) * UIntArray::full(vacc2.s,2,V) */

        
/*@ exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,3,A),W,V,lo,hi) && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))+1<=N0 && (uintptr_t)(c3)==CB3+4*((N0-nc)+2*(nc/2)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,1),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,2),(((N0-nc)+2*(nc/2))+1))) * UIntArray::full(vacc3.s,2,V) which implies exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,3,A),W,V,lo,hi) && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))+1<=N0 && (uintptr_t)(c3)==CB3+4*((N0-nc)+2*(nc/2)) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))<=progress_at(advance(advance(advance(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,1),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,2),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,3)) && FloatArray::undef_full(((uintptr_t)(c3)),1) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,1),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,2),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,3),((N0-nc)+2*(nc/2)),1) * UIntArray::full(vacc3.s,2,V) */
qcpo_vst1_lane_f32(c3, &vacc3, 0)  /*@ where m=1 */;
/*@ exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,3,A),W,V,lo,hi) && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))+1<=N0 && (uintptr_t)(c3)==CB3+4*((N0-nc)+2*(nc/2)) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))<=progress_at(advance(advance(advance(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,1),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,2),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,3)) && FloatArray::full(((uintptr_t)(c3)),1,n_vst1_lane_f32(V,0)) * out_frame(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,1),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,2),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,3),((N0-nc)+2*(nc/2)),1) * UIntArray::full(vacc3.s,2,V) which implies exists (V:list Z), result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,3,A),W,V,lo,hi) && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && 0<=(N0-nc) && 0<=((N0-nc)+2*(nc/2)) && ((N0-nc)+2*(nc/2))+1<=N0 && (uintptr_t)(c3)==CB3+4*((N0-nc)+2*(nc/2)) && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,1),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,2),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,3),(((N0-nc)+2*(nc/2))+1))) * UIntArray::full(vacc3.s,2,V) */
/*@ 1<=MR0 && MR0<=4 && 0<nc && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,advance(advance(advance(advance(uniform(((N0-nc)+2*(nc/2))),row_alias(MR0,0),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,1),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,2),(((N0-nc)+2*(nc/2))+1)),row_alias(MR0,3),(((N0-nc)+2*(nc/2))+1))) which implies 0<nc && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform(((N0-nc)+2*(nc/2)+1))) */

      }
/*@ Assert exists (V0:list Z) (V1:list Z) (V2:list Z) (V3:list Z) (V4:list Z) (V5:list Z) (V6:list Z) (V7:list Z) (T0:list Z) (T1:list Z) (T2:list Z) (T3:list Z), 1<=MR0 && MR0<=4 && 0<N0 && 4<=KC0 && KC0%4==0 &&
 mr==MR0 && kc==KC0 && a==BA0 && c==BC0 && params==BP0 && a_stride==SA0 && cm_stride==SC0 && cn_stride==32 &&
 SA0>=KC0 && SA0%4==0 && SC0>=4*N0 && SC0%4==0 && 0<BA0 && 0<BW0 && 0<BC0 && 0<BP0 && probe_geometry(MR0,N0,KC0,SA0,SC0,BA0,BW0,BC0,BP0) && AB0==BA0+row_alias(MR0,0)*SA0 && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && AB1==BA0+row_alias(MR0,1)*SA0 && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && AB2==BA0+row_alias(MR0,2)*SA0 && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && AB3==BA0+row_alias(MR0,3)*SA0 && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && packed_wf(N0,(KC0/4),W,M) && vsl_ok(8,vf2) && vsl_ok(16,vf4) && 0<nc && nc<=N0 && nc<8 && (N0-nc)%8==0 && 0<=k && k<8 && k%4==0 && a0==AB0+KC0 && c0==CB0+4*((N0-nc)+2*(nc/2)) && a1==AB1+KC0 && c1==CB1+4*((N0-nc)+2*(nc/2)) && a2==AB2+KC0 && c2==CB2+4*((N0-nc)+2*(nc/2)) && a3==AB3+KC0 && c3==CB3+4*((N0-nc)+2*(nc/2)) && w==BW0+32*((KC0/4)+1)*((N0-nc)/8+1) && result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,0,A),W,T0,lo,hi) && result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,1,A),W,T1,lo,hi) && result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,2,A),W,T2,lo,hi) && result_vec(2,N0,(KC0/4),((N0-nc)+2*(nc/2)),row_data(MR0,3,A),W,T3,lo,hi) && input_rows(MR0,BA0,SA0,(KC0/4),A) * packed_heap(BW0,N0,(KC0/4),W,M) * store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) * out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform(N0)) * UIntArray::full(vacc0x0.s,4,V0) * UIntArray::full(vacc0x1.s,4,V1) * UIntArray::full(vacc1x0.s,4,V2) * UIntArray::full(vacc1x1.s,4,V3) * UIntArray::full(vacc2x0.s,4,V4) * UIntArray::full(vacc2x1.s,4,V5) * UIntArray::full(vacc3x0.s,4,V6) * UIntArray::full(vacc3x1.s,4,V7) * UIntArray::full(vmax.s,4,n_vdupq_n_f32(hi)) * UIntArray::full(vmin.s,4,n_vdupq_n_f32(lo)) * UIntArray::full(vacc0.s,2,T0) * UIntArray::full(vacc1.s,2,T1) * UIntArray::full(vacc2.s,2,T2) * UIntArray::full(vacc3.s,2,T3) */
      nc = 0;
    }
  }
/*@ Inv 1<=MR0 && MR0<=4 && 0<N0 && 4<=KC0 && KC0%4==0 &&
 mr==MR0 && kc==KC0 && a==BA0 && c==BC0 && params==BP0 && a_stride==SA0 && cm_stride==SC0 && cn_stride==32 &&
 SA0>=KC0 && SA0%4==0 && SC0>=4*N0 && SC0%4==0 && 0<BA0 && 0<BW0 && 0<BC0 && 0<BP0 && probe_geometry(MR0,N0,KC0,SA0,SC0,BA0,BW0,BC0,BP0) && AB0==BA0+row_alias(MR0,0)*SA0 && CB0==BC0+row_alias(MR0,0)*SC0 && 0<=row_alias(MR0,0) && row_alias(MR0,0)<MR0 && AB1==BA0+row_alias(MR0,1)*SA0 && CB1==BC0+row_alias(MR0,1)*SC0 && 0<=row_alias(MR0,1) && row_alias(MR0,1)<MR0 && AB2==BA0+row_alias(MR0,2)*SA0 && CB2==BC0+row_alias(MR0,2)*SC0 && 0<=row_alias(MR0,2) && row_alias(MR0,2)<MR0 && AB3==BA0+row_alias(MR0,3)*SA0 && CB3==BC0+row_alias(MR0,3)*SC0 && 0<=row_alias(MR0,3) && row_alias(MR0,3)<MR0 && packed_wf(N0,(KC0/4),W,M) && vsl_ok(8,vf2) && vsl_ok(16,vf4) && 0<=nc && nc<=N0 && cursor_state(N0,(KC0/4),BW0,AB0,AB1,AB2,AB3,CB0,CB1,CB2,CB3,nc,w,a0,a1,a2,a3,c0,c1,c2,c3) && input_rows(MR0,BA0,SA0,(KC0/4),A) * packed_heap(BW0,N0,(KC0/4),W,M) * store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) * out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform((N0-nc))) */
while (nc != 0);
/*@ 1<=MR0 && MR0<=4 && out_state(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi,uniform(N0)) which implies output_done(MR0,BC0,SC0,N0,(KC0/4),A,W,lo,hi) */
}
