typedef unsigned long long size_t;
struct xnn_f32_minmax_params { struct { float min;float max; } scalar; };
/* Original-body contracts under the MSG-02d scope. These declarations are
   proof obligations, not evidence that the C function bodies are verified. */
/*@ Import Coq Require Import C04Spec.Model */
/*@ Extern Coq (ROMap :: *) (OutState :: *) */
/*@ Extern Coq
 (ro_data : ROMap -> Assertion)
 (out_data : list Z -> OutState -> Assertion)
 (get : ROMap -> Z -> fp32)
 (present : ROMap -> Z -> Prop)
 (input_domain : ROMap -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (b_prefix_domain : ROMap -> Z -> Z -> Z -> Z -> Prop)
 (output_layout : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (output_owned : list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (named_A : ROMap -> OutState -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> OutState)
 (named_B : ROMap -> OutState -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> OutState)
 (state_related : OutState -> OutState -> Prop)
 (unwritten_frame : OutState -> OutState -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop) */

/*@ Import Coq Require Import C04Spec.Memory C04Spec.StructsNeon */
/*@ Extern Coq (FloatArray::full : Z -> Z -> list fp32 -> Assertion) (loan_frame : ROMap -> Z -> Z -> Assertion) (snapshot : ROMap -> Z -> Z -> list fp32) (cell_frame : ROMap -> Z -> Assertion) */

/*@ Import Coq Require Import C04Spec.DomainFacts */
/*@ Extern Coq (row_base : Z -> Z -> Z -> Z -> Z -> Z) */

/*@ Import Coq Require Import NeonLib.NeonLib C04Join.OutputMemory C04Join.OutputBridge C04Join.OutputWindowsAll */
/*@ Extern Coq (output_window : list Z -> Z -> Z -> Prop)
 (FloatArray::undef_full : Z -> Z -> Assertion)
 (n_vst1_f32 : list Z -> list fp32)
 (out_loan_two : list Z -> OutState -> Z -> Assertion)
 (put_store_two : OutState -> Z -> list Z -> OutState) */

/*@ Extern Coq (FloatArray::mixed_full : Z -> Z -> list (option fp32) -> Assertion) (some_all : {A} -> list A -> list (option A)) */
/*@ Import Coq Require Import C04Lane.OutputLane */
/*@ Extern Coq (out_loan_one : list Z -> OutState -> Z -> Assertion)
 (put_store_lane : OutState -> Z -> list Z -> Z -> OutState)
 (n_vst1q_lane_f32 : list Z -> Z -> list fp32) */

/*@ Import Coq Require Import C04Rvv.CellRead */
/*@ Extern Coq (b_cell_loan : ROMap -> Z -> Assertion) */

/*@ Extern Coq (bits32 : fp32 -> Z) */

/*@ Import Coq Require Import C04Rvv.RowPrefixFacts C04Rvv.OutputSpan VektoRvv.RvvModel */
/*@ Extern Coq (b_output_loan : list Z -> OutState -> Z -> Z -> Assertion)
 (b_put_store : OutState -> Z -> Z -> list Z -> OutState)
 (rv_vse_f32_list : Z -> list Z -> list fp32) */

/*@ Extern Coq (window : ROMap -> Z -> Z -> Prop) */

/*@ Import Coq Require Import C04Rvv.OutputRead */
/*@ Extern Coq (output_readable : list Z -> OutState -> Z -> Z -> fp32 -> Prop)
 (output_read_loan : list Z -> OutState -> Z -> fp32 -> Assertion) */

/*@ Import Coq Require Import C04Bridge.Cex C04Rvv.CounterexampleCells C04Rvv.SpecFacts C04Rvv.ComparatorFacts */
/*@ Extern Coq (witness_memory : ROMap)
 (witness_input : Z) (witness_zero : Z) (witness_weights : Z) (witness_output : Z) (witness_params : Z)
 (lo25 : Z) (hi25 : Z) (of32 : Z -> fp32) (vsl_ok : Z -> (Z -> Z) -> Prop)
 (fp_related : fp32 -> fp32 -> Prop) (fp32_eq : fp32 -> fp32 -> Prop)
 (witness_A_from : OutState -> OutState) (witness_B_from : OutState -> OutState)
 (sequential_witness : OutState -> OutState -> OutState -> Prop) */
/*@ include strategies "specmemory.strategies" */

void test_neon(
    size_t input_height,
    size_t input_width,
    size_t output_y_start,
    size_t output_y_end,
    const float* input,
    const float* zero,
    const float* weights,
    float* output,
    size_t input_padding_top,
    size_t output_channels,
    size_t output_height_stride,
    size_t output_channel_stride,
    const struct xnn_f32_minmax_params* restrict params)
/*@ With (F:ROMap) (O:OutState) (W:list Z) (H:Z) (N:Z) (Start:Z) (End:Z) (Input:Z) (Zero:Z) (Weights:Z) (Output:Z) (Top:Z) (Cn:Z) (Hs:Z) (Cs:Z) (Params:Z) (Lo:fp32) (Hi:fp32) Require (input_height==H) && (input_width==N) && (output_y_start==Start) && (output_y_end==End) && (input==Input) && (zero==Zero) && (weights==Weights) && (output==Output) && (input_padding_top==Top) && (output_channels==Cn) && (output_height_stride==Hs) && (output_channel_stride==Cs) && (params==Params) && input_domain(F,Input,Zero,Weights,Params,H,N,Top,Start,End,Cn) && output_layout(Output,Hs,Cs,H,N,Cn,End) && output_owned(W,Output,Hs,Cs,Cn,Start,End,(N+1)/2) && present(F,&(params->scalar.min)) && present(F,&(params->scalar.max)) && bits32(get(F,&(params->scalar.min)))==bits32(Lo) && bits32(get(F,&(params->scalar.max)))==bits32(Hi) && 0<H && 0<N && 0<Cn && 0<=Top && Top<=1 && 0<=Start && Start<End && ro_data(F) * out_data(W,O) Ensure exists (OA:OutState), state_related(OA,named_A(F,O,Input,Zero,Weights,Output,H,N,Top,Cn,Hs,Cs,Start,End,bits32(Lo),bits32(Hi))) && unwritten_frame(O,OA,Output,Hs,Cs,Cn,Start,End,(N+1)/2) && ro_data(F) * out_data(W,OA) */;
void test_rvv(
    size_t input_height,
    size_t input_width,
    size_t output_y_start,
    size_t output_y_end,
    const float* input,
    const float* zero,
    const float* weights,
    float* output,
    size_t input_padding_top,
    size_t output_channels,
    size_t output_height_stride,
    size_t output_channel_stride,
    const struct xnn_f32_minmax_params* restrict params)
/*@ With (vf:Z->Z) (F:ROMap) (O:OutState) (W:list Z) (H:Z) (N:Z) (Start:Z) (End:Z) (Input:Z) (Zero:Z) (Weights:Z) (Output:Z) (Top:Z) (Cn:Z) (Hs:Z) (Cs:Z) (Params:Z) (Lo:fp32) (Hi:fp32) Require vsl_ok(16,vf) && (input_height==H) && (input_width==N) && (output_y_start==Start) && (output_y_end==End) && (input==Input) && (zero==Zero) && (weights==Weights) && (output==Output) && (input_padding_top==Top) && (output_channels==Cn) && (output_height_stride==Hs) && (output_channel_stride==Cs) && (params==Params) && input_domain(F,Input,Zero,Weights,Params,H,N,Top,Start,End,Cn) && output_layout(Output,Hs,Cs,H,N,Cn,End) && output_owned(W,Output,Hs,Cs,Cn,Start,End,(N+1)/2) && present(F,&(params->scalar.min)) && present(F,&(params->scalar.max)) && bits32(get(F,&(params->scalar.min)))==bits32(Lo) && bits32(get(F,&(params->scalar.max)))==bits32(Hi) && 0<H && 0<N && 0<Cn && 0<=Top && Top<=1 && 0<=Start && Start<End && b_prefix_domain(F,Input,Zero,H,N) && ro_data(F) * out_data(W,O) Ensure ro_data(F) * out_data(W,named_B(F,O,Input,Zero,Weights,Output,H,N,Top,Cn,Hs,Cs,Start,End,bits32(Lo),bits32(Hi))) */;
int compare_witness_pixel(const float *x,const float *y)
/*@ With (a:fp32)
 Require fp_related(a,of32(0)) && !fp32_eq(a,of32(1065353216)) && data_at(x,float,a) * data_at(y,float,of32(1065353216))
 Ensure __return==1 && data_at(x@pre,float,a) * data_at(y@pre,float,of32(1065353216)) */
{
 return *x != *y;
}

/* The C sequence reuses one output buffer. The checked mathematical
 * witness differs at the selected written cell for every initial output map. */
/* [VEKTO-M-field-distinct]: valid float field addresses with disjoint four-byte
 * regions, used only by the originals_differ witness; no field offsets. */
/*@ Import Coq Require Import C04Spec.CounterexampleWitness C04Witness.SymbolicData C04Witness.Numerical C04Witness.CallFacts */
/*@ Extern Coq (cex_min_addr : Z -> Z) (cex_max_addr : Z -> Z) (cex_field_distinct : Z -> Prop)
 (slot_ok : Z -> Prop) (read_map : Z -> Z -> Z -> ROMap)
 (sym_A : Z -> Z -> Z -> OutState -> OutState)
 (sym_B : Z -> Z -> Z -> OutState -> OutState)
 (sym_sequential : Z -> Z -> Z -> OutState -> OutState -> OutState -> Prop) */
int originals_differ(const float *input,const float *zero,const float *weights,float *output,const struct xnn_f32_minmax_params *params)
/*@ With (T:Z) (F:ROMap) (O:OutState) (W:list Z) (vf:Z -> Z)
 Require vsl_ok(16,vf) && slot_ok(T) && cex_field_distinct(params) && F==read_map(T,cex_min_addr(params),cex_max_addr(params)) && input==T+4096 && zero==T+12288 && weights==T+8192 && output==T+20480 && params==4 &&
 input_domain(F,input,zero,weights,params,5,5,1,0,3,4) && output_layout(output,12,36,5,5,4,3) && output_owned(W,output,12,36,4,0,3,3) &&
 present(F,&params->scalar.min) && present(F,&params->scalar.max) && bits32(get(F,&params->scalar.min))==bits32(of32(lo25)) && bits32(get(F,&params->scalar.max))==bits32(of32(hi25)) && ro_data(F) * out_data(W,O)
 Ensure exists (OA:OutState) (OB:OutState), __return==1 && sym_sequential(T,cex_min_addr(4),cex_max_addr(4),O,OA,OB) && ro_data(F) * out_data(W,OB) */
{
 test_neon(5,5,0,3,input,zero,weights,output,1,4,12,36,params) /*@ where F=F,O=O,W=W,Lo=of32(lo25),Hi=of32(hi25) */;
 /*@ Assert exists (OA:OutState) (a:fp32), vsl_ok(16,vf) && slot_ok(T) && cex_field_distinct(params) && F==read_map(T,cex_min_addr(params),cex_max_addr(params)) && input==T+4096 && zero==T+12288 && weights==T+8192 && output==T+20480 && params==4 &&
 input_domain(F,input,zero,weights,params,5,5,1,0,3,4) && output_layout(output,12,36,5,5,4,3) && output_owned(W,output,12,36,4,0,3,3) &&
 present(F,&params->scalar.min) && present(F,&params->scalar.max) && bits32(get(F,&params->scalar.min))==bits32(of32(lo25)) && bits32(get(F,&params->scalar.max))==bits32(of32(hi25)) && state_related(OA,sym_A(T,cex_min_addr(params),cex_max_addr(params),O)) &&
 output_readable(W,OA,(size_t)output,4,a) && fp_related(a,of32(0)) && !fp32_eq(a,of32(1065353216)) &&
 ro_data(F) * out_data(W,OA) */
 float first=output[4];
 test_rvv(5,5,0,3,input,zero,weights,output,1,4,12,36,params) /*@ where vf=vf,F=F,W=W,Lo=of32(lo25),Hi=of32(hi25) */;
 /*@ Assert exists (OA:OutState) (OB:OutState), vsl_ok(16,vf) && slot_ok(T) && cex_field_distinct(params) && F==read_map(T,cex_min_addr(params),cex_max_addr(params)) && input==T+4096 && zero==T+12288 && weights==T+8192 && output==T+20480 && params==4 &&
 input_domain(F,input,zero,weights,params,5,5,1,0,3,4) && output_layout(output,12,36,5,5,4,3) && output_owned(W,output,12,36,4,0,3,3) &&
 present(F,&params->scalar.min) && present(F,&params->scalar.max) && bits32(get(F,&params->scalar.min))==bits32(of32(lo25)) && bits32(get(F,&params->scalar.max))==bits32(of32(hi25)) &&
 sym_sequential(T,cex_min_addr(params),cex_max_addr(params),O,OA,OB) && fp_related(first,of32(0)) && !fp32_eq(first,of32(1065353216)) &&
 output_readable(W,OB,(size_t)output,4,of32(1065353216)) && ro_data(F) * out_data(W,OB) */
 return compare_witness_pixel(&first,output+4);
}
