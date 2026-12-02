/* Original-body contracts under the approved MSG-fresh2 scope. These declarations are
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
/*@ With (vf:Z->Z) (F:ROMap) (O:OutState) (W:list Z) (H:Z) (N:Z) (Start:Z) (End:Z) (Input:Z) (Zero:Z) (Weights:Z) (Output:Z) (Top:Z) (Cn:Z) (Hs:Z) (Cs:Z) (Params:Z) (Lo:fp32) (Hi:fp32) Require vsl_ok(C04_VLMAX,vf) && (input_height==H) && (input_width==N) && (output_y_start==Start) && (output_y_end==End) && (input==Input) && (zero==Zero) && (weights==Weights) && (output==Output) && (input_padding_top==Top) && (output_channels==Cn) && (output_height_stride==Hs) && (output_channel_stride==Cs) && (params==Params) && input_domain(F,Input,Zero,Weights,Params,H,N,Top,Start,End,Cn) && output_layout(Output,Hs,Cs,H,N,Cn,End) && output_owned(W,Output,Hs,Cs,Cn,Start,End,(N+1)/2) && present(F,&(params->scalar.min)) && present(F,&(params->scalar.max)) && bits32(get(F,&(params->scalar.min)))==bits32(Lo) && bits32(get(F,&(params->scalar.max)))==bits32(Hi) && 0<H && 0<N && 0<Cn && 0<=Top && Top<=1 && 0<=Start && Start<End && b_prefix_domain(F,Input,Zero,H,N) && ro_data(F) * out_data(W,O) Ensure ro_data(F) * out_data(W,named_B(F,O,Input,Zero,Weights,Output,H,N,Top,Cn,Hs,Cs,Start,End,bits32(Lo),bits32(Hi))) */;
