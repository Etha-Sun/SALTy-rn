#ifndef GENERATED_SPEC_H
#define GENERATED_SPEC_H
#include "shim.h"

 
void test_neon(
    size_t batch,
    const float* input,
    float* output,
    const struct xnn_f32_default_params* restrict params) XNN_OOB_READS;

 
void test_rvv(
    size_t batch,
    const float* input,
    float* output,
    const struct xnn_f32_default_params* restrict params) XNN_OOB_READS;

 
int equivalent(size_t n,const float *input,float *left,float *right);
#endif
