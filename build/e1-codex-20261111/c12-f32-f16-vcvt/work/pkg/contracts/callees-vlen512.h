void test_neon(
    size_t batch,
    const float* input,
    uint16_t* output,
    const void* params)
/*@ With (F : list fp32)
 Require sizeof(float)==4 && sizeof(unsigned short)==2 && sizeof(unsigned char)==1 && 0<batch && batch%4==0 && input!=0 && output!=0 &&
  0 <= (size_t)input && (size_t)input+batch+12 <= (2*9223372036854775807+2) &&
  0 <= (size_t)output && (size_t)output+batch/2 <= (2*9223372036854775807+2) &&
  Zlength(F)==batch/4 && FloatArray::mixed_full(input,batch/4+3,some_pre(F,3)) * UShortArray::undef_full(output,batch/4)
 Ensure FloatArray::mixed_full(input@pre,batch@pre/4+3,some_pre(F,3)) * UShortArray::full(output@pre,batch@pre/4,c12_amap(F)) */;

void test_rvv(
    size_t batch,
    const float* input,
    uint16_t* output,
    const void* params)
/*@ With (F : list fp32) (vchoose : Z -> Z)
 Require sizeof(float)==4 && sizeof(unsigned short)==2 && 0 < batch && batch % 4 == 0 && input != 0 && output != 0 &&
         0 <= input && (size_t)input + batch <= (2 * 9223372036854775807 + 2) &&
         0 <= output && (size_t)output + batch/2 <= (2 * 9223372036854775807 + 2) &&
         vsl_ok(128, vchoose) && FloatArray::full(input, batch/4, F) * UShortArray::undef_full(output, batch/4)
 Ensure FloatArray::full(input@pre, batch@pre/4, F) *
        UShortArray::full(output@pre, batch@pre/4, c12_bmap(F)) */;
