/* [VEKTO-C-018] Distinct input and output resources.
 * [VEKTO-C-017] Logical inputs are non-NaN; infinities are admitted. Three arbitrary padding floats are readable by NEON.
 * The callee contracts are extracted verbatim from the proved kernels. */
int equivalent(size_t batch,const float* input,unsigned short* out_neon,unsigned short* out_rvv,const void* params)
/*@ With (F : list fp32) (vchoose : Z -> Z)
 Require sizeof(float)==4 && sizeof(unsigned short)==2 && sizeof(unsigned char)==1 &&
  0<batch && batch%4==0 && input!=0 && out_neon!=0 && out_rvv!=0 &&
  0<=(size_t)input && (size_t)input+batch+12<=(2*9223372036854775807+2) &&
  0<=(size_t)out_neon && (size_t)out_neon+batch/2<=(2*9223372036854775807+2) &&
  0<=(size_t)out_rvv && (size_t)out_rvv+batch/2<=(2*9223372036854775807+2) &&
  c12_no_nan(F) && Zlength(F)==batch/4 && vsl_ok(@CAP@,vchoose) &&
  FloatArray::mixed_full(input,batch/4+3,some_pre(F,3)) *
  UShortArray::undef_full(out_neon,batch/4) * UShortArray::undef_full(out_rvv,batch/4)
 Ensure __return==1 && FloatArray::mixed_full(input@pre,batch@pre/4+3,some_pre(F,3)) *
  UShortArray::full(out_neon@pre,batch@pre/4,c12_amap(F)) * UShortArray::full(out_rvv@pre,batch@pre/4,c12_amap(F)) */
{
 test_neon(batch,input,out_neon,params);
 /*@ FloatArray::mixed_full(input,batch/4+3,some_pre(F,3)) which implies
  FloatArray::full(input,batch/4,F) * FloatArray::mixed_full(input+batch/4,3,c12_padding) */
 test_rvv(batch,input,out_rvv,params) /*@ where F=F,vchoose=vchoose */;
 /*@ FloatArray::full(input,batch/4,F) * FloatArray::mixed_full(input+batch/4,3,c12_padding) which implies
  FloatArray::mixed_full(input,batch/4+3,some_pre(F,3)) */
 /*@ c12_no_nan(F) && UShortArray::full(out_rvv,batch/4,c12_bmap(F)) which implies UShortArray::full(out_rvv,batch/4,c12_amap(F)) */
 return compare_outputs(out_neon,out_rvv,batch/4) /*@ where L=c12_amap(F) */;
}
