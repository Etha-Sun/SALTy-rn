typedef unsigned char uint8_t; typedef short int16_t; typedef int int32_t; typedef unsigned long long size_t;
struct xnn_qu8_add_minmax_params {
  struct {
    uint8_t a_zero_point;
    uint8_t b_zero_point;
    int32_t bias;
    int32_t a_multiplier;
    int32_t b_multiplier;
    int32_t shift;
    int16_t output_zero_point;
    uint8_t output_min;
    uint8_t output_max;
  } scalar;
};
/*@ Import Coq Require Import C13.Quantized */
/*@ Import Coq Require Import VektoRvv.RvvModel */
/*@ Extern Coq (UCharArray::full:Z -> Z -> list Z -> Assertion)
 (UCharArray::undef_full:Z -> Z -> Assertion)
 (Zlength:{A} -> list A -> Z) (vsl_ok:Z -> (Z -> Z) -> Prop)
 (c13_values: Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> list Z) */
void test_neon(size_t batch,const uint8_t* input_a,const uint8_t* input_b,uint8_t* output,const struct xnn_qu8_add_minmax_params* restrict params)
/*@ With (A:list Z) (B:list Z) (Az:Z) (Bz:Z) (Bias:Z) (Ma:Z) (Mb:Z) (Sh:Z) (Oz:Z) (Lo:Z) (Hi:Z) (vf:Z -> Z)
 Require 0<batch && batch<=18446744073709551608 && input_a!=0 && input_b!=0 && output!=0 && params!=0 &&
         0<=Az && Az<=255 && 0<=Bz && Bz<=255 && -2097152<=Ma && Ma<=2097152 && -2097152<=Mb && Mb<=2097152 && 12<=Sh && Sh<=30 && 0<=Oz && Oz<=255 && 0<=Lo && Lo<=255 && 0<=Hi && Hi<=255 && -2147483648<=Bias && Bias<=2147483647 && vsl_ok(32,vf) &&
         Zlength(A)==batch+7 && Zlength(B)==batch+7 &&
         UCharArray::full(input_a,batch+7,A) * UCharArray::full(input_b,batch+7,B) * UCharArray::undef_full(output,batch) * store(&(params->scalar.a_zero_point), unsigned char, Az) * store(&(params->scalar.b_zero_point), unsigned char, Bz) * store(&(params->scalar.bias), int, Bias) * store(&(params->scalar.a_multiplier), int, Ma) * store(&(params->scalar.b_multiplier), int, Mb) * store(&(params->scalar.shift), int, Sh) * store(&(params->scalar.output_zero_point), short, Oz) * store(&(params->scalar.output_min), unsigned char, Lo) * store(&(params->scalar.output_max), unsigned char, Hi)
 Ensure UCharArray::full(input_a@pre,batch@pre+7,A) * UCharArray::full(input_b@pre,batch@pre+7,B) *
        UCharArray::full(output@pre,batch@pre,c13_values(batch@pre,Az,Bz,Ma,Mb,Sh,Oz,Lo,Hi,A,B)) * store(&(params->scalar.a_zero_point), unsigned char, Az) * store(&(params->scalar.b_zero_point), unsigned char, Bz) * store(&(params->scalar.bias), int, Bias) * store(&(params->scalar.a_multiplier), int, Ma) * store(&(params->scalar.b_multiplier), int, Mb) * store(&(params->scalar.shift), int, Sh) * store(&(params->scalar.output_zero_point), short, Oz) * store(&(params->scalar.output_min), unsigned char, Lo) * store(&(params->scalar.output_max), unsigned char, Hi) */;

void test_rvv(size_t batch,const uint8_t* input_a,const uint8_t* input_b,uint8_t* output,const struct xnn_qu8_add_minmax_params* restrict params)
/*@ With (A:list Z) (B:list Z) (Az:Z) (Bz:Z) (Bias:Z) (Ma:Z) (Mb:Z) (Sh:Z) (Oz:Z) (Lo:Z) (Hi:Z) (vf:Z -> Z)
 Require 0<batch && batch<=18446744073709551608 && input_a!=0 && input_b!=0 && output!=0 && params!=0 &&
         0<=Az && Az<=255 && 0<=Bz && Bz<=255 && -2097152<=Ma && Ma<=2097152 && -2097152<=Mb && Mb<=2097152 && 12<=Sh && Sh<=30 && 0<=Oz && Oz<=255 && 0<=Lo && Lo<=255 && 0<=Hi && Hi<=255 && -2147483648<=Bias && Bias<=2147483647 && vsl_ok(32,vf) &&
         Zlength(A)==batch+7 && Zlength(B)==batch+7 &&
         UCharArray::full(input_a,batch+7,A) * UCharArray::full(input_b,batch+7,B) * UCharArray::undef_full(output,batch) * store(&(params->scalar.a_zero_point), unsigned char, Az) * store(&(params->scalar.b_zero_point), unsigned char, Bz) * store(&(params->scalar.bias), int, Bias) * store(&(params->scalar.a_multiplier), int, Ma) * store(&(params->scalar.b_multiplier), int, Mb) * store(&(params->scalar.shift), int, Sh) * store(&(params->scalar.output_zero_point), short, Oz) * store(&(params->scalar.output_min), unsigned char, Lo) * store(&(params->scalar.output_max), unsigned char, Hi)
 Ensure UCharArray::full(input_a@pre,batch@pre+7,A) * UCharArray::full(input_b@pre,batch@pre+7,B) *
        UCharArray::full(output@pre,batch@pre,c13_values(batch@pre,Az,Bz,Ma,Mb,Sh,Oz,Lo,Hi,A,B)) * store(&(params->scalar.a_zero_point), unsigned char, Az) * store(&(params->scalar.b_zero_point), unsigned char, Bz) * store(&(params->scalar.bias), int, Bias) * store(&(params->scalar.a_multiplier), int, Ma) * store(&(params->scalar.b_multiplier), int, Mb) * store(&(params->scalar.shift), int, Sh) * store(&(params->scalar.output_zero_point), short, Oz) * store(&(params->scalar.output_min), unsigned char, Lo) * store(&(params->scalar.output_max), unsigned char, Hi) */;

int compare_outputs(size_t n,const uint8_t* left,const uint8_t* right)
/*@ With (L:list Z)
 Require 0<n && n<=18446744073709551608 && UCharArray::full(left,n,L) * UCharArray::full(right,n,L)
 Ensure __return==1 && UCharArray::full(left@pre,n@pre,L) * UCharArray::full(right@pre,n@pre,L) */
{
 size_t i=0;
 /*@ Inv 0<=i && i<=n && n==n@pre && left==left@pre && right==right@pre &&
     0<n && n<=18446744073709551608 && UCharArray::full(left,n,L) * UCharArray::full(right,n,L) */
 while(i<n) {
   if(left[i]!=right[i]) return 0;
   i++;
 }
 return 1;
}
int equivalent(size_t n,const uint8_t* input_a,const uint8_t* input_b,uint8_t* left,uint8_t* right,const struct xnn_qu8_add_minmax_params* params)
/*@ With (A:list Z) (B:list Z) (Az:Z) (Bz:Z) (Bias:Z) (Ma:Z) (Mb:Z) (Sh:Z) (Oz:Z) (Lo:Z) (Hi:Z) (vf:Z -> Z)

 Require 0<n && n<=18446744073709551608 && input_a!=0 && input_b!=0 && left!=0 && right!=0 && params!=0 &&
         0<=Az && Az<=255 && 0<=Bz && Bz<=255 && -2097152<=Ma && Ma<=2097152 && -2097152<=Mb && Mb<=2097152 && 12<=Sh && Sh<=30 && 0<=Oz && Oz<=255 && 0<=Lo && Lo<=255 && 0<=Hi && Hi<=255 && -2147483648<=Bias && Bias<=2147483647 && vsl_ok(32,vf) &&
         Zlength(A)==n+7 && Zlength(B)==n+7 &&
         UCharArray::full(input_a,n+7,A) * UCharArray::full(input_b,n+7,B) * UCharArray::undef_full(left,n) * UCharArray::undef_full(right,n) * store(&(params->scalar.a_zero_point), unsigned char, Az) * store(&(params->scalar.b_zero_point), unsigned char, Bz) * store(&(params->scalar.bias), int, Bias) * store(&(params->scalar.a_multiplier), int, Ma) * store(&(params->scalar.b_multiplier), int, Mb) * store(&(params->scalar.shift), int, Sh) * store(&(params->scalar.output_zero_point), short, Oz) * store(&(params->scalar.output_min), unsigned char, Lo) * store(&(params->scalar.output_max), unsigned char, Hi)

 Ensure __return==1 && UCharArray::full(input_a@pre,n@pre+7,A) * UCharArray::full(input_b@pre,n@pre+7,B) *
        UCharArray::full(left@pre,n@pre,c13_values(n@pre,Az,Bz,Ma,Mb,Sh,Oz,Lo,Hi,A,B)) * UCharArray::full(right@pre,n@pre,c13_values(n@pre,Az,Bz,Ma,Mb,Sh,Oz,Lo,Hi,A,B)) * store(&(params->scalar.a_zero_point), unsigned char, Az) * store(&(params->scalar.b_zero_point), unsigned char, Bz) * store(&(params->scalar.bias), int, Bias) * store(&(params->scalar.a_multiplier), int, Ma) * store(&(params->scalar.b_multiplier), int, Mb) * store(&(params->scalar.shift), int, Sh) * store(&(params->scalar.output_zero_point), short, Oz) * store(&(params->scalar.output_min), unsigned char, Lo) * store(&(params->scalar.output_max), unsigned char, Hi) */
{
 test_neon(n,input_a,input_b,left,params);
 test_rvv(n,input_a,input_b,right,params);
 return compare_outputs(n,left,right);
}
