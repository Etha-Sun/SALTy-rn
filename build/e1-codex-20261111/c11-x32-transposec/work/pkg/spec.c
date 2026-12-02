/* Public sequential composition. Complete body certificates are required
 * for both declarations below. The output option-valued frame is preserved. */
#include "contracts/unified/rvv/rvv_contracts_vlen128.h"
/*@ Import Coq Require Import XtRvv.NeonModel */
/*@ Extern Coq (UIntArray::mixed_full : Z -> Z -> list (option Z) -> Assertion)
 (xt_nin : Z -> Z -> Z -> Z) (xt_nout : Z -> Z -> Z -> Z)
 (xt_rd : Z -> Z -> Z) (xt_doz : Z -> Z -> Z) (xt_ispo2 : Z -> Z)
 (xt_strideok : Z -> Z -> Z -> Z) (xt_ok : Z -> Z -> Z -> Z)
 (xt_mpart : list Z -> list (option Z) -> Z -> Z -> Z -> Z -> Z -> Z -> list (option Z))
 (xt_result : list Z -> list (option Z) -> Z -> Z -> Z -> Z -> list (option Z))
 (xt_lane0 : list Z -> list Z)
 (xt_mput : list (option Z) -> Z -> list Z -> list (option Z)) */
#define XNN_OOB_READS
/*@ include strategies "arrays.strategies" */
void test_neon(
    const uint32_t* input,
    uint32_t* output,
    size_t input_stride,
    size_t output_stride,
    size_t block_width,
    size_t block_height) XNN_OOB_READS
/* [VEKTO-C-031] The entire input window is in one C object.
 * [VEKTO-C-024] Its one-past address is representable without wrap. */
/*@ With (BW : Z) (BH : Z) (IS : Z) (OS : Z) (PI : Z) (PO : Z) (IN : list Z) (OLD : list (option Z))
 Require 1<=BW && 1<=BH && 0<=IS && IS<=18446744073709551615 && 0<=OS && OS<=18446744073709551615 && IS%4==0 && OS%4==0 && xt_strideok(BW,BH,OS)==1 && xt_strideok(BH,BW,IS)==1 && 4*xt_nin(BW,BH,IS)<=9223372036854775807 && 0<=PI && 0<=PO && PI+4*xt_nin(BW,BH,IS)<=18446744073709551615 && PO+4*xt_nout(BW,BH,OS)<=18446744073709551615 && Zlength(IN)==xt_nin(BW,BH,IS) && Zlength(OLD)==xt_nout(BW,BH,OS) && block_width==BW && block_height==BH && input_stride==IS && output_stride==OS && input==PI && output==PO && UIntArray::full(PI,xt_nin(BW,BH,IS),IN) * UIntArray::mixed_full(PO,xt_nout(BW,BH,OS),OLD)
 Ensure UIntArray::full(PI,xt_nin(BW,BH,IS),IN) * UIntArray::mixed_full(PO,xt_nout(BW,BH,OS),xt_result(IN,OLD,BW,BH,IS,OS)) */;
void xnn_x32_transposec_ukernel__8xv2_rvv(
    const uint32_t* input,
    uint32_t* output,
    size_t input_stride,
    size_t output_stride,
    size_t block_width,
    size_t block_height)
/*@ With (BW:Z) (BH:Z) (IS:Z) (OS:Z) (PI:Z) (PO:Z) (vf:Z->Z) (IN:list Z) (OLD:list (option Z))
 Require 1<=BW && 1<=BH && 0<=IS && IS<=18446744073709551615 && 0<=OS && OS<=18446744073709551615 && IS%4==0 && OS%4==0 && xt_strideok(BW,BH,OS)==1 && xt_strideok(BH,BW,IS)==1 && 4*xt_nin(BW,BH,IS)<=9223372036854775807 && 0<=PI && 0<=PO && PI+4*xt_nin(BW,BH,IS)<=18446744073709551615 && PO+4*xt_nout(BW,BH,OS)<=18446744073709551615 && Zlength(IN)==xt_nin(BW,BH,IS) && Zlength(OLD)==xt_nout(BW,BH,OS) && vsl_ok(8,vf) && input==PI && output==PO && input_stride==IS && output_stride==OS && block_width==BW && block_height==BH && UIntArray::full(PI,xt_nin(BW,BH,IS),IN) * UIntArray::mixed_full(PO,xt_nout(BW,BH,OS),OLD)
 Ensure UIntArray::full(PI,xt_nin(BW,BH,IS),IN) * UIntArray::mixed_full(PO,xt_nout(BW,BH,OS),xt_result(IN,OLD,BW,BH,IS,OS)) */;

int equivalent(const uint32_t* input,uint32_t* output,size_t input_stride,
 size_t output_stride,size_t block_width,size_t block_height)
/*@ With (BW:Z) (BH:Z) (IS:Z) (OS:Z) (PI:Z) (PO:Z) (vf:Z->Z) (IN:list Z) (OLD:list (option Z))
 Require 1<=BW && 1<=BH && 0<=IS && IS<=18446744073709551615 && 0<=OS && OS<=18446744073709551615 && IS%4==0 && OS%4==0 && xt_strideok(BW,BH,OS)==1 && xt_strideok(BH,BW,IS)==1 && 4*xt_nin(BW,BH,IS)<=9223372036854775807 && 0<=PI && 0<=PO && PI+4*xt_nin(BW,BH,IS)<=18446744073709551615 && PO+4*xt_nout(BW,BH,OS)<=18446744073709551615 && Zlength(IN)==xt_nin(BW,BH,IS) && Zlength(OLD)==xt_nout(BW,BH,OS) && vsl_ok(8,vf) && input==PI && output==PO && input_stride==IS && output_stride==OS && block_width==BW && block_height==BH && UIntArray::full(PI,xt_nin(BW,BH,IS),IN) * UIntArray::mixed_full(PO,xt_nout(BW,BH,OS),OLD)
 Ensure __return==1 && UIntArray::full(PI,xt_nin(BW,BH,IS),IN) * UIntArray::mixed_full(PO,xt_nout(BW,BH,OS),xt_result(IN,OLD,BW,BH,IS,OS)) */
{
 test_neon(input,output,input_stride,output_stride,block_width,block_height) /*@ where BW=BW,BH=BH,IS=IS,OS=OS,PI=PI,PO=PO,IN=IN,OLD=OLD */;
 /*@ Assert 1<=BW && 1<=BH && 0<=IS && IS<=18446744073709551615 && 0<=OS && OS<=18446744073709551615 && IS%4==0 && OS%4==0 && xt_strideok(BW,BH,OS)==1 && xt_strideok(BH,BW,IS)==1 && 4*xt_nin(BW,BH,IS)<=9223372036854775807 && 0<=PI && 0<=PO && PI+4*xt_nin(BW,BH,IS)<=18446744073709551615 && PO+4*xt_nout(BW,BH,OS)<=18446744073709551615 && Zlength(IN)==xt_nin(BW,BH,IS) && Zlength(OLD)==xt_nout(BW,BH,OS) && vsl_ok(8,vf) && input==PI && output==PO && input_stride==IS && output_stride==OS && block_width==BW && block_height==BH && Zlength(xt_result(IN,OLD,BW,BH,IS,OS))==xt_nout(BW,BH,OS) && UIntArray::full(PI,xt_nin(BW,BH,IS),IN) * UIntArray::mixed_full(PO,xt_nout(BW,BH,OS),xt_result(IN,OLD,BW,BH,IS,OS)) */
 xnn_x32_transposec_ukernel__8xv2_rvv(input,output,input_stride,output_stride,block_width,block_height) /*@ where BW=BW,BH=BH,IS=IS,OS=OS,PI=PI,PO=PO,IN=IN,OLD=xt_result(IN,OLD,BW,BH,IS,OS),vf=vf */;
 return 1;
}
