/*@ Import Coq Require Import PreluSpec.PreluSpec */
/*@ Import Coq Require Import PreluSpec.AvxChar */
/*@ Extern Coq (Z_to_fp32 : Z -> fp32)
               (fp32_of_bits : Z -> fp32)
               (int8_list : list Z -> Prop)
               (prelu_list : Z -> Z -> Z -> fp32 -> fp32 -> Z -> Z -> list Z -> list Z -> list Z) */
/*@ include strategies "avx_char.strategies" */
#define INT64_MAX 9223372036854775807
