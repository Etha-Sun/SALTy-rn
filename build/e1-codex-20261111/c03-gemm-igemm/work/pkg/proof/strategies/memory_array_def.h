/*@ Extern Coq (FloatArray::full : Z -> Z -> list fp32 -> Assertion)
 (FloatArray::undef_full : Z -> Z -> Assertion) (UIntArray::full : Z -> Z -> list Z -> Assertion)
 (UIntArray::undef_full : Z -> Z -> Assertion)
 (sublist : {A} -> Z -> Z -> list A -> list A) (app : {A} -> list A -> list A -> list A) */

/*@ Import Coq Require Import C03Gemm.OutputState */
/*@ Extern Coq (uniform : Z -> (Z -> Z))
 (out_state : Z -> Z -> Z -> Z -> Z -> list (list fp32) -> list fp32 -> fp32 -> fp32 -> (Z -> Z) -> Assertion) */

/*@ Import Coq Require Import NeonLib.NeonLib */
/*@ Extern Coq (FloatArray::mixed_full : Z -> Z -> list (option fp32) -> Assertion)
 (some_pre : {A} -> list A -> Z -> list (option A)) */
