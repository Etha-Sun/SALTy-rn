/*@ Import Coq Require Import SimpleC.SL.SeparationLogic */
/*@ Extern Coq (UIntArray::full : Z -> Z -> list Z -> Assertion) (UIntArray::undef_full : Z -> Z -> Assertion) */

/*@ Extern Coq (UCharArray::full : Z -> Z -> list Z -> Assertion) (UCharArray::undef_full : Z -> Z -> Assertion) (UShortArray::full : Z -> Z -> list Z -> Assertion) (UShortArray::undef_full : Z -> Z -> Assertion) (FloatArray::full : Z -> Z -> list fp32 -> Assertion) (FloatArray::undef_full : Z -> Z -> Assertion) */

/*@ Import Coq Require Import NeonLib.NeonLib */
/*@ Extern Coq (some_all : {A} -> list A -> list (option A)) (FloatArray::mixed_full : Z -> Z -> list (option fp32) -> Assertion) */
