/*@ Import Coq Require Import NeonLib.NeonLib */
/*@ Extern Coq (FloatArray::full : Z -> Z -> list fp32 -> Assertion) (FloatArray::undef_full : Z -> Z -> Assertion)
               (FloatArray::mixed_full : Z -> Z -> list (option fp32) -> Assertion)
               (UIntArray::full : Z -> Z -> list Z -> Assertion) (UIntArray::undef_full : Z -> Z -> Assertion)
               (UIntArray::mixed_full : Z -> Z -> list (option Z) -> Assertion)
               (some_all : {A} -> list A -> list (option A)) (some_pre : {A} -> list A -> Z -> list (option A)) */
