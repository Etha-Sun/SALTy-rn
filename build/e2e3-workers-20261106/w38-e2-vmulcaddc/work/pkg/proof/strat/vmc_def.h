/*@ Import Coq Require Import Vmc.VmcSpec */
/*@ Extern Coq (FloatArray::mixed_full : Z -> Z -> list (option fp32) -> Assertion)
               (FloatArray::undef_full : Z -> Z -> Assertion)
               (FloatArray::full : Z -> Z -> list fp32 -> Assertion)
               (UIntArray::full : Z -> Z -> list Z -> Assertion)
               (UIntArray::undef_full : Z -> Z -> Assertion)
               (none_all : Z -> list (option fp32))
               (some_all : list fp32 -> list (option fp32))
               (mapp : list (option fp32) -> list (option fp32) -> list (option fp32)) */
