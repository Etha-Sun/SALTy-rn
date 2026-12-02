/*@ Import Coq Require Import Qu8Rdsum.ArrayWindow */
/*@ Extern Coq (RDMap :: *) */
/*@ Extern Coq (rd_mem : RDMap -> Assertion)
 (rd_window : RDMap -> Z -> Z -> Prop)
 (rd_read : RDMap -> Z -> Z -> list Z)
 (rd_cut : RDMap -> Z -> Z -> RDMap)
 (UCharArray::full : Z -> Z -> list Z -> Assertion) */
/*@ Extern Coq (UCharArray::undef_full : Z -> Z -> Assertion)
 (UShortArray::full : Z -> Z -> list Z -> Assertion)
 (UShortArray::undef_full : Z -> Z -> Assertion)
 (UIntArray::full : Z -> Z -> list Z -> Assertion)
 (UIntArray::undef_full : Z -> Z -> Assertion) */
