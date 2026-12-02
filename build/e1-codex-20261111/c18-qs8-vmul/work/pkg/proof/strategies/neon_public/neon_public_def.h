/*@ Extern Coq (CharArray::full : Z -> Z -> list Z -> Assertion)
 (CharArray::undef_full : Z -> Z -> Assertion)
 (UCharArray::full : Z -> Z -> list Z -> Assertion) (UCharArray::undef_full : Z -> Z -> Assertion)
 (UIntArray::full : Z -> Z -> list Z -> Assertion) (UIntArray::undef_full : Z -> Z -> Assertion)
 (UShortArray::full : Z -> Z -> list Z -> Assertion) (UShortArray::undef_full : Z -> Z -> Assertion) */

/*@ Import Coq Require Import Qs8Model.MemoryModel Qs8Model.BorrowWindow */
/*@ Extern Coq (RDMap :: *) */
/*@ Extern Coq (rd_mem : RDMap -> Assertion)
 (rd_typed : RDMap -> Prop)
 (rd_window : RDMap -> Z -> Z -> Prop)
 (rd_erase_z : Z -> RDMap -> Z -> RDMap)
 (qs8_rd_values : Z -> RDMap -> Z -> list Z)
 (CharArray::full : Z -> Z -> list Z -> Assertion) */

/*@ Import Coq Require Import Qs8Model.ByteViews */
/*@ Extern Coq (signed_bytes : list Z -> list Z) */
