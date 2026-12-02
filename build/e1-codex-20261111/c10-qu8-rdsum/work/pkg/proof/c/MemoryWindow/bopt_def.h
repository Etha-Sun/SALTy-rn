/*@ Import Coq Require Import Qu8Rdsum.BoptModel */
/*@ Extern Coq (RDMap :: *) */
/*@ Extern Coq (rd_mem : RDMap -> Assertion)
 (rd_window : RDMap -> Z -> Z -> Prop)
 (rd_read : RDMap -> Z -> Z -> list Z)
 (rd_cut : RDMap -> Z -> Z -> RDMap)
 (rd_inputs : RDMap -> Z -> Z -> Z -> Z -> Prop)
 (rd_zero_condition : RDMap -> Z -> Z -> Z -> Prop)
 (rd_results : RDMap -> Z -> Z -> Z -> Z -> list Z -> list Z)
 (b_reg32 : RDMap -> Z -> Z -> Z -> Z -> Z -> list Z)
 (b_reg16 : RDMap -> Z -> Z -> Z -> Z -> Z -> Z -> list Z)
 (b_partial : RDMap -> Z -> Z -> Z -> Z -> Z -> list Z -> list Z)
 (b_gate : Z -> Z -> Z -> Z -> Prop)
 (b_u64 : Z -> Z) */
