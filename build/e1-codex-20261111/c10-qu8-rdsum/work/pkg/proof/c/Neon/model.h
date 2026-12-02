/*@ Import Coq Require Import NeonCore.Model */
/*@ Import Coq Require Import LayoutNeon.Layout */
/*@ Import Coq Require Import VektoRvv.RvvModel */
/*@ Extern Coq (RDMap :: *) */
/*@ Extern Coq
 (rd_mem : RDMap -> Assertion) (rd_read : RDMap -> Z -> Z -> list Z)
 (rd_cut : RDMap -> Z -> Z -> RDMap) (rd_window : RDMap -> Z -> Z -> Prop)
 (rd_inputs : RDMap -> Z -> Z -> Z -> Z -> Prop)
 (rd_zero_condition : RDMap -> Z -> Z -> Z -> Prop)
 (rd_results : RDMap -> Z -> Z -> Z -> Z -> list Z -> list Z)
 (rd_partial : RDMap -> Z -> Z -> Z -> Z -> Z -> list Z -> list Z)
 (rd_acc32 : RDMap -> Z -> Z -> Z -> Z -> Z -> Z -> Z)
 (rd_acc16 : RDMap -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z)
 (rd_done : Z -> Z -> Z) (rd_min252 : Z -> Z) (rd_ceil252 : Z -> Z)
 (rd_u64 : Z -> Z) (rd_mod252 : Z -> Z) (rd_progress : Z -> Z -> Prop)
 (rd_bit2 : Z -> Z) (rd_bit4 : Z -> Z)
 (rd_ptr_gate : Z -> Z -> Z -> Prop) (rd_inner_gate : Z -> Z -> Z -> Z -> Prop)
 (rd_select_ptr : Z -> Z -> Z -> Z -> Z)
 (rd_tail_lane : Z -> Z -> Z)
 (rd_result_lane : RDMap -> Z -> Z -> Z -> Z -> list Z -> Z)
 (rd_init_range : list Z -> Prop)
 (n_list4 : Z -> Z -> Z -> Z -> list Z)
 (n_list8 : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z)
 (vsl_ok : Z -> (Z -> Z) -> Prop) */
