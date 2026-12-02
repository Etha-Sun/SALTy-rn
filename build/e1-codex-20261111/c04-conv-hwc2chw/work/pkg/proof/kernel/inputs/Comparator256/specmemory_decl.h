/* Original-body contracts under the MSG-02d scope. These declarations are
   proof obligations, not evidence that the C function bodies are verified. */
/*@ Import Coq Require Import C04Spec.Model */
/*@ Extern Coq (ROMap :: *) (OutState :: *) */
/*@ Extern Coq
 (ro_data : ROMap -> Assertion)
 (out_data : list Z -> OutState -> Assertion)
 (get : ROMap -> Z -> fp32)
 (present : ROMap -> Z -> Prop)
 (input_domain : ROMap -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (b_prefix_domain : ROMap -> Z -> Z -> Z -> Z -> Prop)
 (output_layout : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (output_owned : list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (named_A : ROMap -> OutState -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> OutState)
 (named_B : ROMap -> OutState -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> OutState)
 (state_related : OutState -> OutState -> Prop)
 (unwritten_frame : OutState -> OutState -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop) */

/*@ Import Coq Require Import C04Spec.Memory C04Spec.StructsNeon */
/*@ Extern Coq (FloatArray::full : Z -> Z -> list fp32 -> Assertion) (loan_frame : ROMap -> Z -> Z -> Assertion) (snapshot : ROMap -> Z -> Z -> list fp32) (cell_frame : ROMap -> Z -> Assertion) */

/*@ Import Coq Require Import C04Spec.DomainFacts */
/*@ Extern Coq (row_base : Z -> Z -> Z -> Z -> Z -> Z) */

/*@ Import Coq Require Import NeonLib.NeonLib C04Join.OutputMemory C04Join.OutputBridge C04Join.OutputWindowsAll */
/*@ Extern Coq (output_window : list Z -> Z -> Z -> Prop)
 (FloatArray::undef_full : Z -> Z -> Assertion)
 (n_vst1_f32 : list Z -> list fp32)
 (out_loan_two : list Z -> OutState -> Z -> Assertion)
 (put_store_two : OutState -> Z -> list Z -> OutState) */

/*@ Extern Coq (FloatArray::mixed_full : Z -> Z -> list (option fp32) -> Assertion) (some_all : {A} -> list A -> list (option A)) */
/*@ Import Coq Require Import C04Lane.OutputLane */
/*@ Extern Coq (out_loan_one : list Z -> OutState -> Z -> Assertion)
 (put_store_lane : OutState -> Z -> list Z -> Z -> OutState)
 (n_vst1q_lane_f32 : list Z -> Z -> list fp32) */

/*@ Import Coq Require Import C04Rvv.CellRead */
/*@ Extern Coq (b_cell_loan : ROMap -> Z -> Assertion) */

/*@ Extern Coq (bits32 : fp32 -> Z) */

/*@ Import Coq Require Import C04Rvv.RowPrefixFacts C04Rvv.OutputSpan VektoRvv.RvvModel */
/*@ Extern Coq (b_output_loan : list Z -> OutState -> Z -> Z -> Assertion)
 (b_put_store : OutState -> Z -> Z -> list Z -> OutState)
 (rv_vse_f32_list : Z -> list Z -> list fp32) */

/*@ Extern Coq (window : ROMap -> Z -> Z -> Prop) */

/*@ Import Coq Require Import C04Rvv.OutputRead */
/*@ Extern Coq (output_readable : list Z -> OutState -> Z -> Z -> fp32 -> Prop)
 (output_read_loan : list Z -> OutState -> Z -> fp32 -> Assertion) */
