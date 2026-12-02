/* Original-body contracts under the approved MSG-fresh2 scope. These declarations are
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
