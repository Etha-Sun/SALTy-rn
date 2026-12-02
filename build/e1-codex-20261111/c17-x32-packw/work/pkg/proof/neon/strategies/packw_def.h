/*@ Import Coq Require Import C17Packw.RvvProgress */
/*@ Extern Coq (PWMap :: *) (PWOutput :: *) (PWCall :: *) */
/*@ Extern Coq (pw_output:list Z->PWOutput->Assertion) */
/*@ Extern Coq (pw_data:PWMap->Assertion) (pw_map_nodup:PWMap->Prop)
 (pw_window:PWMap->Z->Z->Prop) (c17_input_values:PWMap->Z->Z->list Z)
 (c17_input_rest:PWMap->Z->Z->Assertion)
 (UIntArray::full:Z->Z->list Z->Assertion) */
/*@ Extern Coq (NoDup:{A}->list A->Prop) (pw_write_window:list Z->Z->Z->Prop)
 (UIntArray::undef_full:Z->Z->Assertion)
 (c17_output_rest:list Z->PWOutput->Z->Z->Assertion)
 (c17_output_write:PWOutput->Z->Z->list Z->PWOutput) */
/*@ Extern Coq (c17_store_cap:list Z->Z->Z->Z->Z->Prop) */
/*@ Extern Coq (pw_get:PWMap->Z->Z) (pw_data_rest:PWMap->Z->Assertion)
 (pw_output_rest:list Z->PWOutput->Z->Assertion)
 (pw_output_put:PWOutput->Z->Z->PWOutput) */
/*@ Extern Coq (UIntArray::mixed_full:Z->Z->list (option Z)->Assertion)
 (some_all:{A}->list A->list (option A)) */
/*@ Import Coq Require Import C17Neon.NeonMatchFacts */
/*@ Extern Coq (c17_nones:Z->list (option Z)) */
/*@ Extern Coq (c17_bias_window:PWMap->Z->Z->Prop) */
