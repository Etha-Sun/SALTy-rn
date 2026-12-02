#ifndef DW_MEMORY_H
#define DW_MEMORY_H
/*@ Import Coq Require Import Dwconv.SourceModel Dwconv.ArrayBorrow Dwconv.OutputBorrow */
/*@ Extern Coq (Geometry :: *) (DwROMap :: *) (DwPtrMap :: *) (DwOutput :: *) */
/*@ Extern Coq
 (word64:Z->Z)
 (vsl_ok:Z->(Z->Z)->Prop) (vsl_app:(Z->Z)->Z->Z)
 (dw_same:fp32->fp32->Prop)
 (FloatArray::full:Z->Z->list fp32->Assertion)
 (FloatArray::undef_full:Z->Z->Assertion)
 (UIntArray::full:Z->Z->list Z->Assertion)
 (UIntArray::undef_full:Z->Z->Assertion)
 (dw_data:DwROMap->Assertion) (dw_get:DwROMap->Z->fp32)
 (dw_present:DwROMap->Z->Prop) (dw_pop:DwROMap->Z->DwROMap)
 (dw_window:DwROMap->Z->Z->Prop)
 (dw_ptr_data:DwPtrMap->Assertion) (dw_ptr_get:DwPtrMap->Z->Z)
 (dw_ptr_present:DwPtrMap->Z->Prop) (dw_ptr_pop:DwPtrMap->Z->DwPtrMap)
 (dw_output_loan:list Z->DwOutput->Z->Z->Assertion)
 (dw_write_span:DwOutput->Z->list fp32->DwOutput)
 (dw_write_window:list Z->Z->Z->Prop)
 (dw_output:list Z->DwOutput->Assertion) (dw_distinct:list Z->Prop)
 (dw_ro_loan:DwROMap->Z->Z->Assertion)
 (dw_span:DwROMap->Z->Z->list fp32) (dw_pop_span:DwROMap->Z->Z->DwROMap)
 (dw_channels:Geometry->Z) (dw_width:Geometry->Z) (dw_input:Geometry->Z)
 (dw_weights:Geometry->Z) (dw_out:Geometry->Z) (dw_input_stride:Geometry->Z)
 (dw_out_increment:Geometry->Z) (dw_offset:Geometry->Z)
 (dw_pixel_stride:Geometry->Z) (dw_zero_ptr:Geometry->Z)
 (dw_table:Geometry->Z->Z) (dw_offset_at:Geometry->Z->Z)
 (dw_output_at:Geometry->Z->Z) (dw_input_row:DwPtrMap->Geometry->Z->Z->Z)
 (dw_valid:DwROMap->DwPtrMap->list Z->Geometry->Prop)
 (dw_A_result:DwROMap->DwPtrMap->Geometry->fp32->fp32->DwOutput->DwOutput)
 (dw_A_progress:DwROMap->DwPtrMap->Geometry->Z->Z->fp32->fp32->DwOutput->DwOutput)
 (dw_B_cursor:(Z->Z)->Z->Z->Prop)
 (dw_B_progress:(Z->Z)->DwROMap->DwPtrMap->Geometry->Z->fp32->fp32->DwOutput->DwOutput)
 (dw_B_inner_progress:(Z->Z)->DwROMap->DwPtrMap->Geometry->Z->Z->Z->fp32->fp32->DwOutput->DwOutput)
 (dw_vload:DwROMap->Z->Z->list Z)
 (dw_padding:Z->Z)
 (dw_B_result:(Z->Z)->DwROMap->DwPtrMap->Geometry->fp32->fp32->DwOutput->DwOutput)
 (dw_result_related:list Z->Geometry->DwOutput->DwOutput->DwOutput->Prop)
*/
/*@ include strategies "../../proof/c/dw_maps.strategies" */
#endif
