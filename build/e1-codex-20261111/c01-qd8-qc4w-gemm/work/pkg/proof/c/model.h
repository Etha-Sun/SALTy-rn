/* Public model declarations, never intrinsic contracts. */
/*@ Import Coq Require Import PackedModel StridedOutput */
/*@ Extern Coq (panel :: *) */
/*@ Extern Coq
 (domain : Z -> Z -> Z -> list panel -> Z -> Prop)
 (capacity : Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (output_layout : Z -> Z -> Prop)
 (a_extent : Z -> Z) (panel_count : Z -> Z) (output_extent : Z -> Z -> Z)
 (packed : Z -> Z -> list panel -> Assertion)
 (reference_values : Z -> Z -> Z -> list Z -> list panel -> fp32 -> fp32 -> fp32 -> list fp32)
 (reference_output : Z -> Z -> list fp32 -> list (option fp32) -> list (option fp32))
 (output_ref : Z -> Z -> list (option fp32) -> Assertion)
 (output_related : list (option fp32) -> list (option fp32) -> Prop)
 (CharArray::full : Z -> Z -> list Z -> Assertion)
 (FloatArray::mixed_full : Z -> Z -> list (option fp32) -> Assertion) */
#ifndef QD8_CORE_TYPES
#define QD8_CORE_TYPES
 typedef unsigned long long size_t;
 typedef signed char int8_t;
 typedef int int32_t;
 struct xnn_f32_qc4w_minmax_params {
   struct {float min;float max;int32_t kernel_zero_point;} scalar;
 };
 struct xnn_qd8_quantization_params {int32_t zero_point;float inv_scale;};
#endif
/*@ Import Coq Require Import VectorModel */
/*@ Extern Coq
 (panel_bytes : Z -> Z) (rounded_depth : Z -> Z) (panel_at : list panel -> Z -> panel)
 (sums : panel -> list Z) (weights : panel -> list Z)
 (scales : panel -> list fp32) (biases : panel -> list fp32)
 (block : Z -> Z -> panel -> Assertion)
 (packed_frame : Z -> Z -> list panel -> Z -> Assertion)
 (packed_frame2 : Z -> Z -> list panel -> Z -> Assertion)
 (output_frame : Z -> Z -> Z -> Z -> list (option fp32) -> Assertion)
 (written_prefix : Z -> Z -> Z -> list fp32 -> list (option fp32) -> list (option fp32))
 (cell_stride : Z -> Z)
 (tile_progress_ok : Z -> Z -> Prop)
 (pointer_state_ok : Z -> Z -> Z -> Z -> Z -> Prop)
 (tile_width_ok : Z -> Z -> Z -> Prop)
 (tile_done : Z -> Z -> Z) (min_vf : Z -> Z -> Z)
 (rv_vse_f32_list : Z -> list Z -> list fp32)
 (reference_bits : Z -> Z -> Z -> Z -> Z -> list Z -> list panel -> fp32 -> fp32 -> fp32 -> list Z)
 (vacc_model : Z -> Z -> panel -> Z -> list Z -> list Z)
 (wb_model : Z -> Z -> Z -> panel -> list Z)
 (weight_cursor : Z -> Z -> Z)
 (app : {A} -> list A -> list A -> list A)
 (sublist : {A} -> Z -> Z -> list A -> list A)
 (Znth : {A} -> Z -> list A -> A -> A)
 (Zlength : {A} -> list A -> Z) */

/* [VEKTO-C-017b]: computable input and FP-stage classification. */
/*@ Import Coq Require Import NoNanTrace */
/*@ Extern Coq (c017b : Z -> Z -> list Z -> list panel -> fp32 -> fp32 -> fp32 -> Prop) */
