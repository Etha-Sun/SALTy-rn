Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import Mp.MpModel Mp.MpModel2.
Require Import VektoRvv.RvvModel.
Require Import Spec.Observation.
Local Open Scope sac.
From MpStrat Require Import mp_arrays_strategy_goal.
From MpStrat Require Import mp_arrays_strategy_proof.

(*----- Function equivalent -----*)

Definition equivalent_safety_wit_1 := 
forall (params_pre: Z) (output_increment_pre: Z) (input_increment_pre: Z) (output_r_pre: Z) (output_x_pre: Z) (input_pixel_stride_pre: Z) (input_offset_pre: Z) (input_pre: Z) (channels_pre: Z) (kernel_elements_pre: Z) (output_pixels_pre: Z) (vf: (Z -> Z)) (oinc: Z) (step: Z) (hi: Z) (lo: Z) (fb: Z) (OutR: (@list Z)) (OutX: (@list Z)) (F: (@list Z)) (T: (@list Z)) (PreH1 : (vsl_ok 128 vf )) (PreH2 : (0 < output_pixels_pre)) (PreH3 : (0 < channels_pre)) (PreH4 : (mp_ctxu T F OutX fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 15 )) (PreH5 : (mp_ctxu T F OutR fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 0 )) (PreH6 : ((Zlength (OutX)) = (Zlength (OutR)))) (PreH7 : (input_increment_pre = (8 * step ))) (PreH8 : (output_increment_pre = oinc)) (PreH9 : (0 <= input_pre)) (PreH10 : ((input_pre + ((Zlength (T)) * sizeof(PTR))) < 4611686018427387904)) (PreH11 : (0 <= output_x_pre)) (PreH12 : ((output_x_pre + ((Zlength (OutX)) * sizeof(UCHAR))) < 4611686018427387904)) (PreH13 : (0 <= output_r_pre)) (PreH14 : ((output_r_pre + ((Zlength (OutR)) * sizeof(UCHAR))) < 4611686018427387904)) (PreH15 : (params_pre <> 0)) ,
  (PtrArray.full input_pre (Zlength (T)) T )
  **  (UCharArray.full fb (Zlength (F)) F )
  **  (UCharArray.full output_r_pre (Zlength (OutR)) (mp_runz (0) (T) (F) (fb) (kernel_elements_pre) (input_offset_pre) (input_pixel_stride_pre) (step) (oinc) ((mp_nv (0) (lo))) ((mp_nv (0) (hi))) (channels_pre) (OutR) (output_pixels_pre)) )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.full output_x_pre (Zlength (OutX)) (mp_runz (0) (T) (F) (fb) (kernel_elements_pre) (input_offset_pre) (input_pixel_stride_pre) (step) (oinc) ((mp_nv (0) (lo))) ((mp_nv (0) (hi))) (channels_pre) (OutX) (output_pixels_pre)) )
  **  ((( &( "output_pixels" ) )) # UInt64  |-> output_pixels_pre)
  **  ((( &( "kernel_elements" ) )) # UInt64  |-> kernel_elements_pre)
  **  ((( &( "channels" ) )) # UInt64  |-> channels_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "input_offset" ) )) # UInt64  |-> input_offset_pre)
  **  ((( &( "input_pixel_stride" ) )) # UInt64  |-> input_pixel_stride_pre)
  **  ((( &( "output_x" ) )) # Ptr  |-> output_x_pre)
  **  ((( &( "output_r" ) )) # Ptr  |-> output_r_pre)
  **  ((( &( "input_increment" ) )) # UInt64  |-> input_increment_pre)
  **  ((( &( "output_increment" ) )) # UInt64  |-> output_increment_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition equivalent_return_wit_1 := 
(
forall (params_pre: Z) (output_increment_pre: Z) (input_increment_pre: Z) (output_r_pre: Z) (output_x_pre: Z) (input_pixel_stride_pre: Z) (input_offset_pre: Z) (input_pre: Z) (channels_pre: Z) (kernel_elements_pre: Z) (output_pixels_pre: Z) (vf: (Z -> Z)) (oinc: Z) (step: Z) (hi: Z) (lo: Z) (fb: Z) (OutR: (@list Z)) (OutX: (@list Z)) (F: (@list Z)) (T: (@list Z)) (PreH1 : (vsl_ok 128 vf )) (PreH2 : (0 < output_pixels_pre)) (PreH3 : (0 < channels_pre)) (PreH4 : (mp_ctxu T F OutX fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 15 )) (PreH5 : (mp_ctxu T F OutR fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 0 )) (PreH6 : ((Zlength (OutX)) = (Zlength (OutR)))) (PreH7 : (input_increment_pre = (8 * step ))) (PreH8 : (output_increment_pre = oinc)) (PreH9 : (0 <= input_pre)) (PreH10 : ((input_pre + ((Zlength (T)) * sizeof(PTR))) < 4611686018427387904)) (PreH11 : (0 <= output_x_pre)) (PreH12 : ((output_x_pre + ((Zlength (OutX)) * sizeof(UCHAR))) < 4611686018427387904)) (PreH13 : (0 <= output_r_pre)) (PreH14 : ((output_r_pre + ((Zlength (OutR)) * sizeof(UCHAR))) < 4611686018427387904)) (PreH15 : (params_pre <> 0)) ,
  (PtrArray.full input_pre (Zlength (T)) T )
  **  (UCharArray.full fb (Zlength (F)) F )
  **  (UCharArray.full output_r_pre (Zlength (OutR)) (mp_runz (0) (T) (F) (fb) (kernel_elements_pre) (input_offset_pre) (input_pixel_stride_pre) (step) (oinc) ((mp_nv (0) (lo))) ((mp_nv (0) (hi))) (channels_pre) (OutR) (output_pixels_pre)) )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.full output_x_pre (Zlength (OutX)) (mp_runz (0) (T) (F) (fb) (kernel_elements_pre) (input_offset_pre) (input_pixel_stride_pre) (step) (oinc) ((mp_nv (0) (lo))) ((mp_nv (0) (hi))) (channels_pre) (OutX) (output_pixels_pre)) )
|--
  EX (LA: (@list Z))  (LB: (@list Z)) ,
  “ (1 = 1) ” 
  &&  “ (outputs_related output_pixels_pre channels_pre oinc LA LB ) ”
  &&  (PtrArray.full input_pre (Zlength (T)) T )
  **  (UCharArray.full fb (Zlength (F)) F )
  **  (UCharArray.full output_x_pre (Zlength (OutX)) LA )
  **  (UCharArray.full output_r_pre (Zlength (OutR)) LB )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
) \/
(
forall (params_pre: Z) (output_increment_pre: Z) (input_increment_pre: Z) (output_r_pre: Z) (output_x_pre: Z) (input_pixel_stride_pre: Z) (input_offset_pre: Z) (input_pre: Z) (channels_pre: Z) (kernel_elements_pre: Z) (output_pixels_pre: Z) (vf: (Z -> Z)) (oinc: Z) (step: Z) (hi: Z) (lo: Z) (fb: Z) (OutR: (@list Z)) (OutX: (@list Z)) (F: (@list Z)) (T: (@list Z)) (PreH1 : (vsl_ok 128 vf )) (PreH2 : (0 < output_pixels_pre)) (PreH3 : (0 < channels_pre)) (PreH4 : (mp_ctxu T F OutX fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 15 )) (PreH5 : (mp_ctxu T F OutR fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 0 )) (PreH6 : ((Zlength (OutX)) = (Zlength (OutR)))) (PreH7 : (input_increment_pre = (8 * step ))) (PreH8 : (output_increment_pre = oinc)) (PreH9 : (0 <= input_pre)) (PreH10 : ((input_pre + ((Zlength (T)) * sizeof(PTR))) < 4611686018427387904)) (PreH11 : (0 <= output_x_pre)) (PreH12 : ((output_x_pre + ((Zlength (OutX)) * sizeof(UCHAR))) < 4611686018427387904)) (PreH13 : (0 <= output_r_pre)) (PreH14 : ((output_r_pre + ((Zlength (OutR)) * sizeof(UCHAR))) < 4611686018427387904)) (PreH15 : (params_pre <> 0)) ,
  TT && emp 
|--
  “ (outputs_related output_pixels_pre channels_pre output_increment_pre (mp_runz (0) (T) (F) (fb) (kernel_elements_pre) (input_offset_pre) (input_pixel_stride_pre) (step) (output_increment_pre) ((mp_nv (0) (lo))) ((mp_nv (0) (hi))) (channels_pre) (OutX) (output_pixels_pre)) (mp_runz (0) (T) (F) (fb) (kernel_elements_pre) (input_offset_pre) (input_pixel_stride_pre) (step) (output_increment_pre) ((mp_nv (0) (lo))) ((mp_nv (0) (hi))) (channels_pre) (OutR) (output_pixels_pre)) ) ”
  &&  emp
).

Definition equivalent_return_wit_1_split_goal_1 := 
forall (params_pre: Z) (output_increment_pre: Z) (input_increment_pre: Z) (output_r_pre: Z) (output_x_pre: Z) (input_pixel_stride_pre: Z) (input_offset_pre: Z) (input_pre: Z) (channels_pre: Z) (kernel_elements_pre: Z) (output_pixels_pre: Z) (vf: (Z -> Z)) (oinc: Z) (step: Z) (hi: Z) (lo: Z) (fb: Z) (OutR: (@list Z)) (OutX: (@list Z)) (F: (@list Z)) (T: (@list Z)) (PreH1 : (vsl_ok 128 vf )) (PreH2 : (0 < output_pixels_pre)) (PreH3 : (0 < channels_pre)) (PreH4 : (mp_ctxu T F OutX fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 15 )) (PreH5 : (mp_ctxu T F OutR fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 0 )) (PreH6 : ((Zlength (OutX)) = (Zlength (OutR)))) (PreH7 : (input_increment_pre = (8 * step ))) (PreH8 : (output_increment_pre = oinc)) (PreH9 : (0 <= input_pre)) (PreH10 : ((input_pre + ((Zlength (T)) * sizeof(PTR))) < 4611686018427387904)) (PreH11 : (0 <= output_x_pre)) (PreH12 : ((output_x_pre + ((Zlength (OutX)) * sizeof(UCHAR))) < 4611686018427387904)) (PreH13 : (0 <= output_r_pre)) (PreH14 : ((output_r_pre + ((Zlength (OutR)) * sizeof(UCHAR))) < 4611686018427387904)) (PreH15 : (params_pre <> 0)) ,
  (outputs_related output_pixels_pre channels_pre output_increment_pre (mp_runz (0) (T) (F) (fb) (kernel_elements_pre) (input_offset_pre) (input_pixel_stride_pre) (step) (output_increment_pre) ((mp_nv (0) (lo))) ((mp_nv (0) (hi))) (channels_pre) (OutX) (output_pixels_pre)) (mp_runz (0) (T) (F) (fb) (kernel_elements_pre) (input_offset_pre) (input_pixel_stride_pre) (step) (output_increment_pre) ((mp_nv (0) (lo))) ((mp_nv (0) (hi))) (channels_pre) (OutR) (output_pixels_pre)) )
.

Definition equivalent_partial_solve_wit_1_pure := 
forall (params_pre: Z) (output_increment_pre: Z) (input_increment_pre: Z) (output_r_pre: Z) (output_x_pre: Z) (input_pixel_stride_pre: Z) (input_offset_pre: Z) (input_pre: Z) (channels_pre: Z) (kernel_elements_pre: Z) (output_pixels_pre: Z) (vf: (Z -> Z)) (oinc: Z) (step: Z) (hi: Z) (lo: Z) (fb: Z) (OutR: (@list Z)) (OutX: (@list Z)) (F: (@list Z)) (T: (@list Z)) (PreH1 : (vsl_ok 128 vf )) (PreH2 : (0 < output_pixels_pre)) (PreH3 : (0 < channels_pre)) (PreH4 : (mp_ctxu T F OutX fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 15 )) (PreH5 : (mp_ctxu T F OutR fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 0 )) (PreH6 : ((Zlength (OutX)) = (Zlength (OutR)))) (PreH7 : (input_increment_pre = (8 * step ))) (PreH8 : (output_increment_pre = oinc)) (PreH9 : (0 <= input_pre)) (PreH10 : ((input_pre + ((Zlength (T)) * sizeof(PTR))) < 4611686018427387904)) (PreH11 : (0 <= output_x_pre)) (PreH12 : ((output_x_pre + ((Zlength (OutX)) * sizeof(UCHAR))) < 4611686018427387904)) (PreH13 : (0 <= output_r_pre)) (PreH14 : ((output_r_pre + ((Zlength (OutR)) * sizeof(UCHAR))) < 4611686018427387904)) (PreH15 : (params_pre <> 0)) ,
  ((( &( "output_pixels" ) )) # UInt64  |-> output_pixels_pre)
  **  ((( &( "kernel_elements" ) )) # UInt64  |-> kernel_elements_pre)
  **  ((( &( "channels" ) )) # UInt64  |-> channels_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "input_offset" ) )) # UInt64  |-> input_offset_pre)
  **  ((( &( "input_pixel_stride" ) )) # UInt64  |-> input_pixel_stride_pre)
  **  ((( &( "output_x" ) )) # Ptr  |-> output_x_pre)
  **  ((( &( "output_r" ) )) # Ptr  |-> output_r_pre)
  **  ((( &( "input_increment" ) )) # UInt64  |-> input_increment_pre)
  **  ((( &( "output_increment" ) )) # UInt64  |-> output_increment_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (PtrArray.full input_pre (Zlength (T)) T )
  **  (UCharArray.full fb (Zlength (F)) F )
  **  (UCharArray.full output_x_pre (Zlength (OutX)) OutX )
  **  (UCharArray.full output_r_pre (Zlength (OutR)) OutR )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
|--
  “ (0 < output_pixels_pre) ” 
  &&  “ (0 < channels_pre) ” 
  &&  “ (mp_ctxu T F OutX fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 15 ) ” 
  &&  “ (input_increment_pre = (8 * step )) ” 
  &&  “ (output_increment_pre = oinc) ” 
  &&  “ (0 <= input_pre) ” 
  &&  “ ((input_pre + ((Zlength (T)) * sizeof(PTR))) < 4611686018427387904) ” 
  &&  “ (0 <= output_x_pre) ” 
  &&  “ ((output_x_pre + ((Zlength (OutX)) * sizeof(UCHAR))) < 4611686018427387904) ” 
  &&  “ (params_pre <> 0) ”
.

Definition equivalent_partial_solve_wit_1_aux := 
forall (params_pre: Z) (output_increment_pre: Z) (input_increment_pre: Z) (output_r_pre: Z) (output_x_pre: Z) (input_pixel_stride_pre: Z) (input_offset_pre: Z) (input_pre: Z) (channels_pre: Z) (kernel_elements_pre: Z) (output_pixels_pre: Z) (vf: (Z -> Z)) (oinc: Z) (step: Z) (hi: Z) (lo: Z) (fb: Z) (OutR: (@list Z)) (OutX: (@list Z)) (F: (@list Z)) (T: (@list Z)) (PreH1 : (vsl_ok 128 vf )) (PreH2 : (0 < output_pixels_pre)) (PreH3 : (0 < channels_pre)) (PreH4 : (mp_ctxu T F OutX fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 15 )) (PreH5 : (mp_ctxu T F OutR fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 0 )) (PreH6 : ((Zlength (OutX)) = (Zlength (OutR)))) (PreH7 : (input_increment_pre = (8 * step ))) (PreH8 : (output_increment_pre = oinc)) (PreH9 : (0 <= input_pre)) (PreH10 : ((input_pre + ((Zlength (T)) * sizeof(PTR))) < 4611686018427387904)) (PreH11 : (0 <= output_x_pre)) (PreH12 : ((output_x_pre + ((Zlength (OutX)) * sizeof(UCHAR))) < 4611686018427387904)) (PreH13 : (0 <= output_r_pre)) (PreH14 : ((output_r_pre + ((Zlength (OutR)) * sizeof(UCHAR))) < 4611686018427387904)) (PreH15 : (params_pre <> 0)) ,
  (PtrArray.full input_pre (Zlength (T)) T )
  **  (UCharArray.full fb (Zlength (F)) F )
  **  (UCharArray.full output_x_pre (Zlength (OutX)) OutX )
  **  (UCharArray.full output_r_pre (Zlength (OutR)) OutR )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
|--
  “ (0 < output_pixels_pre) ” 
  &&  “ (0 < channels_pre) ” 
  &&  “ (mp_ctxu T F OutX fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 15 ) ” 
  &&  “ (input_increment_pre = (8 * step )) ” 
  &&  “ (output_increment_pre = oinc) ” 
  &&  “ (0 <= input_pre) ” 
  &&  “ ((input_pre + ((Zlength (T)) * sizeof(PTR))) < 4611686018427387904) ” 
  &&  “ (0 <= output_x_pre) ” 
  &&  “ ((output_x_pre + ((Zlength (OutX)) * sizeof(UCHAR))) < 4611686018427387904) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (0 < output_pixels_pre) ” 
  &&  “ (0 < channels_pre) ” 
  &&  “ (mp_ctxu T F OutX fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 15 ) ” 
  &&  “ (mp_ctxu T F OutR fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 0 ) ” 
  &&  “ ((Zlength (OutX)) = (Zlength (OutR))) ” 
  &&  “ (input_increment_pre = (8 * step )) ” 
  &&  “ (output_increment_pre = oinc) ” 
  &&  “ (0 <= input_pre) ” 
  &&  “ ((input_pre + ((Zlength (T)) * sizeof(PTR))) < 4611686018427387904) ” 
  &&  “ (0 <= output_x_pre) ” 
  &&  “ ((output_x_pre + ((Zlength (OutX)) * sizeof(UCHAR))) < 4611686018427387904) ” 
  &&  “ (0 <= output_r_pre) ” 
  &&  “ ((output_r_pre + ((Zlength (OutR)) * sizeof(UCHAR))) < 4611686018427387904) ” 
  &&  “ (params_pre <> 0) ”
  &&  (PtrArray.full input_pre (Zlength (T)) T )
  **  (UCharArray.full fb (Zlength (F)) F )
  **  (UCharArray.full output_x_pre (Zlength (OutX)) OutX )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.full output_r_pre (Zlength (OutR)) OutR )
.

Definition equivalent_partial_solve_wit_1 := equivalent_partial_solve_wit_1_pure -> equivalent_partial_solve_wit_1_aux.

Definition equivalent_partial_solve_wit_2_pure := 
forall (params_pre: Z) (output_increment_pre: Z) (input_increment_pre: Z) (output_r_pre: Z) (output_x_pre: Z) (input_pixel_stride_pre: Z) (input_offset_pre: Z) (input_pre: Z) (channels_pre: Z) (kernel_elements_pre: Z) (output_pixels_pre: Z) (vf: (Z -> Z)) (oinc: Z) (step: Z) (hi: Z) (lo: Z) (fb: Z) (OutR: (@list Z)) (OutX: (@list Z)) (F: (@list Z)) (T: (@list Z)) (PreH1 : (vsl_ok 128 vf )) (PreH2 : (0 < output_pixels_pre)) (PreH3 : (0 < channels_pre)) (PreH4 : (mp_ctxu T F OutX fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 15 )) (PreH5 : (mp_ctxu T F OutR fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 0 )) (PreH6 : ((Zlength (OutX)) = (Zlength (OutR)))) (PreH7 : (input_increment_pre = (8 * step ))) (PreH8 : (output_increment_pre = oinc)) (PreH9 : (0 <= input_pre)) (PreH10 : ((input_pre + ((Zlength (T)) * sizeof(PTR))) < 4611686018427387904)) (PreH11 : (0 <= output_x_pre)) (PreH12 : ((output_x_pre + ((Zlength (OutX)) * sizeof(UCHAR))) < 4611686018427387904)) (PreH13 : (0 <= output_r_pre)) (PreH14 : ((output_r_pre + ((Zlength (OutR)) * sizeof(UCHAR))) < 4611686018427387904)) (PreH15 : (params_pre <> 0)) ,
  (PtrArray.full input_pre (Zlength (T)) T )
  **  (UCharArray.full fb (Zlength (F)) F )
  **  (UCharArray.full output_x_pre (Zlength (OutX)) (mp_runz (0) (T) (F) (fb) (kernel_elements_pre) (input_offset_pre) (input_pixel_stride_pre) (step) (oinc) ((mp_nv (0) (lo))) ((mp_nv (0) (hi))) (channels_pre) (OutX) (output_pixels_pre)) )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  ((( &( "output_pixels" ) )) # UInt64  |-> output_pixels_pre)
  **  ((( &( "kernel_elements" ) )) # UInt64  |-> kernel_elements_pre)
  **  ((( &( "channels" ) )) # UInt64  |-> channels_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "input_offset" ) )) # UInt64  |-> input_offset_pre)
  **  ((( &( "input_pixel_stride" ) )) # UInt64  |-> input_pixel_stride_pre)
  **  ((( &( "output_x" ) )) # Ptr  |-> output_x_pre)
  **  ((( &( "output_r" ) )) # Ptr  |-> output_r_pre)
  **  ((( &( "input_increment" ) )) # UInt64  |-> input_increment_pre)
  **  ((( &( "output_increment" ) )) # UInt64  |-> output_increment_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (UCharArray.full output_r_pre (Zlength (OutR)) OutR )
|--
  “ (vsl_ok 128 vf ) ” 
  &&  “ (0 < output_pixels_pre) ” 
  &&  “ (0 < channels_pre) ” 
  &&  “ (mp_ctxu T F OutR fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 0 ) ” 
  &&  “ (input_increment_pre = (8 * step )) ” 
  &&  “ (output_increment_pre = oinc) ” 
  &&  “ (0 <= input_pre) ” 
  &&  “ ((input_pre + ((Zlength (T)) * sizeof(PTR))) < 4611686018427387904) ” 
  &&  “ (0 <= output_r_pre) ” 
  &&  “ ((output_r_pre + ((Zlength (OutR)) * sizeof(UCHAR))) < 4611686018427387904) ” 
  &&  “ (params_pre <> 0) ”
.

Definition equivalent_partial_solve_wit_2_aux := 
forall (params_pre: Z) (output_increment_pre: Z) (input_increment_pre: Z) (output_r_pre: Z) (output_x_pre: Z) (input_pixel_stride_pre: Z) (input_offset_pre: Z) (input_pre: Z) (channels_pre: Z) (kernel_elements_pre: Z) (output_pixels_pre: Z) (vf: (Z -> Z)) (oinc: Z) (step: Z) (hi: Z) (lo: Z) (fb: Z) (OutR: (@list Z)) (OutX: (@list Z)) (F: (@list Z)) (T: (@list Z)) (PreH1 : (vsl_ok 128 vf )) (PreH2 : (0 < output_pixels_pre)) (PreH3 : (0 < channels_pre)) (PreH4 : (mp_ctxu T F OutX fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 15 )) (PreH5 : (mp_ctxu T F OutR fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 0 )) (PreH6 : ((Zlength (OutX)) = (Zlength (OutR)))) (PreH7 : (input_increment_pre = (8 * step ))) (PreH8 : (output_increment_pre = oinc)) (PreH9 : (0 <= input_pre)) (PreH10 : ((input_pre + ((Zlength (T)) * sizeof(PTR))) < 4611686018427387904)) (PreH11 : (0 <= output_x_pre)) (PreH12 : ((output_x_pre + ((Zlength (OutX)) * sizeof(UCHAR))) < 4611686018427387904)) (PreH13 : (0 <= output_r_pre)) (PreH14 : ((output_r_pre + ((Zlength (OutR)) * sizeof(UCHAR))) < 4611686018427387904)) (PreH15 : (params_pre <> 0)) ,
  (PtrArray.full input_pre (Zlength (T)) T )
  **  (UCharArray.full fb (Zlength (F)) F )
  **  (UCharArray.full output_x_pre (Zlength (OutX)) (mp_runz (0) (T) (F) (fb) (kernel_elements_pre) (input_offset_pre) (input_pixel_stride_pre) (step) (oinc) ((mp_nv (0) (lo))) ((mp_nv (0) (hi))) (channels_pre) (OutX) (output_pixels_pre)) )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.full output_r_pre (Zlength (OutR)) OutR )
|--
  “ (vsl_ok 128 vf ) ” 
  &&  “ (0 < output_pixels_pre) ” 
  &&  “ (0 < channels_pre) ” 
  &&  “ (mp_ctxu T F OutR fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 0 ) ” 
  &&  “ (input_increment_pre = (8 * step )) ” 
  &&  “ (output_increment_pre = oinc) ” 
  &&  “ (0 <= input_pre) ” 
  &&  “ ((input_pre + ((Zlength (T)) * sizeof(PTR))) < 4611686018427387904) ” 
  &&  “ (0 <= output_r_pre) ” 
  &&  “ ((output_r_pre + ((Zlength (OutR)) * sizeof(UCHAR))) < 4611686018427387904) ” 
  &&  “ (params_pre <> 0) ” 
  &&  “ (vsl_ok 128 vf ) ” 
  &&  “ (0 < output_pixels_pre) ” 
  &&  “ (0 < channels_pre) ” 
  &&  “ (mp_ctxu T F OutX fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 15 ) ” 
  &&  “ (mp_ctxu T F OutR fb kernel_elements_pre input_offset_pre input_pixel_stride_pre step oinc channels_pre output_pixels_pre 0 ) ” 
  &&  “ ((Zlength (OutX)) = (Zlength (OutR))) ” 
  &&  “ (input_increment_pre = (8 * step )) ” 
  &&  “ (output_increment_pre = oinc) ” 
  &&  “ (0 <= input_pre) ” 
  &&  “ ((input_pre + ((Zlength (T)) * sizeof(PTR))) < 4611686018427387904) ” 
  &&  “ (0 <= output_x_pre) ” 
  &&  “ ((output_x_pre + ((Zlength (OutX)) * sizeof(UCHAR))) < 4611686018427387904) ” 
  &&  “ (0 <= output_r_pre) ” 
  &&  “ ((output_r_pre + ((Zlength (OutR)) * sizeof(UCHAR))) < 4611686018427387904) ” 
  &&  “ (params_pre <> 0) ”
  &&  (PtrArray.full input_pre (Zlength (T)) T )
  **  (UCharArray.full fb (Zlength (F)) F )
  **  (UCharArray.full output_r_pre (Zlength (OutR)) OutR )
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "min")) # UInt  |-> lo)
  **  ((&((params_pre)  # "xnn_u8_minmax_params" ->ₛ "scalar" .ₛ "max")) # UInt  |-> hi)
  **  (UCharArray.full output_x_pre (Zlength (OutX)) (mp_runz (0) (T) (F) (fb) (kernel_elements_pre) (input_offset_pre) (input_pixel_stride_pre) (step) (oinc) ((mp_nv (0) (lo))) ((mp_nv (0) (hi))) (channels_pre) (OutX) (output_pixels_pre)) )
.

Definition equivalent_partial_solve_wit_2 := equivalent_partial_solve_wit_2_pure -> equivalent_partial_solve_wit_2_aux.

Module Type VC_Correct.

Include mp_arrays_Strategy_Correct.

Axiom proof_of_equivalent_safety_wit_1 : equivalent_safety_wit_1.
Axiom proof_of_equivalent_return_wit_1 : equivalent_return_wit_1.
Axiom proof_of_equivalent_partial_solve_wit_1_pure : equivalent_partial_solve_wit_1_pure.
Axiom proof_of_equivalent_partial_solve_wit_1 : equivalent_partial_solve_wit_1.
Axiom proof_of_equivalent_partial_solve_wit_2_pure : equivalent_partial_solve_wit_2_pure.
Axiom proof_of_equivalent_partial_solve_wit_2 : equivalent_partial_solve_wit_2.

End VC_Correct.
