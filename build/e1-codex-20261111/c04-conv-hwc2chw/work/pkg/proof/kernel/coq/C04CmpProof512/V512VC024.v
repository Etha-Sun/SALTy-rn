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
Require Import C04Spec.Model.
Require Import C04Spec.Memory C04Spec.StructsNeon.
Require Import C04Spec.DomainFacts.
Require Import NeonLib.NeonLib C04Join.OutputMemory C04Join.OutputBridge C04Join.OutputWindowsAll.
Require Import C04Lane.OutputLane.
Require Import C04Rvv.CellRead.
Require Import C04Rvv.RowPrefixFacts C04Rvv.OutputSpan VektoRvv.RvvModel.
Require Import C04Rvv.OutputRead.
Require Import C04Bridge.Cex C04Rvv.CounterexampleCells C04Rvv.SpecFacts C04Rvv.ComparatorFacts.
Local Open Scope sac.
From specmemory Require Import specmemory_strategy_goal.
From specmemory Require Import specmemory_strategy_proof.

From C04Actual Require Import AddressFacts ArithmeticTactics ResourceTactics.
From C04Rvv Require Import BModel OutputSpan RowPrefixFacts StoreFacts InputFacts BiasFacts WidthBounds TupleFacts MaskFacts MaskCast.
Local Opaque b_progress b_pixels b_raw pixel_A pixel_B step_A step_B rv_ffma rv_fmax rv_fmin named_A named_B final_state.
Definition originals_differ_partial_solve_wit_1_pure := 
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_pre = witness_input)) (PreH4 : (zero_pre = witness_zero)) (PreH5 : (weights_pre = witness_weights)) (PreH6 : (output_pre = witness_output)) (PreH7 : (params_pre = witness_params)) (PreH8 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH9 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH10 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH11 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH12 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH13 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH14 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
  **  ((( &( "weights" ) )) # Ptr  |-> weights_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (ro_data F )
  **  (out_data W O )
|--
  “ (5 = 5) ” 
  &&  “ (5 = 5) ” 
  &&  “ (0 = 0) ” 
  &&  “ (3 = 3) ” 
  &&  “ (input_pre = input_pre) ” 
  &&  “ (zero_pre = zero_pre) ” 
  &&  “ (weights_pre = weights_pre) ” 
  &&  “ (output_pre = output_pre) ” 
  &&  “ (1 = 1) ” 
  &&  “ (4 = 4) ” 
  &&  “ (12 = 12) ” 
  &&  “ (36 = 36) ” 
  &&  “ (params_pre = params_pre) ” 
  &&  “ (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout output_pre 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W output_pre 12 36 4 0 3 ((5 + 1 ) ÷ 2 ) ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (0 < 5) ” 
  &&  “ (0 < 5) ” 
  &&  “ (0 < 4) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < 3) ”
.


Definition originals_differ_partial_solve_wit_1_aux := 
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_pre = witness_input)) (PreH4 : (zero_pre = witness_zero)) (PreH5 : (weights_pre = witness_weights)) (PreH6 : (output_pre = witness_output)) (PreH7 : (params_pre = witness_params)) (PreH8 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH9 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH10 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH11 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH12 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH13 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH14 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
  (ro_data F )
  **  (out_data W O )
|--
  “ (5 = 5) ” 
  &&  “ (5 = 5) ” 
  &&  “ (0 = 0) ” 
  &&  “ (3 = 3) ” 
  &&  “ (input_pre = input_pre) ” 
  &&  “ (zero_pre = zero_pre) ” 
  &&  “ (weights_pre = weights_pre) ” 
  &&  “ (output_pre = output_pre) ” 
  &&  “ (1 = 1) ” 
  &&  “ (4 = 4) ” 
  &&  “ (12 = 12) ” 
  &&  “ (36 = 36) ” 
  &&  “ (params_pre = params_pre) ” 
  &&  “ (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout output_pre 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W output_pre 12 36 4 0 3 ((5 + 1 ) ÷ 2 ) ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (0 < 5) ” 
  &&  “ (0 < 5) ” 
  &&  “ (0 < 4) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < 3) ” 
  &&  “ (vsl_ok 16 vf ) ” 
  &&  “ (F = witness_memory) ” 
  &&  “ (input_pre = witness_input) ” 
  &&  “ (zero_pre = witness_zero) ” 
  &&  “ (weights_pre = witness_weights) ” 
  &&  “ (output_pre = witness_output) ” 
  &&  “ (params_pre = witness_params) ” 
  &&  “ (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout output_pre 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W output_pre 12 36 4 0 3 3 ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ”
  &&  (ro_data F )
  **  (out_data W O )
.


Definition originals_differ_partial_solve_wit_1 := originals_differ_partial_solve_wit_1_pure -> originals_differ_partial_solve_wit_1_aux.


Lemma checked : originals_differ_partial_solve_wit_1.
Proof.
unfold originals_differ_partial_solve_wit_1.
intros _;unfold originals_differ_partial_solve_wit_1_aux.
try (lazymatch goal with |- _ \/ _ =>right end).
LLM_pre_process ltac:(first[assumption|reflexivity|lia]);subst.
all: try (unfold UndefStructPredvfloat32m1_t,UndefStructPredvfloat32m1x6_t,UndefStructPredvint32m1_t,UndefStructPredvuint32m1_t,UndefStructPredvbool32_t).
all: repeat rewrite const_arrow_addr.
all: entailer_with ltac:(first[assumption|reflexivity|lia]).
all: subst.
all: try reflexivity.
all: try scalar_arithmetic.
all: try apply b_progress_initial.
all: try match goal with |- ?pre |-- ?post =>lazymatch pre with context[b_cell_loan ?F ?p] =>sep_apply(scalar_cell_return F p) end end.
all: try (apply scalar_cell_lend;assumption).
all: try match goal with |- ?pre |-- ?post =>lazymatch pre with context[b_output_loan ?W ?O ?p ?n] =>sep_apply(return_vector_span W O p n) end end.

all: try (entailer_with ltac:(first[assumption|reflexivity|lia])).
all: match goal with |- ?G =>idtac "REMAINING" G end.
Qed.
Print Assumptions checked.
