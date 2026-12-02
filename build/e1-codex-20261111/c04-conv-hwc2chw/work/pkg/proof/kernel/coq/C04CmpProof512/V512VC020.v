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
From C04Rvv Require Import WitnessFinal.
Definition originals_differ_entail_wit_1 := 
(
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA_2: OutState) (PreH1 : (state_related OA_2 (named_A (F) (O) (input_pre) (zero_pre) (weights_pre) (output_pre) (5) (5) (1) (4) (12) (36) (0) (3) ((bits32 ((of32 (lo25))))) ((bits32 ((of32 (hi25)))))) )) (PreH2 : (unwritten_frame O OA_2 output_pre 12 36 4 0 3 ((5 + 1 ) ÷ 2 ) )) (PreH3 : (vsl_ok 16 vf )) (PreH4 : (F = witness_memory)) (PreH5 : (input_pre = witness_input)) (PreH6 : (zero_pre = witness_zero)) (PreH7 : (weights_pre = witness_weights)) (PreH8 : (output_pre = witness_output)) (PreH9 : (params_pre = witness_params)) (PreH10 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH11 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH12 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH13 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
  (ro_data F )
  **  (out_data W OA_2 )
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
  **  ((( &( "weights" ) )) # Ptr  |-> weights_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  EX (a: fp32)  (OA: OutState) ,
  “ (vsl_ok 16 vf ) ” 
  &&  “ (F = witness_memory) ” 
  &&  “ (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout witness_output 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W witness_output 12 36 4 0 3 3 ) ” 
  &&  “ (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (state_related OA (witness_A_from (O)) ) ” 
  &&  “ (output_readable W OA witness_output 4 a ) ” 
  &&  “ (fp_related a (of32 (0)) ) ” 
  &&  “ ~((fp32_eq a (of32 (1065353216)) )) ”
  &&  ((( &( "input" ) )) # Ptr  |-> witness_input)
  **  ((( &( "zero" ) )) # Ptr  |-> witness_zero)
  **  ((( &( "weights" ) )) # Ptr  |-> witness_weights)
  **  ((( &( "output" ) )) # Ptr  |-> witness_output)
  **  ((( &( "params" ) )) # Ptr  |-> witness_params)
  **  (ro_data F )
  **  (out_data W OA )
) \/
(
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA_2: OutState) (PreH1 : (state_related OA_2 (named_A (F) (O) (input_pre) (zero_pre) (weights_pre) (output_pre) (5) (5) (1) (4) (12) (36) (0) (3) ((bits32 ((of32 (lo25))))) ((bits32 ((of32 (hi25)))))) )) (PreH2 : (unwritten_frame O OA_2 output_pre 12 36 4 0 3 ((5 + 1 ) ÷ 2 ) )) (PreH3 : (vsl_ok 16 vf )) (PreH4 : (F = witness_memory)) (PreH5 : (input_pre = witness_input)) (PreH6 : (zero_pre = witness_zero)) (PreH7 : (weights_pre = witness_weights)) (PreH8 : (output_pre = witness_output)) (PreH9 : (params_pre = witness_params)) (PreH10 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH11 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH12 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH13 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
  TT && emp 
|--
  EX (a: fp32) ,
  “ (input_domain witness_memory witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout witness_output 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W witness_output 12 36 4 0 3 3 ) ” 
  &&  “ (present witness_memory &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present witness_memory &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (witness_memory) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (witness_memory) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (state_related OA_2 (witness_A_from (O)) ) ” 
  &&  “ (output_readable W OA_2 witness_output 4 a ) ” 
  &&  “ (fp_related a (of32 (0)) ) ” 
  &&  “ ~((fp32_eq a (of32 (1065353216)) )) ”
  &&  emp
).


Lemma checked : originals_differ_entail_wit_1.
Proof.
unfold originals_differ_entail_wit_1.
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
all: try apply witness_B_prefix_domain.
all: change(sizeof(FLOAT))with 4%Z.
all: try solve[apply lend_output_read;match goal with H:output_readable _ _ _ _ _ |- _=>destruct H as[?[? ?]];assumption end].
all: try solve[fsep_apply(return_output_read W OA (witness_output+4*4) a);cancel].
change(state_related OA_2(witness_A_from O))in PreH1.
destruct(witness_A_readable W O OA_2 PreH12 PreH1)as[a[HR[HZ HNE]]].
Exists a;entailer_with ltac:(first[assumption|reflexivity|lia]).

all: match goal with |- ?G=>idtac "REMAINING" G end.
Qed.
Print Assumptions checked.
