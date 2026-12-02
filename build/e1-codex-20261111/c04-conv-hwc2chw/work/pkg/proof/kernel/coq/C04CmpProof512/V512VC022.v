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
Definition originals_differ_return_wit_1 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA_2: OutState) (OB_2: OutState) (first: fp32) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : (vsl_ok 16 vf )) (PreH3 : (F = witness_memory)) (PreH4 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH5 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH6 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH8 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH10 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH11 : (sequential_witness O OA_2 OB_2 )) (PreH12 : (fp_related first (of32 (0)) )) (PreH13 : ~((fp32_eq first (of32 (1065353216)) ))) (PreH14 : (output_readable W OB_2 witness_output 4 (of32 (1065353216)) )) ,
  (((witness_output + (4 * sizeof(FLOAT)))) # Float  |-> (of32 (1065353216)))
  **  (output_read_loan W OB_2 (witness_output + (4 * sizeof(FLOAT))) (of32 (1065353216)) )
  **  (ro_data F )
|--
  EX (OA: OutState)  (OB: OutState) ,
  “ (retval = 1) ” 
  &&  “ (sequential_witness O OA OB ) ”
  &&  (ro_data F )
  **  (out_data W OB )
.


Lemma checked : originals_differ_return_wit_1.
Proof.
unfold originals_differ_return_wit_1.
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
Exists OA_2 OB_2.
entailer_with ltac:(first[assumption|reflexivity|lia]).
fsep_apply(return_output_read W OB_2(witness_output+4*4)(of32 1065353216));cancel.

all: match goal with |- ?G=>idtac "REMAINING" G end.
Qed.
Print Assumptions checked.
