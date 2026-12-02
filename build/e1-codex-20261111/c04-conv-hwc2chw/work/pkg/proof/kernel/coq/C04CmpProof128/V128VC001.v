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
Definition compare_witness_pixel_return_wit_1 := 
forall (y_pre: Z) (x_pre: Z) (a: fp32) (PreH1 : (fp32_ne a (of32 (1065353216)) )) (PreH2 : (fp_related a (of32 (0)) )) (PreH3 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  ((x_pre) # Float  |-> a)
  **  ((y_pre) # Float  |-> (of32 (1065353216)))
|--
  “ (1 = 1) ”
  &&  ((x_pre) # Float  |-> a)
  **  ((y_pre) # Float  |-> (of32 (1065353216)))
.

(*----- Function originals_differ -----*)


Lemma checked : compare_witness_pixel_return_wit_1.
Proof.
unfold compare_witness_pixel_return_wit_1.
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
