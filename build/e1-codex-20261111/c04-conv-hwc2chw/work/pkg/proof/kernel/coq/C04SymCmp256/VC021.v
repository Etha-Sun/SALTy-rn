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
Require Import C04Spec.CounterexampleWitness C04Witness.SymbolicData C04Witness.Numerical C04Witness.CallFacts.
Local Open Scope sac.
From specmemory Require Import specmemory_strategy_goal.
From specmemory Require Import specmemory_strategy_proof.

Require Import C04SymGoal256.unit_goal.
From C04Actual Require Import AddressFacts ArithmeticTactics ResourceTactics.
From C04Witness Require Import Domains CallFacts.
Local Opaque pixel_A pixel_B step_A step_B named_A named_B final_state read_map sym_A cex_field_distinct cex_min_addr cex_max_addr.
Lemma checked : originals_differ_entail_wit_2.
Proof.
unfold originals_differ_entail_wit_2.
try (lazymatch goal with |- _ \/ _ =>right end).
LLM_pre_process ltac:(first[assumption|reflexivity|lia]);subst.
all: repeat rewrite const_arrow_addr.
all: entailer_with ltac:(first[assumption|reflexivity|lia]).
all: subst.
all: try reflexivity.
all: try scalar_arithmetic.
all: try (entailer_with ltac:(first[assumption|reflexivity|lia])).
all: try (apply read_prefix_domain;assumption).
all: try change(sizeof(FLOAT))with 4%Z.
all: try solve[apply lend_output_read;match goal with H:output_readable _ _ _ _ _ |- _=>destruct H as[?[? ?]];assumption end].
all: try solve[match goal with |-context[ro_data _]=>
 match goal with H:output_readable ?W ?O ?p ?i ?v|-_=>
 fsep_apply(return_output_read W O(p+4*i)v);cancel end end].
change(bits32(of32 lo25))with lo25 in *;change(bits32(of32 hi25))with hi25 in *.
fold(sym_B T(cex_min_addr 4)(cex_max_addr 4)OA_2).
Exists OA_2.
assert(HS:sym_sequential T(cex_min_addr 4)(cex_max_addr 4)O OA_2(sym_B T(cex_min_addr 4)(cex_max_addr 4)OA_2))by(apply sym_sequential_posts;assumption).
assert(HR:output_readable W(sym_B T(cex_min_addr 4)(cex_max_addr 4)OA_2)(T+20480)4(of32 1065353216))by(apply sym_B_readable;assumption).
entailer_with ltac:(first[assumption|reflexivity|lia]).
all:match goal with|-?G=>idtac "REMAINING" G end.
Qed.
Print Assumptions checked.
