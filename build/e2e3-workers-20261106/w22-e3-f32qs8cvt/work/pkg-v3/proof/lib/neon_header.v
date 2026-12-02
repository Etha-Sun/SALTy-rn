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
Require Import CvtLanes.LaneBase.
Require Import CvtLanes.NeonLanes.
Require Import CvtLanes.NeonLists.
Require Import CvtNeon.Model.
Local Open Scope sac.
From CvtNeon Require Import cvt_neon_strategy_goal.
From CvtNeon Require Import cvt_neon_strategy_proof.

(*----- Function xnn_f32_qs8_vcvt_ukernel__neonv8_u32 -----*)

