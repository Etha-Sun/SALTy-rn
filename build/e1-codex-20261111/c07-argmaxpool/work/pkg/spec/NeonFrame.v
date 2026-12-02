From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Export FrameSupport AlignArrays.
Import Snaive_C_Rules64.
Local Open Scope sac.
Ltac align_neon_array_leaves l :=
 lazymatch l with
 | nil=>idtac
 | cons(norm_asrt ?x)?xs=>align_array_leaf x;align_neon_array_leaves xs
 | cons _ ?xs=>align_neon_array_leaves xs
 end.
Ltac align_neon_arrays :=match goal with|-_|--?Q=>let r:=All_listasrts Q in align_neon_array_leaves r end.
