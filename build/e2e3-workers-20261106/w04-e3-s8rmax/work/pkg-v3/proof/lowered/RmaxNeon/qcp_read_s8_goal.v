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
Require Import RmaxSpec.RmaxSpec.
Require Import RmaxNeon.Model.
Local Open Scope sac.
From RmaxNeon Require Import byte_arrays_strategy_goal.
From RmaxNeon Require Import byte_arrays_strategy_proof.

(*----- Function qcp_read_s8 -----*)

Definition qcp_read_s8_entail_wit_1 := 
(
forall (i_pre: Z) (p_pre: Z) (L: (@list Z)) (idx: Z) (count: Z) (base: Z) (PreH1 : (0 <= idx)) (PreH2 : (0 <= i_pre)) (PreH3 : ((idx + i_pre ) < count)) (PreH4 : (p_pre = (base + idx ))) ,
  (CharArray.full base count L )
|--
  “ (0 <= idx) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ ((idx + i_pre ) < count) ” 
  &&  “ (p_pre = (base + idx )) ”
  &&  (CharArray.missing_i base (idx + i_pre ) 0 count L )
  **  (((p_pre + (i_pre * sizeof(CHAR)))) # Char  |-> (Znth (idx + i_pre ) L 0))
) \/
(
forall (i_pre: Z) (p_pre: Z) (L: (@list Z)) (idx: Z) (count: Z) (base: Z) (PreH1 : (0 <= idx)) (PreH2 : (0 <= i_pre)) (PreH3 : ((idx + i_pre ) < count)) (PreH4 : (p_pre = (base + idx ))) ,
  (CharArray.full base count L )
|--
  (CharArray.missing_i base (idx + i_pre ) 0 count L )
  **  (((p_pre + (i_pre * sizeof(CHAR)))) # Char  |-> (Znth (idx + i_pre ) L 0))
).

Definition qcp_read_s8_entail_wit_1_split_goal_spatial := 
forall (i_pre: Z) (p_pre: Z) (L: (@list Z)) (idx: Z) (count: Z) (base: Z) (PreH1 : (0 <= idx)) (PreH2 : (0 <= i_pre)) (PreH3 : ((idx + i_pre ) < count)) (PreH4 : (p_pre = (base + idx ))) ,
  (CharArray.full base count L )
|--
  (CharArray.missing_i base (idx + i_pre ) 0 count L )
  **  (((p_pre + (i_pre * sizeof(CHAR)))) # Char  |-> (Znth (idx + i_pre ) L 0))
.

Definition qcp_read_s8_entail_wit_2 := 
(
forall (i_pre: Z) (p_pre: Z) (L: (@list Z)) (idx: Z) (count: Z) (base: Z) (PreH1 : (0 <= idx)) (PreH2 : (0 <= i_pre)) (PreH3 : ((idx + i_pre ) < count)) (PreH4 : (p_pre = (base + idx ))) ,
  (CharArray.missing_i base (idx + i_pre ) 0 count L )
  **  (((p_pre + (i_pre * sizeof(CHAR)))) # Char  |-> (Znth (idx + i_pre ) L 0))
|--
  “ (0 <= idx) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ ((idx + i_pre ) < count) ” 
  &&  “ (p_pre = (base + idx )) ”
  &&  (CharArray.full base count L )
) \/
(
forall (i_pre: Z) (p_pre: Z) (L: (@list Z)) (idx: Z) (count: Z) (base: Z) (PreH1 : (0 <= idx)) (PreH2 : (0 <= i_pre)) (PreH3 : ((idx + i_pre ) < count)) (PreH4 : (p_pre = (base + idx ))) ,
  (CharArray.missing_i base (idx + i_pre ) 0 count L )
  **  (((p_pre + (i_pre * sizeof(CHAR)))) # Char  |-> (Znth (idx + i_pre ) L 0))
|--
  (CharArray.full base count L )
).

Definition qcp_read_s8_entail_wit_2_split_goal_spatial := 
forall (i_pre: Z) (p_pre: Z) (L: (@list Z)) (idx: Z) (count: Z) (base: Z) (PreH1 : (0 <= idx)) (PreH2 : (0 <= i_pre)) (PreH3 : ((idx + i_pre ) < count)) (PreH4 : (p_pre = (base + idx ))) ,
  (CharArray.missing_i base (idx + i_pre ) 0 count L )
  **  (((p_pre + (i_pre * sizeof(CHAR)))) # Char  |-> (Znth (idx + i_pre ) L 0))
|--
  (CharArray.full base count L )
.

Definition qcp_read_s8_return_wit_1 := 
forall (i_pre: Z) (p_pre: Z) (L: (@list Z)) (idx: Z) (count: Z) (base: Z) (PreH1 : (0 <= idx)) (PreH2 : (0 <= i_pre)) (PreH3 : ((idx + i_pre ) < count)) (PreH4 : (p_pre = (base + idx ))) ,
  (CharArray.full base count L )
|--
  “ ((Znth (idx + i_pre ) L 0) = (Znth (idx + i_pre ) L 0)) ”
  &&  (CharArray.full base count L )
.

Module Type VC_Correct.

Include byte_arrays_Strategy_Correct.

Axiom proof_of_qcp_read_s8_entail_wit_1 : qcp_read_s8_entail_wit_1.
Axiom proof_of_qcp_read_s8_entail_wit_2 : qcp_read_s8_entail_wit_2.
Axiom proof_of_qcp_read_s8_return_wit_1 : qcp_read_s8_return_wit_1.

End VC_Correct.
