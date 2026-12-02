Require Import C03Msg35Support.ExtraTactics C03Msg35Support.Math C03Msg35Support.SelectedAddress.
From FloatIndirect Require Import InputMapping.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From Coq Require Import ZArith Lia.
Import Snaive_C_Rules64. Local Open Scope sac. Local Open Scope Z_scope.
Ltac normalize_selected_cc :=
 repeat rewrite selected_zero in *;repeat rewrite selected_no_offset in *;
 repeat multimatch goal with |- _ |-- ?Q=>
  multimatch Q with context[unsigned_last_nbits(Znth ?j ?entries 0)64]=>
   multimatch goal with HM:input_mapping ?K ?zero ?off entries ?refs ?blocks|-_=>
    let HE:=fresh in pose proof(entry_cast K zero off entries refs blocks j HM ltac:(lia))as HE;
    rewrite HE in *
   end end end;
 repeat multimatch goal with |- _ |-- ?Q=>
  multimatch Q with context[unsigned_last_nbits(Znth ?j ?entries 0+?off)64]=>
   multimatch goal with HM:input_mapping ?K ?zero off entries ?refs ?blocks|-_=>
    let HE:=fresh in pose proof(selected_nonzero_cast K zero off entries refs blocks j HM ltac:(lia)ltac:(congruence))as HE;
    rewrite(entry_cast K zero off entries refs blocks j HM ltac:(lia))in HE;
    rewrite HE in *
   end end end.
