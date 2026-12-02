Require Import C03Msg35Support.Math C03Msg35Support.SelectedAddress.
Require Import C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize.
From Coq Require Import ZArith Lia.
From FloatIndirect Require Import InputMapping.
From AUXLib Require Import ListLib.
Import Snaive_C_Rules64.
Local Open Scope sac.
Local Open Scope Z_scope.
Ltac fresh_fact P tac :=
 tryif(match goal with H:P|-_=>idtac end)then fail else
 let H:=fresh "MathFact"in assert(H:P)by tac.
Ltac derive_entry_bounds := repeat multimatch goal with
 HT:Z.rem ?total 8=0,HP:Z.rem ?p 8=0,HC:?p<= ?total|-_=>
 let P:=constr:(0<=(total-p)÷8<total÷8)in
 fresh_fact P ltac:(apply entry_bounds;lia)
end.
Ltac derive_read_width width := repeat multimatch goal with
 HT:Z.rem ?total 4=0,HP:Z.rem ?p 4=0,HC:?p<= ?total|-_=>
 let P:=constr:(0<=(total-p)÷4 /\(total-p)÷4+width<=total÷4 /\total-p=((total-p)÷4)*4)in
 fresh_fact P ltac:(apply remaining_geometry;try lia;pose proof(Z.quot_rem p 4 ltac:(lia));lia)
end.
Ltac normalize_selected :=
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
    let HE:=fresh in pose proof(selected_nonzero_cast K zero off entries refs blocks j HM ltac:(lia)ltac:(assumption))as HE;
    rewrite(entry_cast K zero off entries refs blocks j HM ltac:(lia))in HE;
    rewrite HE in *
   end end end.
