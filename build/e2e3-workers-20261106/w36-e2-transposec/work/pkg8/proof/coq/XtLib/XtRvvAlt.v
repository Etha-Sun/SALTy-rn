(* Choosing the right disjunct of a (nested) assertion disjunction  A |-- P || Q. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Ltac vc_left := eapply derivable1_trans; [ | apply derivable1_orp_intros1 ].
Ltac vc_right := eapply derivable1_trans; [ | apply derivable1_orp_intros2 ].

(* try tac on the goal; if it fails go down into either side of a disjunction *)
Ltac vc_alt tac := first [ tac | (vc_left; vc_alt tac) | (vc_right; vc_alt tac) ].

Ltac vc_ulmod :=
  unfold unsigned_last_nbits; change (2 ^ 64) with 18446744073709551616;
  repeat (rewrite Z.add_mod_idemp_l by lia);
  repeat (rewrite Z.add_mod_idemp_r by lia);
  try (rewrite ?Z.sub_diag, ?Z.mul_0_r, ?Z.mul_0_l, ?Z.add_0_r);
  first [ reflexivity | (f_equal; ring) | (apply Z.mod_unique_pos; lia) ].
