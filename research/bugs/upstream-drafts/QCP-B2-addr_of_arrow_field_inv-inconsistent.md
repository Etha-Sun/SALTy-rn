# Soundness: axiom `addr_of_arrow_field_inv` is inconsistent with other QCP axioms (proves `False`)

**Target:** QCP verifier authors | **Severity:** HIGH (an axiom of the shipped library makes the logic inconsistent, so any development that uses it is vacuous)

## Affected component / version
QCP 2.1.4, `CNotation.v:579`:
```coq
addr_of_arrow_field_inv : eval_addr_expr (&(x->F)) = eval_addr_expr (&(y->F)) -> x = y
```
(conclusion is syntactic equality of expressions). Fixed commit: none known.

## Environment
Coq as shipped with QCP 2.1.4. TODO: exact Coq version for the record.

## Reproducer (machine-checked)
```coq
From SimpleC.SL Require Import CNotation SeparationLogic.
Require Import Coq.ZArith.ZArith Coq.Strings.String.
Theorem qcp_inv_inconsistent: False.
Proof.
  set (L := LE_var "a"%string).
  set (x := RE_addr_of L).
  set (y := RE_const (eval_addr_expr x) FET_int).
  assert (Hxy: rvalue_expr_equiv y x) by apply Snaive_C_Rules64.eval_addr.
  assert (He: eval_addr_expr (RE_addr_of (LE_arrow_field y "f"%string))
            = eval_addr_expr (RE_addr_of (LE_arrow_field x "f"%string))).
  { apply eval_addr_expr_congr, RE_addr_of_congr, LE_arrow_field_congr; [exact Hxy | reflexivity]. }
  apply addr_of_arrow_field_inv in He. discriminate He.
Qed.
Print Assumptions qcp_inv_inconsistent.
```
`Print Assumptions` lists exactly the axioms used: `addr_of_arrow_field_inv` plus the `eval_addr` rule and the congruence axioms.

Idea: `y` is a constant expression equal to `x` up to `rvalue_expr_equiv` (from `eval_addr`); the congruence axioms give equal evaluated addresses for `y->f` and `x->f`; `_inv` then forces `y = x` syntactically, but the constructors differ.

## Reachability
Any user proof that depends on `addr_of_arrow_field_inv` (directly or via a tactic). We checked that none of our packages used it; the other QCP axioms we rely on were shown consistent by a model (so the inconsistency is specific to this axiom in combination with the others).

## Suggested fix
Weaken the conclusion to semantic equality, e.g. `eval_addr_expr x = eval_addr_expr y` (or `rvalue_expr_equiv x y`), or remove the axiom if unused. TODO: check which QCP-provided lemmas rely on it.
