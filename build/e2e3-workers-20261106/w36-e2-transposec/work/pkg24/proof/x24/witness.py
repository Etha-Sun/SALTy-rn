"""Gate g10 helper: non-emptiness of the Require of spec.c::equivalent.  The statement is generated from the QCP goal
`equivalent_partial_solve_wit_1_pure` of the equivalence unit (pure hypotheses PreH* and the heap atoms of the Require, the cells of
the function's own parameters dropped); proof/witness/NonEmpty.v proves a concrete instance of it."""
import re

HEADER = """Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem CommonAssertion ConAssertion SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import VektoSpec.Observation.
Require Import XtLib.XtBaseE.
Require Import XtLib.XtDefs.
Require Import VektoRvv.RvvModel.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.
"""
FORBIDDEN = re.compile(r'\b(?:Admitted|admit|Axiom|Axioms|Parameter|Parameters|Conjecture|Hypothesis|Hypotheses|Variable|Variables)\b')


def _binders(body):
    position = body.index('forall') + len('forall')
    out = []
    while True:
        while body[position].isspace():
            position += 1
        if body[position] != '(':
            break
        depth, begin = 0, position
        while True:
            depth += (body[position] == '(') - (body[position] == ')')
            position += 1
            if depth == 0:
                break
        out.append(body[begin + 1:position - 1])
    return out, position


def statement_from_goal(goal):
    """returns (statement text, N) where N is the VLMAX of `vsl_ok N vf` in the Require"""
    start = goal.index('Definition equivalent_partial_solve_wit_1_pure')
    body = goal[start:goal.index('|--', start)]
    binders, position = _binders(body)
    variables = [b.split(':', 1) for b in binders if not b.startswith('PreH')]
    pure = [b.split(':', 1)[1].strip() for b in binders if b.startswith('PreH')]
    lines = [l.strip().lstrip('*').strip() for l in body[position:].splitlines()]
    spatial = [l for l in lines if l.startswith('(') and not l.startswith('((( &(')]
    if not (pure and spatial):
        raise ValueError('witness: empty hypotheses')
    n = [int(m.group(1)) for p in pure for m in [re.match(r'\(vsl_ok (\d+) vf\s*\)$', p)] if m]
    if len(n) != 1:
        raise ValueError('witness: no unique vsl_ok in the Require')
    names = ' '.join('(%s: %s)' % (a.strip(), t.strip()) for a, t in variables)
    stmt = ('Definition equivalent_pre_satisfiable : Prop :=\n  exists %s (s : model),\n    %s /\\\n    (%s) s.\n'
            % (names, ' /\\ '.join(pure), ' **\n     '.join(spatial)))
    return stmt, n[0]


def witness_text(goal, proof):
    stmt, n = statement_from_goal(goal)
    code = re.sub(r'\(\*.*?\*\)', '', proof, flags=re.S)
    if FORBIDDEN.search(code) or 'Declare Module' in code:
        raise ValueError('forbidden declaration in the witness proof')
    return (HEADER + stmt + '\nDefinition XT_NVAL : Z := %d.\n' % n + proof +
            '\nDefinition witness_check : equivalent_pre_satisfiable := equivalent_pre_nonempty.\nPrint Assumptions witness_check.\n'), stmt, n
