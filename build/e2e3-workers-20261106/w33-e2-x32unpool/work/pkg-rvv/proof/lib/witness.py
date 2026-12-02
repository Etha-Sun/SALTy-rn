"""Gate witness: non-emptiness of the Require of spec.c::equivalent.  For each VLEN the statement is generated from the QCP goal
`equivalent_partial_solve_wit_1_pure` of the equivalence unit (the pure hypotheses and the heap atoms of the Require, the cells of
the function's own parameters dropped); proof/witness/NonEmpty.v proves a concrete instance of it (the proof does not depend on
the VLEN: it only needs vsl_ok VLANES vf for the function vf := min a VLANES)."""
from pathlib import Path
import re

from common import PKG, GateError, require, run, strip_coq_comments
from gates_a import UNITS, LANES

HEADER = """Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem CommonAssertion ConAssertion SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From UnpoolSpec Require Import UnpoolSpec.
From VektoRvv Require Import RvvModel.
Require Import UnRvvModel@V@.Model.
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
    start = goal.index('Definition equivalent_partial_solve_wit_1_pure')
    body = goal[start:goal.index('|--', start)]
    binders, position = _binders(body)
    variables = [b.split(':', 1) for b in binders if not b.startswith('PreH')]
    pure = [b.split(':', 1)[1].strip() for b in binders if b.startswith('PreH')]
    lines = [l.strip().lstrip('*').strip() for l in body[position:].splitlines()]
    spatial = [l for l in lines if l.startswith('(') and not l.startswith('((( &(')]
    require(pure and spatial, 'witness: empty hypotheses')
    names = ' '.join('(%s: %s)' % (n.strip(), t.strip()) for n, t in variables)
    return ('Definition equivalent_pre_satisfiable : Prop :=\n  exists %s (s : model),\n    %s /\\\n    (%s) s.\n'
            % (names, ' /\\ '.join(pure), ' **\n     '.join(spatial)))


def gate_witness(context):
    from gates_b import PRLIMIT, COQ_TIMEOUT, coq_flags, logical_paths, read_allowlist, axiom_names
    run_dir = context['run_dir']
    proof = (PKG / 'proof/witness/NonEmpty.v').read_text()
    code = strip_coq_comments(proof)
    require(not FORBIDDEN.search(code) and 'Declare Module' not in code, 'forbidden declaration in the witness proof')
    allowed = set(read_allowlist(PKG / 'proof/assumptions-allowlist.txt'))
    out = {}
    for v in LANES:
        goal = (run_dir / 'qcp' / ('eq%d' % v) / 'equiv_goal.v').read_text()
        statement = statement_from_goal(goal)
        d = run_dir / 'witness' / str(v)
        d.mkdir(parents=True, exist_ok=True)
        text = (HEADER.replace('@V@', str(v)) + statement + '\n' + proof + '\nDefinition witness_check : equivalent_pre_satisfiable := equivalent_pre_nonempty.\n'
                'Print Assumptions witness_check.\n')
        (d / 'Witness.v').write_text(text)
        (d / 'statement.v').write_text(statement)
        cmd = PRLIMIT + ['timeout', str(COQ_TIMEOUT), 'coqc'] + coq_flags() + logical_paths(run_dir) + [str(d / 'Witness.v')]
        rc, text_out = run(cmd, cwd=d, log=d / 'Witness.log', check=False, record=context['commands'])
        require(rc == 0, 'witness does not compile (VLEN %d):\n%s' % (v, text_out[-3000:]))
        names = axiom_names(text_out[text_out.index('Axioms:'):] if 'Axioms:' in text_out else text_out)
        unknown = sorted(n for n in names if not any(a == n or a.endswith('.' + n) for a in allowed))
        require(not unknown, 'witness uses axioms outside the allowlist: ' + ', '.join(unknown))
        out[v] = {'axioms': sorted(names), 'statement': 'run/witness/%d/statement.v' % v}
    return out
