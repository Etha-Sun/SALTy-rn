"""Non-emptiness witness gate: the statement is generated from the QCP goal of the first call inside `equivalent` (it carries
exactly the Require of `equivalent`: every pure conjunct and the spatial precondition), the proof is checked separately.

The statement says: there are values of all universally quantified variables of the goal and a memory model that satisfy every
pure hypothesis and the array part of the spatial precondition.  Atoms that are not part of the input domain are dropped, each
for a stated reason (see ATOM_NOTES): the frame cells of the function's own parameters, and the two stores into the
parameter struct (the field addresses of C structs are uninterpreted terms in the Coq logic of QCP, so no concrete heap can
be exhibited for them)."""
import re

HEADER = '''Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.
From VektoRvv Require Import RvvModel.
From Vmc Require Import VmcSpec VmcX86.
'''

ATOM_NOTES = {
    'frame cells of the parameters of `equivalent`': 'QCP stores the C parameters of the entry function in its stack frame; they are not part of the input domain',
    'stores into the xnn_f32_minmax_params struct': 'struct field addresses (->s) are uninterpreted in the Coq logic, no concrete heap can be given',
}
FORBIDDEN = re.compile(r'\b(Axiom|Axioms|Admitted|admit|Parameter|Parameters|Hypothesis|Hypotheses|Conjecture|Variable|Variables|Abort|Declare)\b')


def top_groups(s):
    out, depth, start = [], 0, None
    for i, c in enumerate(s):
        if c == '(':
            if depth == 0:
                start = i
            depth += 1
        elif c == ')':
            depth -= 1
            if depth == 0:
                out.append(s[start + 1:i])
    return out


def statement(goal_text, suffix, entail='equivalent_partial_solve_wit_1_pure'):
    m = re.search(r'Definition ' + entail + r' :=\s*forall (.*?)\s*,\s*\n(.*?)\n\|--', goal_text, flags=re.S)
    assert m, 'goal not found: ' + entail
    binders = top_groups(m.group(1))
    names = [b.split(':', 1)[0].strip() for b in binders]
    atoms = [a.strip() for a in re.split(r'\*\*', m.group(2)) if a.strip()]
    frame = [a for a in atoms if re.match(r'^\(\(\( &\( "\w+" \) \)\)', a)]
    params = [a for a in atoms if '"xnn_f32_minmax_params"' in a]
    kept = [a for a in atoms if a not in frame and a not in params]
    assert len(frame) == 9 and len(params) == 2, (len(frame), len(params))
    assert len(kept) == 4 and all(re.match(r'^\(FloatArray\.(full|undef_full) ', a) and '"' not in a for a in kept), kept
    pure = [b.split(':', 1)[1].strip() for b, n in zip(binders, names) if n.startswith('PreH')]
    ex = ' '.join('(%s)' % b for b, n in zip(binders, names) if not n.startswith('PreH'))
    stmt = 'Definition equivalent_pre_satisfiable_%s : Prop :=\n  exists %s (s : model),\n    %s /\\\n    (%s) s.\n' % (
        suffix, ex, ' /\\ '.join(pure), ' **\n     '.join(kept))
    return stmt, [n for n in names if not n.startswith('PreH')], dict(frame_atoms=len(frame), param_struct_atoms=len(params), kept_atoms=len(kept))


def strip_comments(text):
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith('(*', i):
            depth += 1
            i += 2
        elif depth and text.startswith('*)', i):
            depth -= 1
            i += 2
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return ''.join(out)


def check_source(text, suffixes):
    code = strip_comments(text)
    bad = FORBIDDEN.findall(code)
    assert not bad, 'forbidden words in the witness proof: %s' % sorted(set(bad))
    for s in suffixes:
        assert re.search(r'Theorem\s+equivalent_pre_nonempty_%s\s*:\s*equivalent_pre_satisfiable_%s\s*\.' % (s, s), code), 'theorem missing: ' + s
