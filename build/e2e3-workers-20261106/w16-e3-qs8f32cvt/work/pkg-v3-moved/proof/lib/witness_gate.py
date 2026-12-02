"""Non-emptiness witness gate: the statement is generated from the QCP goal of spec.c::equivalent (never hand-written);
the concrete instance is proof/witness/NonEmpty.v."""
import re

HEADER = '''Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.
'''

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


def statement(goal_text, aux='equivalent_partial_solve_wit_1_aux'):
    """exists the quantified variables and a memory state satisfying every pure hypothesis and the heap precondition of
    `equivalent` (the function's own locals/params cells dropped), read from the aux goal of its first call witness."""
    m = re.search(r'Definition ' + aux + r' :=\s*\n\s*forall (.*?)\s*,\s*\n(.*?)\n\|--', goal_text, flags=re.S)
    assert m, 'goal not found: ' + aux
    binders = top_groups(m.group(1))
    names = [b.split(':', 1)[0].strip() for b in binders]
    atoms = [a.strip() for a in re.split(r'\*\*', m.group(2)) if a.strip()]
    atoms = [a for a in atoms if '"' not in a]
    assert atoms, 'no spatial atoms'
    pure = [b.split(':', 1)[1].strip() for b, n in zip(binders, names) if n.startswith('PreH')]
    ex = ' '.join('(%s)' % b for b, n in zip(binders, names) if not n.startswith('PreH'))
    stmt = 'Definition equivalent_pre_satisfiable : Prop :=\n  exists %s (s : model),\n    %s /\\\n    (%s) s.\n' % (
        ex, ' /\\ '.join(pure), ' **\n     '.join(atoms))
    return stmt, [n for n in names if not n.startswith('PreH')]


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


def check_source(text):
    code = strip_comments(text)
    bad = FORBIDDEN.findall(code)
    assert not bad, 'forbidden words in the witness proof: %s' % sorted(set(bad))
    assert re.search(r'Theorem\s+equivalent_pre_nonempty\s*:\s*equivalent_pre_satisfiable\s*\.', code), 'theorem statement missing'
