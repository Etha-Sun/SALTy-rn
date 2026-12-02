"""Deterministic generator of proof/bridge/<ns>/bridge_checked.v: the proofs of the QCP obligations of the bridge unit
(bridge.c = kernel contracts + comparator, plus spec.c::equivalent)."""
import re

HEADER = '''From Coq Require Import ZArith Lia List.
From VekLib Require Import Vspec.
From @NS@ Require Import bridge_goal.
From VektoSpec Require Import Observation.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Module CheckedBridge : bridge_goal.VC_Correct.
'''


def goal_names(goal):
    mt = goal[goal.index('Module Type VC_Correct.'):]
    return re.findall(r'Axiom proof_of_(\w+) :', mt)


def block(goal, name):
    m = re.search(r'Definition %s :=\s*\n(.*?)(?=\nDefinition |\nModule Type )' % re.escape(name), goal, re.S)
    return m.group(1) if m else ''


def proof(k, goal, n):
    rel = 'try (unfold outputs_related; reflexivity)'
    if '_safety_wit_' in n:
        return 'unfold %s; intros; entailer!.' % n
    if n.startswith('compare_outputs'):
        return ('unfold %s; first [ (right; intros; unfold outputs_related in *; exfalso; lia)'
                ' | (left; intros; unfold returned_one, outputs_related in *; entailer!) ].' % n)
    if n.startswith('equivalent_return_wit_'):
        ex = ' '.join('(r%s_values %s n_pre A)' % (op, init) for op, init in
                      ([('max', 'Imax'), ('max', 'Imax'), ('min', 'Imin'), ('min', 'Imin')] if k.two else
                       [(k.ops[0], 'Init')] * 2))
        return ('unfold %s; left; intros; unfold returned_one in *; subst.\n  Exists %s.\n  entailer!; %s.' % (n, ex, rel))
    if n.endswith('_pure'):
        left = 'left; ' if block(goal, n).startswith('(\nforall') else ''
        return 'unfold %s; %sintros; entailer!; %s.' % (n, left, rel)
    assert '_partial_solve_wit_' in n, n
    return 'unfold %s, %s_aux; intro _H; intros; entailer!; %s.' % (n, n, rel)


def checked(k, ns, goal=None):
    if goal is None:
        with open('bridge_goal.v') as f:
            goal = f.read()
    out = [HEADER.replace('@NS@', ns)]
    for n in goal_names(goal):
        out.append('Lemma proof_of_%s : %s.\nProof. %s Qed.\n' % (n, n, proof(k, goal, n)))
    out.append('End CheckedBridge.\n')
    return ''.join(out)
