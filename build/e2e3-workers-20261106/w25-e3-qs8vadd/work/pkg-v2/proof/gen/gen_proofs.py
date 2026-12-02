#!/usr/bin/env python3
"""Deterministic per-VC proof generator for the QCP goal file of one unit.

usage: gen_proofs.py <kernel_goal.v> <stem> <namespace> <tactic-module> <outdir> <nchunks> <manual.py> [--dev]
Every field `proof_of_<stem>_<wit>` of `Module Type VC_Correct` gets one lemma in <outdir>/c<k>.v (round-robin over
nchunks modules, same header) and <outdir>/Final.v instantiates VC_Correct and prints the assumptions of every field.
The generated scripts are NOT trusted: Coq re-checks every lemma against the freshly generated goal file.
manual.py defines MANUAL = {wit_name: tactic_text}; every other VC gets the generic tactic of its category.
--dev wraps each script in `first [timeout 1500 (...) | idtac "VCFAIL name"; admit]` and ends with Admitted (not for the gate)."""
import importlib.util
import os
import re
import sys

HEADER = r'''Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import @LANES@.
Local Open Scope sac.
From @STRAT@ Require Import @STRAT@_strategy_goal.
From @STRAT@ Require Import @STRAT@_strategy_proof.
Require Import @NS@.@GOAL@.
'''


def load_manual(path):
    spec = importlib.util.spec_from_file_location("manual", path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m.MANUAL


def main():
    goal_path, stem, ns, strat, lanes, outdir, nchunks, manual_path = sys.argv[1:9]
    dev = '--dev' in sys.argv
    nchunks = int(nchunks)
    manual = load_manual(manual_path)
    goal = open(goal_path).read()
    vc = goal[goal.index('Module Type VC_Correct'):]
    fields = re.findall(r'^\s*Axiom proof_of_%s_(\S+) : (\S+)\.' % re.escape(stem), vc, re.M)
    body = {n: b for n, b in re.findall(r'^Definition %s_(\S+) :=(.*?)(?=^Definition |\Z)' % re.escape(stem), goal, re.S | re.M)}
    names = [n for n, _ in fields]
    unknown = sorted(set(manual) - set(names))
    assert not unknown, 'manual proofs for non-fields: %s' % unknown
    lems = []
    for n in names:
        g = '%s_%s' % (stem, n)
        if n in manual:
            tac = manual[n].replace('@G@', g)
        elif n.endswith('_pure'):
            tac = 'unfold %s; rvc.' % g
        elif n.startswith('partial_solve_wit') and (n + '_aux') in body:
            tac = 'unfold %s, %s_aux; intros _; rvc.' % (g, g)
        else:
            tac = 'unfold %s; rvc.' % g
        if dev:
            t = 'Lemma proof_of_%s : %s.\nProof.\n  first [ timeout 400 (\n%s\n; idtac "VCOK %s" ) | idtac "VCFAIL %s"; admit ].\nAdmitted.\n' % (g, g, tac.rstrip().rstrip('.'), n, n)
        else:
            t = 'Lemma proof_of_%s : %s.\nProof.\n%s.\nQed.\n' % (g, g, tac.rstrip().rstrip('.'))
        lems.append((n, t))
    os.makedirs(outdir, exist_ok=True)
    goalmod = os.path.basename(goal_path)[:-2]
    head = HEADER.replace('@GOAL@', goalmod).replace('@NS@', ns).replace('@STRAT@', strat).replace('@LANES@', lanes)
    owner, files = {}, []
    for k in range(nchunks):
        grp = lems[k::nchunks]
        if not grp:
            continue
        cname = 'c%03d' % k
        for n, _ in grp:
            owner[n] = cname
        with open(os.path.join(outdir, cname + '.v'), 'w') as f:
            f.write(head + '\n' + '\n'.join(t for _, t in grp))
        files.append(cname)
    t = ['Require Import %s.%s.' % (ns, goalmod)]
    t += ['Require %s.%s.' % (ns, c) for c in files]
    t.append('Require %s.%s_strategy_proof.' % (strat, strat))
    t.append('Module Checked : %s.%s.VC_Correct.' % (ns, goalmod))
    t.append('  Include %s.%s_strategy_proof.' % (strat, strat))
    for n, ty in fields:
        t.append('  Definition proof_of_%s_%s : %s := %s.%s.proof_of_%s_%s.' % (stem, n, ty, ns, owner[n], stem, n))
    t.append('End Checked.')
    for n, _ in fields:
        t.append('Print Assumptions Checked.proof_of_%s_%s.' % (stem, n))
    open(os.path.join(outdir, 'Final.v'), 'w').write('\n'.join(t) + '\n')
    print('witnesses', len(names), 'chunks', len(files), 'manual', len(manual))


if __name__ == '__main__':
    main()
