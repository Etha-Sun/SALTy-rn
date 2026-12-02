#!/usr/bin/env python3
"""Deterministic per-witness proof-script generator for the QCP goal file of the f32-qs8-vcvt NEON unit (X-C form).

usage: genneon.py <kernel_goal.v> <stem> <namespace> <outdir> [chunk=2]
Writes <outdir>/c000.v ... (header + tactic prelude + `Lemma proof_of_<stem>_<wit>` for up to <chunk> witnesses) and
<outdir>/Final.v (`Module Checked : <ns>.kernel_goal.VC_Correct` + Print Assumptions of every field and strategy).
The scripts are NOT trusted: Coq re-checks every lemma against the freshly generated goal file.
Witness class -> tactic: generic classes below; the 9 composite witnesses (entail_wit_1/2/4/5, return_wit_1..8) use the hand-written
scripts in proof/lib/neon_manual/ and gen_rw.py."""
import os, re, sys

LIB = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, LIB)
import gen_rw  # noqa: E402

GEN = 'try lanes_range; ksh. all: usp. all: try (rewrite Z.mul_0_l, Z.add_0_r; entailer!). all: try apply UIntArray.full_to_undef_full. all: try apply IntArray.full_to_undef_full. all: try splitin. all: try (entailer!; try ksh; try addr_eq; try addr_land; try entailer!).'
ABS = {'partial_solve_wit_%d' % i for i in list(range(69, 82)) + [127]}
RW = {1: (1, 1, 1), 2: (0, 1, 1), 3: (1, 0, 1), 4: (0, 0, 1), 5: (1, 1, 0), 6: (0, 1, 0), 7: (1, 0, 0)}
MANUAL = {'entail_wit_1', 'entail_wit_2', 'entail_wit_4', 'entail_wit_5'} | {'return_wit_%d' % i for i in range(1, 9)}
IMPORTS = '\nRequire Import CvtLanes.RvvLists CvtLanes.Chain CvtLanes.NeonChain CvtLanes.ArrayFacts CvtLanes.NeonBridge CvtLanes.NeonTail CvtLanes.NeonArrays.\nRequire Import @NS@.kernel_goal.\n'


def read(p):
    with open(p) as f:
        return f.read()


def witnesses(goal, stem):
    defs = re.findall(r'^Definition %s_(\S+) :=(.*?)(?=^Definition |\Z)' % re.escape(stem), goal, re.S | re.M)
    return [n for n, _ in defs], dict(defs)


def manual(n):
    if n in ('return_wit_%d' % i for i in RW):
        return gen_rw.gen(*RW[int(n.rsplit('_', 1)[1])]).strip()
    return read(os.path.join(LIB, 'neon_manual', n + '.txt')).strip()


def tac(n, stem, defs):
    b = defs[n]
    disj = '\\/' in b
    if n in MANUAL:
        return manual(n)
    if n.startswith('safety_wit_'):
        return 'intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia); try lanes_range; ksh.'
    if n in ABS:
        if n == 'partial_solve_wit_81':
            return 'intros _; unfold %s_%s_aux; intros. stripP. all: try pureP. abs_lists. f2u. entailer!; try ksh.' % (stem, n)
        if 'UndefStructPred' in b:
            return 'intros. stripP. all: try pureP. abs_lists. f2u. usp. all: try (entailer!; try ksh).'
        return 'intros. stripP. all: try pureP. abs_lists. f2u. entailer!; try ksh.'
    if n == 'entail_wit_3':
        return 'intros; Exists k; entailer!; ' + GEN
    if n.endswith('_pure'):
        return ('right; ' if disj else '') + 'intros; entailer!; ' + GEN
    if n + '_aux' in defs:
        return 'intros _; unfold %s_%s_aux; intros; entailer!; %s' % (stem, n, GEN)
    return ('right; ' if disj else '') + 'intros; entailer!; ' + GEN


def main():
    goal_path, stem, ns, outdir = sys.argv[1:5]
    chunk = int(sys.argv[5]) if len(sys.argv) > 5 else 2
    goal = read(goal_path)
    names, defs = witnesses(goal, stem)
    fields = re.findall(r'^\s*Axiom (proof_of_\S+) : (\S+)\.', goal[goal.index('Module Type VC_Correct'):], re.M)
    fieldw = [f[len('proof_of_' + stem + '_'):] for f, _ in fields if f.startswith('proof_of_' + stem + '_')]
    lems = []
    for w in fieldw:
        lems.append((w, 'Lemma proof_of_%s_%s : %s_%s.\nProof.\n  unfold %s_%s; %s\nQed.\n' % (stem, w, stem, w, stem, w, tac(w, stem, defs))))
    os.makedirs(outdir, exist_ok=True)
    head = read(os.path.join(LIB, 'neon_header.v')) + IMPORTS.replace('@NS@', ns) + read(os.path.join(LIB, 'neon_pre.v')) + '\n'
    owner, files = {}, []
    order = sorted(lems, key=lambda x: x[0])
    for c in range(0, len(order), chunk):
        name = 'c%03d' % (c // chunk)
        group = order[c:c + chunk]
        for w, _ in group:
            owner['proof_of_%s_%s' % (stem, w)] = name
        with open(os.path.join(outdir, name + '.v'), 'w') as f:
            f.write(head + '\n'.join(t for _, t in group))
        files.append(name + '.v')
    sg = os.path.join(os.path.dirname(os.path.abspath(goal_path)), 'cvt_neon_strategy_goal.v')
    strat = sorted(set(re.findall(r'cvt_neon_strategy(\d+)_correctness', read(sg))), key=int)
    allf = [n for n, _ in fields]
    missing = [n for n in allf if n not in owner]
    assert not missing, 'VC_Correct fields without a generated proof: %s' % missing[:5]
    extra = sorted(set(owner) - set(allf))
    assert not extra, 'generated proofs for non-fields: %s' % extra[:5]
    t = ['Require Import %s.kernel_goal.' % ns]
    t += ['Require %s.%s.' % (ns, f[:-2]) for f in files]
    t.append('Require CvtNeon.cvt_neon_strategy_proof.')
    t.append('Module Checked : %s.kernel_goal.VC_Correct.' % ns)
    t.append('  Include CvtNeon.cvt_neon_strategy_proof.')
    for n, ty in fields:
        t.append('  Definition %s : %s := %s.%s.%s.' % (n, ty, ns, owner[n], n))
    t.append('End Checked.')
    for n in allf:
        t.append('Print Assumptions Checked.%s.' % n)
    t += ['Print Assumptions Checked.cvt_neon_strategy%s_correctness.' % i for i in strat]
    with open(os.path.join(outdir, 'Final.v'), 'w') as f:
        f.write('\n'.join(t) + '\n')
    print('witnesses', len(fields), 'chunks', len(files))


if __name__ == '__main__':
    main()
