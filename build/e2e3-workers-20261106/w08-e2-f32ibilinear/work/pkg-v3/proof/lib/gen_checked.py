"""Deterministic assembly of the per-VLEN Coq proof modules of the RVV kernel unit.

chunk_text(pkg, ns, i)     header (everything before `Module Checked_`) + proof/coq/IbRvv/chunks/c<i>.body.v
final_text(pkg, ns, goal)  Module Checked_kernel : kernel_goal.VC_Correct, whose every obligation is `chunk_c<i>.proof_of_X`
Each of the proof_of_* obligations of the QCP goal file must be defined by exactly one chunk."""
from pathlib import Path
import re

STEM = 'kernel'


def chunk_files(pkg, unit='IbRvv'):
    return sorted(Path(pkg, 'proof/coq/%s/chunks' % unit).glob('c*.body.v'), key=lambda p: int(re.search(r'c(\d+)', p.name).group(1)))


def _header(pkg, ns, unit='IbRvv'):
    h = Path(pkg, 'proof/coq/%s/header.v.in' % unit).read_text()
    return h.replace('@NS@', ns).replace('@STEM@', STEM)


def chunk_text(pkg, ns, path, unit='IbRvv'):
    h = _header(pkg, ns, unit)
    return h[:h.index('Module Checked_')] + Path(path).read_text()


def final_text(pkg, ns, goal_text, unit='IbRvv'):
    obligations = re.findall(r'Axiom (proof_of_\w+) : (\w+)\.', goal_text)
    owner = {}
    for path in chunk_files(pkg, unit):
        idx = path.name.split('.')[0]
        for lem in re.findall(r'(?m)^Lemma (proof_of_\w+) :', path.read_text()):
            assert lem not in owner, 'obligation proved twice: ' + lem
            owner[lem] = idx
    names = [lem for lem, _ in obligations]
    assert sorted(owner) == sorted(names), 'chunks do not cover the obligations exactly: missing %s extra %s' % (
        sorted(set(names) - set(owner)), sorted(set(owner) - set(names)))
    h = _header(pkg, ns, unit)
    head = h[:h.index('Module Checked_')]
    imports = ''.join('From %s Require Import chunk_%s.\n' % (ns, i) for i in sorted(set(owner.values())))
    mod = h[h.index('Module Checked_'):]
    defs = ''.join('Definition %s := chunk_%s.%s.\n' % (lem, owner[lem], lem) for lem in names)
    return head + imports + mod + defs + 'End Checked_%s.\n' % STEM
