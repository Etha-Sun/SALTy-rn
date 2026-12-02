#!/usr/bin/env python3
"""Per-obligation prover and final assembly of one QCP unit.

usage: vcprove.py <unit dir> <qcp logic path> <layout logic path> <libroot> <tactics file> --jobs N --timeout S

  <unit dir>/qcp/unit_goal.v   produced by `qcp` in this run
  <libroot>                    compiled Coq libraries of this run: rvv x86 spec vmc strat (one directory per logic path)

Every obligation `proof_of_X` of `Module Type VC_Correct` (and the strategy obligations it includes) is proved in its own Coq
file with the tactic block selected from the tactics file; then `Module Checked : VC_Correct` is assembled from the proved
lemmas (Coq checks that the module has exactly the type of VC_Correct) and `Print Assumptions` is run on every field.
Writes <unit dir>/proofs/status.json.  Exit code 0 iff every obligation is proved and every assumption is in the allowlist.
"""
import argparse
import json
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from macros import expand  # noqa: E402

ap = argparse.ArgumentParser()
ap.add_argument('unit')
ap.add_argument('ns')
ap.add_argument('layout')
ap.add_argument('libroot')
ap.add_argument('tactics')
ap.add_argument('allowlist')
ap.add_argument('--jobs', type=int, required=True)
ap.add_argument('--timeout', type=int, default=7200)
a = ap.parse_args()
U = Path(a.unit).resolve()
Q = U / 'qcp'
OUT = U / 'proofs'
OUT.mkdir(exist_ok=True)
LIB = Path(a.libroot).resolve()
FLAGS = json.loads(Path(os.environ['QCP_COQ_FLAGS']).read_text())['flags']
X86 = 'X86' in a.ns or 'Spec' in a.ns
libflags = ['-Q', str(LIB / 'rvv'), 'VektoRvv', '-Q', str(LIB / 'x86'), 'X86Lib', '-Q', str(LIB / 'spec'), 'VektoSpec',
            '-Q', str(LIB / 'vmc'), 'Vmc', '-Q', str(LIB / 'strat'), 'VmcStrat', '-Q', str(U / 'layout'), a.layout, '-Q', str(Q), a.ns,
            '-Q', str(OUT), 'VmcVC']


def coqc(path, timeout, cwd=None):
    cmd = ['timeout', str(timeout), 'prlimit', '--as=34359738368', '--', 'coqc'] + FLAGS[2:] + libflags + [str(path)]
    t = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True, cwd=cwd or OUT)
    return p.returncode, p.stdout + p.stderr, time.time() - t


allow = set()
for line in Path(a.allowlist).read_text().splitlines():
    line = line.split('#')[0].strip()
    if line:
        allow.add(line.split()[0])

status = dict(unit=str(U), ns=a.ns, jobs=a.jobs, vcs=[], passed=False)


def save():
    (OUT / 'status.json').write_text(json.dumps(status, indent=1) + '\n')


rc, log, sec = coqc(Q / 'unit_goal.v', 3600, cwd=Q)
(OUT / 'goal.log').write_text(log)
status['goal_compile'] = dict(rc=rc, seconds=sec)
if rc:
    save()
    sys.exit('goal does not compile: ' + log[-1500:])
goal = (Q / 'unit_goal.v').read_text()
stub = (Q / 'unit_proof_auto.v').read_text()
preamble = stub[:stub.index('Lemma ')]
extra_imports = ('Require Import Vmc.VmcSpec Vmc.VmcMem Vmc.VmcLists Vmc.VmcTac Vmc.VmcStep Vmc.VmcExtra.\n' +
                 ('Require Import Vmc.VmcX86 Vmc.VmcStepG Vmc.VmcStepX Vmc.VmcObs.\n' if X86 else '') + 'Require Import Vmc.VmcLane.\n')
names = re.findall(r'^Axiom proof_of_(\w+)\s*:', goal, re.M)
tm = re.search(r'Module Type VC_Correct\.(.*?)End VC_Correct\.', goal, re.S)
assert tm and names, 'no VC_Correct module type in the goal file'
status['vc_count'] = len(names)
tactics = {}
cur = None
for line in Path(a.tactics).read_text().splitlines():
    m = re.match(r'^@@ (.*)$', line)
    if m:
        cur = m.group(1).strip()
        tactics[cur] = []
    elif cur is not None:
        tactics[cur].append(line)
tactics = {k: '\n'.join(v) for k, v in tactics.items()}
KERNEL = re.compile(r'^(xnn_f32_vmulcaddc_minmax_ukernel_c4__\w+?_2x|doz)_')


def tactic_for(name):
    short = KERNEL.sub(lambda m: (('X_' if 'sse' in m.group(1) else 'K_') if m.group(1) != 'doz' else 'doz_'), name, count=1)
    for pat, body in tactics.items():
        if re.fullmatch(pat, short):
            return body
    return tactics['default']


def one(item):
    i, name = item
    path = OUT / ('VC%03d.v' % i)
    setup = 'unfold %s; ' % name
    if re.search(r'_partial_solve_wit_\d+$', name) and ('Definition %s_aux' % name) in goal:
        setup += 'intro Hpure; unfold %s_aux; ' % name
    body = expand(tactic_for(name))
    assert 'admit' not in body.lower().replace('admit_', ''), name
    path.write_text(preamble + extra_imports + '\nLemma proof_of_%s : %s.\nProof.\n  %s\n%s\nQed.\n' % (name, name, setup, body))
    rc, log, sec = coqc(path, a.timeout)
    (OUT / ('VC%03d.log' % i)).write_text(log)
    return i, name, rc, sec


with ThreadPoolExecutor(max_workers=a.jobs) as ex:
    for i, name, rc, sec in ex.map(one, list(enumerate(names))):
        status['vcs'].append(dict(index=i, name=name, rc=rc, seconds=round(sec, 1)))
        print('%-4s %6.1fs %s' % ('OK' if rc == 0 else 'FAIL', sec, name), flush=True)
status['proved'] = sum(1 for v in status['vcs'] if v['rc'] == 0)
save()
if status['proved'] != len(names):
    sys.exit('%d of %d obligations failed' % (len(names) - status['proved'], len(names)))

# ---- Module Checked : VC_Correct (strategy obligations come from the strategy proof file)
body = tm.group(1)
strat_fields = []
for inc in re.findall(r'(?m)^\s*Include\s+(\w+)\s*\.', body):
    sg = (LIB / 'strat' / 'vmc_strategy_goal.v').read_text()
    mt = re.search(r'Module Type %s\.(.*?)End %s\.' % (inc, inc), sg, re.S)
    assert mt, inc
    strat_fields += re.findall(r'(?m)^\s*Axiom\s+(\w+)\s*:', mt.group(1))
lines = ['Require Import Coq.ZArith.ZArith.',
         'From %s Require Import unit_goal.' % a.ns,
         'From VmcStrat Require Import vmc_strategy_goal vmc_strategy_proof.',
         'Require Import ' + ' '.join('VmcVC.VC%03d' % i for i in range(len(names))) + '.',
         'Module Checked : VC_Correct.']
lines += ['  Definition %s := vmc_strategy_proof.%s.' % (f, f) for f in strat_fields]
lines += ['  Definition proof_of_%s := VC%03d.proof_of_%s.' % (n, i, n) for i, n in enumerate(names)]
lines += ['End Checked.', '']
fields = strat_fields + ['proof_of_' + n for n in names]
lines += ['Redirect "pa_%d" Print Assumptions Checked.%s.' % (k, f) for k, f in enumerate(fields)]
(OUT / 'Final.v').write_text('\n'.join(lines) + '\n')
rc, log, sec = coqc(OUT / 'Final.v', a.timeout)
(OUT / 'Final.log').write_text(log)
status['final'] = dict(rc=rc, seconds=sec, fields=len(fields), strategy_fields=strat_fields)
if rc:
    save()
    sys.exit('Module Checked : VC_Correct failed: ' + log[-1500:])
axioms = {}
for k, f in enumerate(fields):
    txt = (OUT / ('pa_%d.out' % k)).read_text()
    if 'Closed under the global context' in txt:
        continue
    for m in re.finditer(r'^([A-Za-z_][\w.\']*)\s*:', txt, re.M):
        if m.group(1) != 'Axioms':          # the header line of Print Assumptions
            axioms.setdefault(m.group(1), []).append(f)
bad = sorted(n for n in axioms if n not in allow)
status['assumptions'] = {n: len(v) for n, v in axioms.items()}
status['assumptions_outside_allowlist'] = bad
status['passed'] = not bad
save()
if bad:
    sys.exit('assumptions outside the allowlist: %s' % bad)
print('unit passed: %d obligations + %d strategy fields' % (len(names), len(strat_fields)))
