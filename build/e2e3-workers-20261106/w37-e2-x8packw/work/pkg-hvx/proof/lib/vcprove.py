#!/usr/bin/env python3
"""Prover and final assembly of one QCP unit of the x8-packw package.

usage: vcprove.py <unit dir> <kind hvx|x86|spec> <vlen> <qcp logic path> <libroot> <hand tactics dir> <allowlist> --jobs N --timeout S

  <unit dir>/qcp/unit_goal.v   produced by `qcp` in this run
  <libroot>                    compiled Coq libraries of this run (one directory per logic path: lib pw common x86 rx86 xtp spec regs)
  <hand tactics dir>           proof/tactics/: vc_hand_hvx.py (HVX), vc_hand_x86.py (x86), vc_hand_spec.py (spec unit)

Every obligation `proof_of_X` of `Module Type VC_Correct` is proved by the tactic text for X (a hand proof, or the generic tactic of the
kind, see below); the lemmas are distributed over `--shards` files that are compiled in parallel; `Module Checked : VC_Correct` is
assembled from the proved lemmas (Coq checks that the module has exactly the type of VC_Correct; the strategy obligations of the x86
unit come from the compiled strategy proof) and `Print Assumptions` is run on every field.  Writes <unit dir>/proofs/status.json.
Exit code 0 iff every obligation is proved and every assumption is in the allowlist.  No obligation is admitted: the text of the
generated files is scanned for Admitted / admit / Axiom / Parameter / Abort before they are compiled.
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

ap = argparse.ArgumentParser()
ap.add_argument('unit')
ap.add_argument('kind', choices=('hvx', 'x86', 'spec'))
ap.add_argument('vlen', type=int)
ap.add_argument('ns')
ap.add_argument('libroot')
ap.add_argument('tactics')
ap.add_argument('allowlist')
ap.add_argument('--jobs', type=int, required=True)
ap.add_argument('--timeout', type=int, default=7200)
ap.add_argument('--shards', type=int, default=0)
a = ap.parse_args()
U = Path(a.unit).resolve()
Q = U / 'qcp'
OUT = U / 'proofs'
OUT.mkdir(exist_ok=True)
LIB = Path(a.libroot).resolve()
TAC = Path(a.tactics).resolve()
sys.path.insert(0, str(TAC))
FLAGS = json.loads(Path(os.environ['QCP_COQ_FLAGS']).read_text())['flags'][2:]
libflags = ['-Q', str(LIB / 'lib'), 'VektoRvv', '-Q', str(LIB / 'pw'), 'PackwRef', '-Q', str(LIB / 'common'), 'CommonLib',
            '-Q', str(LIB / 'x86'), 'X86Lib', '-Q', str(LIB / 'spec'), 'VektoSpec', '-Q', str(LIB / 'xtp'), 'XtP', '-Q', str(LIB / 'hvxlib'), 'HvxLib']
if a.kind == 'x86':
    libflags += ['-Q', str(LIB / 'regsx86'), 'PackwRegsX86']
libflags += ['-Q', str(Q), a.ns, '-Q', str(OUT), 'VcProof']
FORBIDDEN = re.compile(r'\b(Admitted|admit|Abort|Axiom|Parameter|Hypothesis|Variable)\b')

if a.kind == 'hvx':
    import vc_hand_hvx as H
    PREFIXES = ['xnn_x8c8_pack_k__hvx_', 'xnn_x8c8_copy_bias__hvx_', 'xnn_x8c8_zero_bias__hvx_', 'xnn_x8_packw_gemm_goi_ukernel_x8c8__hvx_']
    EXTRA = '''Require Import CommonLib.CommonLib.
Require Import CommonLib.CommonLibV170.
Require Import VektoRvv.RvvModel.
Require Import VektoRvv.RvvArray.
Require Import HvxLib.HvxModel.
Require Import HvxLib.HvxMem.
Require Import HvxLib.HvxExt.
Require Import HvxLib.HvxStructModel.
Require Import PackwRef.PackwRef.
Require Import PackwRef.PackwK.
Require Import PackwRef.PackwLemmas.
Require Import PackwRef.PackwTile.
Require Import PackwRef.PackwBlock.
Require Import PackwRef.PackwKern.
Require Import PackwRef.PackwTac.
Require Import PackwRef.PackwHvxB.
Require Import PackwRef.PackwHvxK.
Require Import PackwRef.PackwHvxK2.
Require Import PackwRef.PackwHvxK3.
Require Import PackwRef.PackwHvxK4.
Require Import PackwRef.PackwHvxK5.
Require Import PackwRef.PackwHvxK6.
Require Import PackwRef.PackwHvxK7.
Require Import PackwRef.PackwHvxK8.
Require Import PackwRef.PackwHvxK9.
Require Import PackwRef.PackwHvxK10.
Require Import PackwRef.PackwHvxBias.
Require Import PackwRef.PackwHvxK11.
Require Import PackwRef.PackwHvxT.
Local Open Scope sac.
'''
    GENERIC = 'vc5h'
elif a.kind == 'x86':
    import vc_hand_x86 as H
    PREFIXES = ['xnn_x8_packw_gemm_goi_ukernel_x8c8__avx2_']
    EXTRA = '''Require Import X86Lib.X86Base.
Require Import X86Lib.X86Lib.
Require Import CommonLib.CommonLib.
Require Import CommonLib.CommonLibV170.
Require Import CommonLib.CommonLibV171.
Require Import VektoRvv.RvvModel.
Require Import VektoRvv.RvvArray.
Require Import PackwRef.PackwRef.
Require Import PackwRef.PackwK.
Require Import PackwRef.PackwX86.
Require Import PackwRef.PackwLemmas.
Require Import PackwRef.PackwTile.
Require Import PackwRef.PackwBlock.
Require Import PackwRef.PackwKern.
Require Import PackwRef.PackwTac.
Require Import PackwRef.PackwX86Net.
Require Import PackwRef.PackwX86K.
Require Import PackwRef.PackwX86S.
Require Import PackwRef.PackwX86L.
Require Import PackwRef.PackwX86U.
Require Import PackwRegsX86.Regs.
Require Import PackwRef.PackwX86T.
Local Open Scope sac.
'''
    PPREP = ' '.join(l.strip() for l in """
  fixsz; kbound; quot2div; bndf;
  try (assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia));
  try (assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia));
  try (pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4);
  try (pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4);
""".splitlines()) + ' ' + ' '.join('try (assert (Zm%d : 0 <= zmin %d (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ]));' % (k, k)
                                    for k in range(1, 8))
    GENERIC = 'vc5; try (solve [ ' + PPREP + ' lia ])'
else:
    import vc_hand_spec as H
    PREFIXES = ['equivalent_']
    EXTRA = '''Require Import PackwRef.PackwRef.
Require Import PackwRef.PackwK.
Require Import PackwRef.PackwLemmas.
Require Import PackwRef.PackwTac.
Require Import VektoSpec.observation.
Local Open Scope sac.
'''
    GENERIC = 'intros; pre_process; fixsz; try entailer!; try lia'
HAND = H.HAND

HDR = '''Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From %s Require Import unit_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
''' % a.ns + EXTRA + '\n'


def coqc(path, timeout, cwd=None):
    cmd = ['timeout', str(timeout), 'prlimit', '--as=34359738368', '--', 'coqc'] + FLAGS + libflags + [str(path)]
    t = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True, cwd=cwd or OUT)
    return p.returncode, p.stdout + p.stderr, time.time() - t


allow = set()
for line in Path(a.allowlist).read_text().splitlines():
    line = line.split('#')[0].strip()
    if line:
        allow.add(line.split()[0])
status = dict(unit=str(U), kind=a.kind, vlen=a.vlen, ns=a.ns, jobs=a.jobs, passed=False, hand=0, generic=0)


def save():
    (OUT / 'status.json').write_text(json.dumps(status, indent=1) + '\n')


rc, log, sec = coqc(Q / 'unit_goal.v', 3600, cwd=Q)
(OUT / 'goal.log').write_text(log)
status['goal_compile'] = dict(rc=rc, seconds=round(sec, 1))
if rc:
    save()
    sys.exit('goal does not compile: ' + log[-1500:])
goal = (Q / 'unit_goal.v').read_text()
names = re.findall(r'^Axiom proof_of_(\w+)\s*:', goal, re.M)
tm = re.search(r'Module Type VC_Correct\.(.*?)End VC_Correct\.', goal, re.S)
assert tm and names, 'no VC_Correct module type in the goal file'
status['vc_count'] = len(names)


def key(n):
    for p in PREFIXES:
        if n.startswith(p):
            if a.kind == 'hvx':
                return ('K_' if 'pack_k' in p else 'CB_' if 'copy_bias' in p else 'ZB_' if 'zero_bias' in p else '') + n[len(p):]
            return n[len(p):]
    if a.kind in ('x86', 'hvx') and n.startswith('safe_load_u64_'):
        return 'safe_' + n[len('safe_load_u64_'):]
    return n


def setup(n):
    if re.search(r'partial_solve_wit_\d+$', n) and ('Definition %s_aux' % n) in goal:
        return 'unfold %s. intros Hpure. unfold %s_aux.' % (n, n)
    return 'unfold %s.' % n


def lemma(n):
    k = key(n)
    if k in HAND:
        status['hand'] += 1
        t = HAND[k].replace('@NAME@', n).replace('@N@', str(a.vlen // 8))
        return 'Lemma proof_of_%s : %s.\nProof.%s\nQed.\n' % (n, n, t)
    status['generic'] += 1
    return 'Lemma proof_of_%s : %s.\nProof. %s %s.\nQed.\n' % (n, n, setup(n), GENERIC)


shards = a.shards or max(1, min(a.jobs * 3, (len(names) + 5) // 6))
bodies = [[] for _ in range(shards)]
for i, n in enumerate(names):
    bodies[i % shards].append(lemma(n))
files = []
for s, b in enumerate(bodies):
    text = HDR + '\n'.join(b)
    assert not FORBIDDEN.search(re.sub(r'\(\*.*?\*\)', '', text, flags=re.S)), 'forbidden keyword in generated proof text (shard %d)' % s
    p = OUT / ('Sh%03d.v' % s)
    p.write_text(text)
    files.append(p)


def one(p):
    rc, log, sec = coqc(p, a.timeout)
    (OUT / (p.stem + '.log')).write_text(log)
    return p, rc, sec


status['shards'] = []
with ThreadPoolExecutor(max_workers=a.jobs) as ex:
    for p, rc, sec in ex.map(one, files):
        status['shards'].append(dict(file=p.name, rc=rc, seconds=round(sec, 1)))
        print('%-4s %7.1fs %s' % ('OK' if rc == 0 else 'FAIL', sec, p.name), flush=True)
bad = [s for s in status['shards'] if s['rc']]
save()
if bad:
    sys.exit('%d of %d proof files failed: %s' % (len(bad), len(files), [b['file'] for b in bad][:5]))

# ---- Module Checked : VC_Correct (strategy obligations of the x86 unit come from the strategy proof)
body = tm.group(1)
strat_fields = []
for inc in re.findall(r'(?m)^\s*Include\s+(\w+)\s*\.', body):
    sg = (LIB / 'xtp' / 'xt_x86_strategy_goal.v').read_text()
    mt = re.search(r'Module Type %s\.(.*?)End %s\.' % (inc, inc), sg, re.S)
    assert mt, inc
    strat_fields += re.findall(r'(?m)^\s*Axiom\s+(\w+)\s*:', mt.group(1))
where = {}
for s, b in enumerate(bodies):
    for n in re.findall(r'Lemma proof_of_(\w+)', '\n'.join(b)):
        where[n] = 'Sh%03d' % s
lines = ['Require Import Coq.ZArith.ZArith.',
         'From %s Require Import unit_goal.' % a.ns]
if strat_fields:
    lines += ['From XtP Require Import xt_x86_strategy_goal xt_x86_strategy_proof.']
lines += ['Require Import ' + ' '.join('VcProof.' + 'Sh%03d' % s for s in range(shards)) + '.', 'Module Checked : VC_Correct.']
lines += ['  Definition %s := xt_x86_strategy_proof.%s.' % (f, f) for f in strat_fields]
lines += ['  Definition proof_of_%s := %s.proof_of_%s.' % (n, where[n], n) for n in names]
lines += ['End Checked.', '']
fields = strat_fields + ['proof_of_' + n for n in names]
lines += ['Redirect "pa_%d" Print Assumptions Checked.%s.' % (k, f) for k, f in enumerate(fields)]
(OUT / 'Final.v').write_text('\n'.join(lines) + '\n')
rc, log, sec = coqc(OUT / 'Final.v', a.timeout)
(OUT / 'Final.log').write_text(log)
status['final'] = dict(rc=rc, seconds=round(sec, 1), fields=len(fields), strategy_fields=strat_fields)
if rc:
    save()
    sys.exit('Module Checked : VC_Correct failed: ' + log[-1500:])
axioms = {}
for k, f in enumerate(fields):
    txt = (OUT / ('pa_%d.out' % k)).read_text()
    if 'Closed under the global context' in txt:
        continue
    for m in re.finditer(r'^([A-Za-z_][\w.\']*)\s*:', txt, re.M):
        if m.group(1) != 'Axioms':
            axioms.setdefault(m.group(1), []).append(f)
badax = sorted(n for n in axioms if n not in allow)
status['assumptions'] = {n: len(v) for n, v in axioms.items()}
status['assumptions_outside_allowlist'] = badax
status['passed'] = not badax
save()
if badax:
    sys.exit('assumptions outside the allowlist: %s' % badax)
print('unit passed: %d obligations + %d strategy fields (hand %d, generic %d)' % (len(names), len(strat_fields), status['hand'], status['generic']))
