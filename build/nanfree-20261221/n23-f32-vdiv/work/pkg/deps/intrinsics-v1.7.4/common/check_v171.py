#!/usr/bin/env python3
"""Gate of the v1.7.1 addition to the common helper library: qcp_conv_u64_s64.  It does not replace common/check.py or common/check_v170.py (both are
run unchanged); it checks only what v1.7.1 adds and that every v1.7.0 common file is untouched.
  python3 common/check_v171.py --jobs 32 --run-dir <EMPTY dir> [--repo-root <repo>]
Gates: pins of the v1.7.0 files | Coq compile (CommonLib, CommonLibV170, FloorModel, CommonLibV171) | hygiene | QCP front end + a call witness (symbolic
execution of a unit that calls the provider, generated goal compiles) | differential test (the original conversion compiled by gcc and clang for x86-64 at
-O0/-O2 and by clang for riscv64, aarch64, hexagon, executed under qemu; all outputs identical; every one checked by vm_compute against conv_u64_s64) |
negative control | lemma check | Print Assumptions.  Exit code 0 iff every gate passes; status.json records the full command line."""
import argparse, glob, hashlib, json, re, shutil, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('--jobs', type=int, required=True)
ap.add_argument('--run-dir', type=Path, required=True)
ap.add_argument('--repo-root', type=Path)
a = ap.parse_args()
if a.jobs != 32:
    ap.error('configured worker count must be 32')
repo = a.repo_root or next((p for p in HERE.parents if (p / '.local/qcp/runtime/coq-flags.json').is_file()), None)
if repo is None:
    ap.error('pass --repo-root for a relocated library')
repo = repo.resolve()
run = a.run_dir.resolve()
if run.exists() and any(run.iterdir()):
    ap.error('--run-dir must be empty')
run.mkdir(parents=True, exist_ok=True)
logs = run / 'logs'
logs.mkdir()
state = dict(argv=[sys.executable] + sys.argv, jobs=a.jobs, start=time.time(), gates={}, commands=[], rc=1, scope='common v1.7.1 addition: qcp_conv_u64_s64')
ENV = str(repo / '.local/qcp/env-exec.sh')
FLAGS = json.loads((repo / '.local/qcp/runtime/coq-flags.json').read_text())['flags']


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def record():
    (run / 'status.json').write_text(json.dumps(state, indent=2) + '\n')


def gate(name, ok, detail=None):
    state['gates'][name] = dict(ok=bool(ok), detail=detail)
    record()
    print(('PASS ' if ok else 'FAIL ') + name, flush=True)
    if not ok:
        raise RuntimeError(name + ' ' + str(detail)[:300])


def call(cmd, name, cwd=None, timeout=900):
    cmd = [str(s) for s in cmd]
    state['commands'].append(dict(argv=cmd, log=str(logs / (name + '.log'))))
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, cwd=cwd or run)
    (logs / (name + '.log')).write_text(p.stdout + p.stderr)
    return p


try:
    led = json.loads((HERE / 'ledger-v171.json').read_text())
    for f, h in led['unchanged_v170_sources'].items():
        gate('pin unchanged v1.7.0 source ' + f, sha(HERE / f) == h)
    state['sources'] = {f: sha(HERE / f) for f in ('CommonLibV171.v', 'common_contracts_v171.h', 'gen_common_v171.py', 'check_v171.py')}
    lib = run / 'lib'
    lib.mkdir()
    for f in ('CommonLib.v', 'CommonLibV170.v', 'CommonLibV171.v', 'FloorModel.v', 'common_contracts.h', 'common_contracts_v170.h', 'common_contracts_v171.h'):
        shutil.copy(HERE / f, lib)

    def coq(path, name, cwd=None, qs=None):
        return call(['prlimit', '--as=34359738368', ENV] + FLAGS + (qs or ['-Q', lib, 'CommonLib']) + [path], name, cwd=cwd or lib)
    for f in ('CommonLib.v', 'CommonLibV170.v', 'FloorModel.v', 'CommonLibV171.v'):
        gate('compile ' + f, coq(lib / f, f).returncode == 0)
    txt = re.sub(r'\(\*.*?\*\)', '', (HERE / 'CommonLibV171.v').read_text(), flags=re.S)
    gate('source hygiene CommonLibV171.v', not re.search(r'\b(Admitted|Axiom|Parameter|admit|addr_of_arrow_field_inv|timeout)\b', txt))
    # ---- QCP front end + call witness
    d = run / 'wit'
    (d / 'strat').mkdir(parents=True)
    (d / 'strat/t.strategies').write_text('')
    src = d / 'wit.c'
    src.write_text('#include "common_contracts_v171.h"\nlong long wit_conv(unsigned long long k)\n/*@ Require emp\n    Ensure __return == conv_u64_s64(k@pre) && emp */\n'
                   '{\n  long long t;\n  t = qcp_conv_u64_s64(k);\n  return t;\n}\n')
    p = call(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I', lib, src, '-o', d / 'wit_pp.c'], 'pp_wit')
    p2 = call([ENV, 'qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info', '--input-file=' + str(d / 'wit_pp.c'),
               '--coq-output-dir=' + str(d / 'out'), '--coq-logic-path=Tst', '-slp', d / 'strat', 't'], 'qcp_wit', cwd=d)
    goals = glob.glob(str(d / 'out/*_goal.v'))
    gate('QCP front end + call witnesses (symbolic execution)', p.returncode == 0 and p2.returncode == 0 and
         'Successfully finished symbolic execution' in (logs / 'qcp_wit.log').read_text() and bool(goals), (logs / 'qcp_wit.log').read_text()[-300:])
    p3 = call(['prlimit', '--as=34359738368', ENV] + FLAGS + ['-Q', lib, 'CommonLib', '-Q', d / 'out', 'Tst', goals[0]], 'goal_wit', cwd=d)
    gate('generated goal compiles', p3.returncode == 0)
    # ---- differential test
    dd = run / 'diff'
    p = call([sys.executable, HERE / 'gen_common_v171.py', dd, repo], 'diff_gen', timeout=1800)
    summ = json.loads((dd / 'diff_summary.json').read_text()) if (dd / 'diff_summary.json').exists() else {}
    state['difftest'] = summ
    gate('differential harness: conversion built by gcc/clang x86-64 -O0/-O2 and executed under qemu riscv64/aarch64/hexagon; all outputs identical',
         p.returncode == 0 and not summ.get('builds_differing_from_gcc_O0', ['x']), p.stdout[-200:])
    shutil.copy(lib / 'CommonLibV171.vo', dd)
    shutil.copy(lib / 'CommonLib.vo', dd)
    gate('Coq vm_compute: every observed result equals conv_u64_s64', coq(dd / 'DiffCommonV171.v', 'diff_coq', cwd=dd, qs=['-Q', dd, 'CommonLib']).returncode == 0)
    neg = run / 'neg'
    neg.mkdir()
    shutil.copy(lib / 'CommonLibV171.vo', neg)
    t = (dd / 'DiffCommonV171.v').read_text()
    m = re.search(r'Definition d_conv : list \(Z \* Z\) := \[\s*\(\d+, \((-?\d+)\)\)', t)
    (neg / 'DiffNeg.v').write_text(t[:m.start(1)] + str(int(m.group(1)) + 1) + t[m.end(1):])
    pn = coq(neg / 'DiffNeg.v', 'neg', cwd=neg, qs=['-Q', neg, 'CommonLib'])
    gate('negative control: a corrupted observation makes the Coq check fail', pn.returncode != 0)
    # ---- assumptions
    (dd / 'Audit.v').write_text('From CommonLib Require Import CommonLibV171.\nFrom CommonLib Require Import DiffCommonV171.\n' + ''.join(
        'Print Assumptions %s.\n' % n for n in ('conv_u64_s64_lt', 'conv_u64_s64_ge', 'conv_u64_s64_disj', 'conv_u64_s64_range', 'conv_u64_s64_mod', 'DiffCommonV171.ok_conv')))
    pa = coq(dd / 'Audit.v', 'assumptions', cwd=dd, qs=['-Q', dd, 'CommonLib'])
    allowed = {s.split('#')[0].strip() for s in Path('/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if s.split('#')[0].strip()}
    axioms, on = set(), False
    for line in pa.stdout.splitlines():
        if line == 'Axioms:':
            on = True
        elif line.startswith(('Closed under', 'File ', 'Warning')):
            on = False
        elif on:
            m2 = re.match(r'^(\S+)\s*:', line)
            if m2:
                axioms.add(m2.group(1))
    state['assumptions'] = sorted(axioms)
    gate('Print Assumptions: only whitelisted axioms, no addr_of_arrow_field_inv', pa.returncode == 0 and axioms <= allowed and 'addr_of_arrow_field_inv' not in pa.stdout, sorted(axioms - allowed))
    state['rc'] = 0
except Exception as e:
    state['error'] = str(e)
    print('FAILED:', e, file=sys.stderr)
finally:
    state['end'] = time.time()
    record()
sys.exit(state['rc'])
