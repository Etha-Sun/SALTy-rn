#!/usr/bin/env python3
"""Gate of the v1.7.0 additions to the common helper library (unaligned_load_u64, memcpy).  It does not replace common/check.py (the
v1.6.x gate, which is run unchanged); it checks only what v1.7.0 adds and that the v1.6.x files are untouched.
  python3 common/check_v170.py --jobs 32 --run-dir <EMPTY dir> [--repo-root <repo>]
Gates: pins of the unchanged v1.6.x files | Coq compile of CommonLib.v + CommonLibV170.v | hygiene (no Admitted/Axiom/Parameter) | QCP front end
for the 4 memcpy views x 2 byte views, plus call witnesses (symbolic execution of a unit that calls the new contracts) | differential test
(the ORIGINAL unaligned_load_u64 body and the real libc memcpy, 2 builds, guard pages, frame checks; Coq vm_compute) | negative control |
Print Assumptions.  Exit code 0 iff every gate passes; status.json records the full command line."""
import argparse, glob, hashlib, json, os, re, shutil, subprocess, sys, time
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
state = dict(argv=[sys.executable] + sys.argv, jobs=a.jobs, start=time.time(), gates={}, commands=[], rc=1,
             scope='common v1.7.0 additions: unaligned_load_u64, memcpy (4 cell views)')
ENV = str(repo / '.local/qcp/env-exec.sh')
FLAGS = json.loads((repo / '.local/qcp/runtime/coq-flags.json').read_text())['flags']
XNN = repo / 'benchmark/XNNPACK'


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
    led = json.loads((HERE / 'ledger-v170.json').read_text())
    for f, h in led['unchanged_v166_sources'].items():
        gate('pin unchanged v1.6.6 source ' + f, sha(HERE / f) == h)
    gate('pin XNNPACK unaligned.h', sha(XNN / 'src/xnnpack/unaligned.h') == led['xnnpack_unaligned_h_sha256'])
    state['sources'] = {f: sha(HERE / f) for f in ('CommonLibV170.v', 'common_contracts_v170.h', 'gen_common_v170.py', 'check_v170.py')}
    lib = run / 'lib'
    lib.mkdir()
    for f in ('CommonLib.v', 'CommonLibV170.v', 'FloorModel.v', 'common_contracts.h', 'common_contracts_v170.h', 'floor_i64_qcp.c'):
        shutil.copy(HERE / f, lib)
    qs = ['-Q', lib, 'CommonLib']

    def coq(path, name, extra=()):
        return call(['prlimit', '--as=34359738368', ENV] + FLAGS + qs + list(extra) + [path], name, cwd=lib)
    for f in ('CommonLib.v', 'CommonLibV170.v', 'FloorModel.v'):
        gate('compile ' + f, coq(lib / f, f).returncode == 0)
    for f in (HERE / 'CommonLibV170.v',):
        txt = re.sub(r'\(\*.*?\*\)', '', f.read_text(), flags=re.S)
        gate('source hygiene ' + f.name, not re.search(r'\b(Admitted|Axiom|Parameter|admit|addr_of_arrow_field_inv|timeout)\b', txt))
    # ---- QCP front end + call witnesses
    CT = {'U': ('unsigned char', 'UChar'), 'C': ('char', 'Char')}

    def unit(load, dst, srcv):
        at, ap_ = CT[load]
        dt, dp = CT[dst]
        st, sp = CT[srcv]
        win = 'mc_window(T, 2, 6)' if dst == srcv else ('mc_to_u(mc_window(T, 2, 6))' if dst == 'U' else 'mc_to_s(mc_window(T, 2, 6))')
        return ('unsigned long long wit_load(%(at)s *p)\n/*@ With (T : list Z)\n    Require Zlength(T) == 16 && %(ap)sArray::full(p, 16, T)\n'
                '    Ensure __return == le_word(T, 3, 8) && %(ap)sArray::full(p@pre, 16, T) */\n{\n  unsigned long long v;\n'
                '  v = unaligned_load_u64(p + 3) /*@ where b = p, i = 3, n = 16, T = T */;\n  return v;\n}\n'
                'void wit_copy(%(dt)s *d, %(st)s *s)\n/*@ With (T : list Z)\n    Require Zlength(T) == 20 && %(dp)sArray::undef_full(d, 10) * %(sp)sArray::full(s, 20, T)\n'
                '    Ensure %(dp)sArray::full(d@pre, 6, %(win)s) * %(dp)sArray::undef_full(pointer_offset(d@pre, 6, %(dt)s), 4) * %(sp)sArray::full(s@pre, 20, T) */\n{\n'
                '  memcpy(d, s + 2, 6) /*@ where m = 10, b = s, i = 2, k = 20, T = T */;\n}\n') % dict(at=at, ap=ap_, dt=dt, dp=dp, st=st, sp=sp, win=win)
    for load, dst, srcv in (('U', 'U', 'U'), ('U', 'U', 'C'), ('C', 'C', 'U'), ('C', 'C', 'C')):
        tag = 'w_%s%s%s' % (load, dst, srcv)
        d = run / tag
        (d / 'strat').mkdir(parents=True)
        (d / 'strat/t.strategies').write_text('')
        defs = ['VEKTO_COMMON_BYTES_' + ('UCHAR' if load == 'U' else 'CHAR'), 'VEKTO_COMMON_MEMCPY_' + dst + srcv]
        src = d / (tag + '.c')
        src.write_text(''.join('#define %s\n' % x for x in defs) + '#include "common_contracts.h"\n#include "common_contracts_v170.h"\n' + unit(load, dst, srcv))
        p = call(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I', lib, src, '-o', d / (tag + '_pp.c')], 'pp_' + tag)
        p2 = call([ENV, 'qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info', '--input-file=' + str(d / (tag + '_pp.c')),
                   '--coq-output-dir=' + str(d / 'out'), '--coq-logic-path=Tst', '-slp', d / 'strat', 't'], 'qcp_' + tag, cwd=d)
        goals = glob.glob(str(d / 'out/*_goal.v'))
        gate('QCP front end + call witnesses (symbolic execution) [%s: load=%s memcpy dst=%s src=%s]' % (tag, load, dst, srcv),
             p.returncode == 0 and p2.returncode == 0 and 'Successfully finished symbolic execution' in (logs / ('qcp_' + tag + '.log')).read_text() and bool(goals))
        p3 = call(['prlimit', '--as=34359738368', ENV] + FLAGS + ['-Q', lib, 'CommonLib', '-Q', d / 'out', 'Tst', goals[0]], 'goal_' + tag, cwd=d)
        gate('generated goal compiles [%s]' % tag, p3.returncode == 0)
    # ---- differential test
    dd = run / 'diff'
    p = call([sys.executable, HERE / 'gen_common_v170.py', dd, XNN], 'diff_gen')
    out = p.stdout
    summ = json.loads((dd / 'diff_summary.json').read_text()) if (dd / 'diff_summary.json').exists() else {}
    state['difftest'] = summ
    gate('differential harness: original unaligned_load_u64 body + real libc memcpy executed (2 builds, guard pages, frame check)', p.returncode == 0 and summ.get('frame_violations') == 0, out[-200:])
    shutil.copy(lib / 'CommonLib.vo', dd)
    shutil.copy(lib / 'CommonLibV170.vo', dd)
    gate('Coq vm_compute: every observation equals the library function (UChar and Char views)', call(['prlimit', '--as=34359738368', ENV] + FLAGS + ['-Q', dd, 'CommonLib', dd / 'DiffCommonV170.v'], 'diff_coq', cwd=dd).returncode == 0)
    neg = run / 'neg'
    neg.mkdir()
    shutil.copy(lib / 'CommonLib.vo', neg)
    shutil.copy(lib / 'CommonLibV170.vo', neg)
    t = (dd / 'DiffCommonV170.v').read_text()
    m = re.search(r'(Definition d_load : list \(list Z \* Z \* Z\) := \[\s*\(\[[^\]]*\], \d+, )(\d+)\)', t)
    (neg / 'DiffNeg.v').write_text(t[:m.start(2)] + str(int(m.group(2)) ^ 1) + t[m.end(2):])
    pn = call(['prlimit', '--as=34359738368', ENV] + FLAGS + ['-Q', neg, 'CommonLib', neg / 'DiffNeg.v'], 'neg', cwd=neg)
    gate('negative control: a corrupted observation makes the Coq check fail', pn.returncode != 0)
    # ---- assumptions
    (dd / 'Audit.v').write_text('From CommonLib Require Import CommonLibV170.\nFrom CommonLib Require Import DiffCommonV170.\n' + ''.join(
        'Print Assumptions %s.\n' % n for n in ('le_word_range64', 'le_word_range', 'Zlength_mc_window', 'Zlength_mc_to_u', 'Zlength_mc_to_s', 'mc_to_u_id', 'mc_to_s_id',
                                                  'DiffCommonV170.ok_load', 'DiffCommonV170.ok_mc')))
    pa = call(['prlimit', '--as=34359738368', ENV] + FLAGS + ['-Q', dd, 'CommonLib', dd / 'Audit.v'], 'assumptions', cwd=dd)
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
