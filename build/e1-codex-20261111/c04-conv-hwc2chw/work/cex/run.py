#!/usr/bin/env python3
"""Original-body C/QEMU replay only; no QCP or Coq.

--record-expected is a development operation, never to be used by a proof gate.
Normal runs require pinned source/tool bytes and compare expected.json exactly.
rc=3: all phase-2a checks passed, but the overall proof is PARTIAL.
rc=1: a check failed; rc=2: invalid CLI / nonempty run directory.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

WORK = Path(__file__).resolve().parents[1]
REPO = WORK.parents[3]
TOOLS = REPO / 'research/sol-pipeline-comparison-20261030/tools'
XNN = REPO / 'benchmark/XNNPACK'
sys.path.insert(0, str(WORK / 'difftest'))
import cases as data


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def dump(obj):
    return json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + '\n'


def run_command(cmd, rd, label, stdin='', seconds=300, memory_gib=16, env=None):
    wrapped = ['/usr/bin/prlimit', '--core=0:0', '--as=%d' % (memory_gib * 1024**3),
               '--cpu=%d' % seconds, '--', *map(str, cmd)]
    t = time.monotonic()
    p = subprocess.Popen(wrapped, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, text=True, env=env, cwd=WORK,
                         start_new_session=True)
    timed_out = False
    try:
        stdout, stderr = p.communicate(stdin, timeout=seconds + 30)
    except subprocess.TimeoutExpired:
        timed_out = True
        os.killpg(p.pid, signal.SIGKILL)
        stdout, stderr = p.communicate()
    (rd / (label + '.stdout')).write_text(stdout)
    (rd / (label + '.stderr')).write_text(stderr)
    record = dict(command=wrapped, cwd=str(WORK), returncode=p.returncode,
                  timeout=timed_out, wall_seconds=round(time.monotonic()-t, 3),
                  stdout_file=label+'.stdout', stderr_file=label+'.stderr',
                  stdin_sha256=hashlib.sha256(stdin.encode()).hexdigest(),
                  stdout_sha256=hashlib.sha256(stdout.encode()).hexdigest(),
                  stderr_sha256=hashlib.sha256(stderr.encode()).hexdigest())
    return record, stdout


def related(a, b):
    nan = lambda x: (x & 0x7fffffff) > 0x7f800000
    return a == b or (nan(a) and nan(b)) or ((a & 0x7fffffff) == 0 and (b & 0x7fffffff) == 0)


def check_frame(c, values):
    assert len(values) == c['C'] * c['Cs'], c['id']
    written = {ch*c['Cs'] + y*c['Hs'] + x for ch in range(c['C'])
               for y in range(c['Start'], c['End']) for x in range((c['W']+1)//2)}
    assert all(v == 0x42f60000 for i, v in enumerate(values) if i not in written), c['id'] + ': frame changed'


def execute(args, rd, status):
    qemus = {
        'q7-A': TOOLS / 'qemu-aarch64-static',
        'q7-B': TOOLS / 'qemu-riscv64-static',
        'q11-A': TOOLS / 'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64',
        'q11-B': TOOLS / 'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64',
    }
    zig = TOOLS / 'ziglang/zig'
    pins_file = WORK / 'cex/pins.json'
    if not args.record_expected:
        pins = json.loads(pins_file.read_text())
        for p, digest in pins['sha256'].items():
            assert sha(p) == digest, 'pinned file changed: ' + p
    cex, sweep = data.counterexamples(), data.sweep()
    all_cases = cex + sweep
    input_text = data.encode(all_cases)
    (rd / 'cases.in').write_text(input_text)
    (rd / 'inputs.json').write_text(dump(all_cases))
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(rd / 'zig-global-cache'),
               ZIG_LOCAL_CACHE_DIR=str(rd / 'zig-local-cache'))

    def compile_one(item):
        side, opt = item
        tag = side + '-' + opt
        exe = rd / (tag + '.elf')
        target = 'aarch64-linux-musl' if side == 'A' else 'riscv64-linux-musl'
        cmd = [zig, 'cc', '-target', target,
               *(['-DTEST_NEON'] if side == 'A' else ['-mcpu=baseline_rv64+v']),
               '-'+opt, '-UNDEBUG', '-static', '-ffp-contract=off', '-fno-fast-math',
               '-MMD', '-MF', rd / (tag + '.d'),
               '-I', XNN, '-I', XNN / 'include',
               '-I', REPO / 'tools/rvv_ptr_lower/stub-include',
               WORK / 'difftest/harness.c', '-o', exe, '-lm']
        record, _ = run_command(cmd, rd, 'build-'+tag, env=env)
        return tag, exe, record

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        builds = list(pool.map(compile_one, [(s, o) for s in ['A', 'B'] for o in ['O0', 'O2']]))
    status['builds'] = {tag: record for tag, _, record in builds}
    for tag, _, record in builds:
        assert record['returncode'] == 0 and not record['timeout'], 'compile failed: '+tag
    configs = []
    for tag, exe, _ in builds:
        side, opt = tag.split('-')
        for q in ['q7', 'q11']:
            if side == 'A':
                configs.append((q+'-'+tag, [qemus[q+'-A'], exe]))
            else:
                for vl in [128, 256, 512]:
                    for ta in ['false', 'true']:
                        configs.append((q+'-'+tag+'-v%d-ta%s' % (vl, ta),
                                        [qemus[q+'-B'], '-cpu',
                                         'rv64,v=true,vlen=%d,vext_spec=v1.0,rvv_ta_all_1s=%s' % (vl, ta), exe]))

    def run_one(item):
        label, cmd, mode = item
        rec, stdout = run_command([*cmd, *([mode] if mode else [])], rd,
                                  label + ('-'+mode if mode else '-stream'),
                                  stdin='' if mode else input_text, seconds=120, memory_gib=2)
        return label, mode, rec, stdout

    tasks = [(label, cmd, mode) for label, cmd in configs for mode in ['', 'guard-input', 'guard-zero']]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        runs = list(pool.map(run_one, tasks))
    status['runs'] = {label+('/'+mode if mode else '/stream'): rec for label, mode, rec, _ in runs}
    expected = dict(schema='c04-original-body-cex-v1',
                    inputs=cex, results={}, guards={})
    sweep_outputs = {}
    for label, mode, rec, stdout in runs:
        assert not rec['timeout'], label + ': timeout'
        if mode:
            expected['guards'].setdefault(label, {})[mode] = dict(returncode=rec['returncode'], stdout=stdout)
            wanted = 0 if '-A-' in label else -signal.SIGSEGV
            assert rec['returncode'] == wanted, label + ': guard result unexpected'
            assert stdout == 'ENTER '+mode+'\n'+('RETURN\n' if wanted == 0 else ''), label+': guard marker wrong'
        else:
            assert rec['returncode'] == 0, label + ': stream failed'
            lines = stdout.splitlines()
            assert len(lines) == len(all_cases), label + ': wrong result count'
            outputs = [[int(v,16) for v in line.split()] for line in lines]
            for c, values in zip(all_cases, outputs):
                check_frame(c, values)
            expected['results'][label] = dict(raw_stdout='\n'.join(lines[:len(cex)])+'\n',
                observed={c['id']: '%08x' % values[data.index(c,c['observe'])]
                          for c, values in zip(cex, outputs)})
            sweep_outputs[label] = outputs[len(cex):]
    base_a = expected['results']['q7-A-O2']['observed']
    assert base_a['finite_reorder'] == '00000000'
    assert base_a['nan_bias'] == '7fc00000'
    assert base_a['missing_right_inf'] == '00000000'
    for label, result in expected['results'].items():
        vals = result['observed']
        if '-A-' in label:
            assert result == expected['results']['q7-A-O2'], label+': A differs'
        else:
            assert vals['finite_reorder'] == '3f800000', label
            assert vals['nan_bias'] == 'c0000000', label
            assert vals['missing_right_inf'] == 'c0000000', label
    reference = sweep_outputs['q7-A-O2']
    summary = {}
    for label, outputs in sweep_outputs.items():
        tally = {}
        for c, a, b in zip(sweep, reference, outputs):
            differences = sum(not related(x,y) for x,y in zip(a,b))
            if c['class'] == 'integer':
                assert differences == 0, label + ': integer control mismatch '+c['id']
            cls = tally.setdefault(c['class'], dict(cases=0, mismatch_cases=0, mismatch_cells=0))
            cls['cases'] += 1
            cls['mismatch_cases'] += int(differences > 0)
            cls['mismatch_cells'] += differences
        summary[label] = tally
    status['sweep'] = summary
    status['configuration_count'] = len(configs)
    status['cex_cases'] = len(cex)
    status['sweep_cases'] = len(sweep)
    serialized = dump(expected)
    (rd / 'results.json').write_text(serialized)
    if args.record_expected:
        (WORK / 'cex/expected.json').write_text(serialized)
        files = {str(zig), *map(str,qemus.values()), '/usr/bin/prlimit',
                 str(WORK / 'difftest/cases.py'), str(WORK / 'difftest/harness.c'), str(Path(__file__).resolve())}
        for tag, exe, _ in builds:
            dep = (rd/(tag+'.d')).read_text().replace('\\\n', ' ')
            files.update(dep.split(':',1)[1].split())
        # XNNPACK dependencies and original kernels are included by the compiler depfile.
        pins = dict(schema='c04-cex-pins-v1', xnn_commit='867d5a344790802ee067be62f572c2e2722bf6fb',
                    sha256={str(Path(p).resolve()):sha(p) for p in sorted(files)})
        pins_file.write_text(dump(pins))
    else:
        assert serialized.encode() == (WORK / 'cex/expected.json').read_bytes(), 'byte-for-byte expected.json mismatch'
    status['expected_sha256'] = sha(WORK / 'cex/expected.json')
    status['cex_passed'] = True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=32, choices=[32])
    parser.add_argument('--run-dir', type=Path, required=True)
    parser.add_argument('--record-expected', action='store_true')
    args = parser.parse_args()
    rd = args.run_dir.resolve()
    if rd.exists() and any(rd.iterdir()):
        parser.error('run-dir must be empty')
    rd.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    status = dict(schema='c04-phase2a-status-v1', argv=[sys.executable,*sys.argv],
                  cwd=str(Path.cwd()), run_dir=str(rd), jobs=args.jobs,
                  partial=True, passed=False, whole_kernel_proved=False,
                  scope='Original-body C/QEMU counterexample and differential replay; no proof',
                  record_expected=args.record_expected, cex_passed=False, rc=1)
    try:
        execute(args, rd, status)
        status['rc'] = 3
    except Exception as e:
        status['error'] = repr(e)
        print('FAILED:', repr(e), file=sys.stderr)
    finally:
        status['seconds'] = round(time.monotonic()-started,3)
        (rd/'status.json').write_text(dump(status))
    print('cex_passed=%s partial=true rc=%d: %s' % (status['cex_passed'], status['rc'], rd/'status.json'))
    return status['rc']


if __name__ == '__main__':
    sys.exit(main())
