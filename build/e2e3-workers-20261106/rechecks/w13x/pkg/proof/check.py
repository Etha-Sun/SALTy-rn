#!/usr/bin/env python3
"""The only final entry of the f32-vtanh package (E3-01): NEON `xnn_f32_vtanh_ukernel__neon_rational_9_8_div_u16` (A)
versus FMA3 `xnn_f32_vtanh_ukernel__fma3_rational_9_8_div_u16` (B).

  python3 proof/check.py --jobs 32 --run-dir <empty dir>

Everything is rebuilt in the fresh run directory.  Three programs are verified in QCP:
  neon    kernel A, rewritten by the rule tool (--isa neon --preprocessed, config-neon-xc.json: X-C by-reference callee
          parameters), annotated by proof/annotations/gen_patches_a_xc.py (comments only, token-identical), whole-kernel QCP.
  fma3    kernel B, rewritten by the rule tool (--isa x86), annotated by proof/lib/gen_unit_b.py, whole-kernel QCP.
  equiv   spec.c `equivalent`: calls A and B through their contracts (proof/bridge/bridge.c), states outputs_related.
Gates:
  identity          impl/ sha256 == ledger == XNNPACK@867d5a34 original; XNNPACK headers, rule tool, configs, source trees
  lowering          preprocess + rule tool regenerate proof/lowered/<unit>/{pp,lower}; annotated units = proof/lowered/<unit>/unit
  qcp               QCP regenerates the goal files = proof/lowered/<unit>/qcp; StrategyCheck likewise
  contracts_match   the contract of each kernel in proof/bridge/bridge.c == the contract proved on the kernel in its unit;
                    every intrinsic declaration of a unit == its declaration in the shared contract library
  b1_scan           scan_goal.py on every goal: no VC with a duplicate-address left-hand side (defect B1)
  compile           libraries, goals, all per-VC proofs, Final.v of each unit (Module Checked : VC_Correct)
  assumptions       Print Assumptions of every VC_Correct field of the three programs against proof/assumptions-allowlist.txt;
                    the printed set is checked to be the complete field set
  difftest          lane functions (NEON: aarch64 instructions in QEMU; x86: host) and the x86 list-level intrinsic functions
                    against the real instructions; record hashes and case counts = ledger
  call_closure      every callee has a proved body, or is an intrinsic of the shared contract library, or is the assert primitive
  witness           non-emptiness of the Require of the FMA3 kernel, NEON kernel and `equivalent` (concrete memory states)
Exit code: 0 = all gates pass; 1 = a gate failed.
"""
import sys
sys.dont_write_bytecode = True
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import argparse
import json
import os
import re
import shutil
import signal
import subprocess
import tempfile
import threading
import time

PROOF = Path(__file__).resolve().parent
PKG = PROOF.parent
sys.path.insert(0, str(PROOF / 'lib'))


def ensure_environment():
    if os.environ.get('QCP_COQ_FLAGS') and shutil.which('qcp') and shutil.which('coqc'):
        return
    if os.environ.get('VEKTO_ENV_REEXEC'):
        sys.exit('QCP environment not available after re-exec')
    candidates = [Path(os.environ['QCP_ENV_EXEC'])] if os.environ.get('QCP_ENV_EXEC') else []
    candidates += [p / '.local/qcp/env-exec.sh' for p in PKG.parents]
    for script in candidates:
        if script.is_file():
            os.environ['VEKTO_ENV_REEXEC'] = '1'
            os.execv(str(script), [str(script), sys.executable, *sys.argv])
    sys.exit('Cannot find .local/qcp/env-exec.sh; set QCP_ENV_EXEC')


ensure_environment()

import gates  # noqa: E402
import gen_unit_b  # noqa: E402
import witness  # noqa: E402

SPEC_PRIMITIVES = {'qcp_assert'}
PRLIMIT_COQC = 34359738368
PRLIMIT_QCP = 103079215104
ZIG = 'research/sol-pipeline-comparison-20261030/tools/ziglang/zig'
QEMU_AARCH64 = 'research/sol-pipeline-comparison-20261030/tools/qemu-aarch64-static'
KERNEL_A = 'xnn_f32_vtanh_ukernel__neon_rational_9_8_div_u16'
KERNEL_B = 'xnn_f32_vtanh_ukernel__fma3_rational_9_8_div_u16'
SRC_A = 'impl/src/f32-vtanh/gen/f32-vtanh-neon-rational-9-8-div.c'
SRC_B = 'impl/src/f32-vtanh/gen/f32-vtanh-fma3-rational-9-8-div.c'
TOOL_CONFIG_A = 'tools-vendor/rvv_ptr_lower/config-neon-xc.json'
# logical name -> directory under run/coq
LOGIC = {'AvxShim': 'AvxShim', 'VektoSpec': 'spec', 'VektoBridge': 'bridge', 'E3Unit': 'unitA', 'TanhFma3': 'modelB',
         'tanh_fma3': 'stratB', 'TanhFma3U': 'unitB', 'E3Equiv': 'unitE'}
DIR_NS = {d: ns for ns, d in LOGIC.items()}
QCP_TIMEOUT = {'neon': 14400, 'fma3': 7200, 'equiv': 7200}

REQ_FROM = re.compile(r'(?m)^\s*From\s+(\S+)\s+Require\s+(?:Import|Export)?\s*([^.]+)\.')
REQ_PLAIN = re.compile(r'(?m)^\s*Require\s+(?:Import\s+|Export\s+)?([\w\'. \t\n]*?)\s*\.(?=\s|$)')


def coq_requires(text):
    text = re.sub(r'\(\*.*?\*\)', '', text, flags=re.S)
    out = set()
    for ns, names in REQ_FROM.findall(text):
        out.update(ns + '.' + n for n in names.split())
    for names in REQ_PLAIN.findall(text):
        out.update(names.split())
    return {m for m in out if m.split('.')[0] in LOGIC}


def squash(text):
    return re.sub(r'\s+', ' ', text).strip()


def kernel_contract(text, name):
    m = re.search(r'(?m)^void\s+' + name + r'\s*\(', text)
    assert m, 'kernel not found: ' + name
    start = text.index('/*@ With', m.end())
    assert ';' not in text[m.start():start], 'kernel signature is not a single declaration: ' + name
    return squash(text[m.start():text.index('*/', start) + 2])


def strip_c_comments(text):
    return re.sub(r'//[^\n]*', '', re.sub(r'/\*.*?\*/', '', text, flags=re.S))


def callees_of(body):
    return {n for n in re.findall(r'\b([A-Za-z_]\w*)\s*\(', strip_c_comments(body)) if n not in gates.KEYWORDS}


def defs_of(text):
    return {k: v for k, v in gates.function_defs(text).items() if k not in gates.KEYWORDS}


def lib_decls(text):
    return {m.group(1): (squash(m.group(2)), squash(m.group(3))) for m in gates.DECL.finditer(text)}


def vc_fields(goal_text, strategy_text):
    """All Axiom fields of Module Type VC_Correct of a goal file, with Include'd module types resolved in the strategy goal."""
    table = gates._module_type_fields([strategy_text, goal_text])

    def fields(name):
        axioms, includes = table[name]
        out = list(axioms)
        for inc in includes:
            out += fields(inc)
        return out
    return fields('VC_Correct')


class Sched:
    """Dependency-driven task scheduler; tasks may register further tasks while running."""

    def __init__(self, jobs, abort):
        self.jobs = jobs
        self.abort = abort
        self.tasks = {}
        self.lock = threading.Lock()

    def add(self, name, deps, fn, prio=0):
        with self.lock:
            assert name not in self.tasks, 'duplicate task ' + name
            self.tasks[name] = dict(deps=set(deps), fn=fn, prio=prio)

    def run(self):
        done, started, running = set(), set(), {}
        failure = None
        pool = ThreadPoolExecutor(max_workers=self.jobs)
        try:
            while True:
                with self.lock:
                    ready = sorted((n for n, t in self.tasks.items() if n not in started and t['deps'] <= done),
                                   key=lambda n: -self.tasks[n]['prio'])
                while ready and len(running) < self.jobs and failure is None:
                    n = ready.pop(0)
                    started.add(n)
                    running[pool.submit(self.tasks[n]['fn'])] = n
                if not running:
                    break
                finished, _ = wait(list(running), return_when=FIRST_COMPLETED)
                for f in finished:
                    n = running.pop(f)
                    error = f.exception()
                    if error is not None:
                        if failure is None:
                            failure = (n, error)
                            self.abort(n)
                    else:
                        done.add(n)
        finally:
            pool.shutdown(wait=True)
        if failure:
            raise RuntimeError('task %s failed: %s' % (failure[0], str(failure[1])[-3000:]))
        pending = sorted(set(self.tasks) - done)
        if pending:
            missing = sorted({d for n in pending for d in self.tasks[n]['deps'] if d not in self.tasks})
            raise RuntimeError('tasks never ready (%d): %s; unregistered dependencies: %s' % (len(pending), pending[:8], missing[:8]))


def main():
    if not __debug__:
        raise RuntimeError('Run without Python -O; guards use assert.')
    parser = argparse.ArgumentParser()
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--run-dir', type=Path)
    parser.add_argument('--update-lowered', action='store_true',
                        help='Development: overwrite proof/lowered with freshly generated output instead of comparing')
    parser.add_argument('--dev-reuse-qcp', default='',
                        help='Development only (result is never "passed"): comma list of neon,fma3,equiv; use proof/lowered QCP output instead of running QCP')
    parser.add_argument('--dev-skip-neon', action='store_true', help='Development only: do not run the NEON unit; stops after the scheduler (never "passed")')
    args = parser.parse_args()
    assert args.jobs > 0
    reuse = {x for x in args.dev_reuse_qcp.split(',') if x}
    config = json.loads(Path(os.environ['QCP_COQ_FLAGS']).read_text())
    ledger = json.loads((PKG / 'ledger.json').read_text())
    root = next((p for p in PKG.parents if (p / 'benchmark/XNNPACK/src').is_dir() and (p / 'tools/rvv_ptr_lower').is_dir()), None)
    assert root, 'Cannot find benchmark/XNNPACK in an ancestor of the package'
    xnn = root / 'benchmark/XNNPACK'
    if args.run_dir:
        run = args.run_dir.resolve()
        run.mkdir(parents=True, exist_ok=True)
        assert not any(run.iterdir()), 'Run directory must be empty'
    else:
        (PKG / '.build').mkdir(exist_ok=True)
        run = Path(tempfile.mkdtemp(prefix='run-', dir=PKG / '.build'))
    print('Run:', run, flush=True)
    records = []
    status = {'passed': False, 'run_directory': str(run), 'package': str(PKG), 'parallel_jobs': args.jobs,
              'dev_reuse_qcp': sorted(reuse), 'gates': {}, 'records': records}
    lock = threading.Lock()
    procs = set()
    aborting = threading.Event()
    flags = config['flags']
    zig_cache = run / 'zig-cache'
    env_zig = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(zig_cache), ZIG_LOCAL_CACHE_DIR=str(zig_cache))
    (run / 'logs').mkdir()

    def kill_all(_name=None):
        aborting.set()
        with lock:
            for p in list(procs):
                try:
                    os.killpg(p.pid, signal.SIGKILL)
                except OSError:
                    pass

    sched = Sched(args.jobs, kill_all)

    def execute(command, label, timeout=300, cwd=None, limit=0, env=None, stdout=None):
        if aborting.is_set():
            raise RuntimeError('aborted: ' + label)
        command = list(map(str, command))
        if limit:
            command = ['prlimit', '--as=%d' % limit] + command
        started = time.monotonic()
        log = run / 'logs' / (label + '.log')
        with log.open('w') as err:
            out = open(stdout, 'w') if stdout else err
            try:
                p = subprocess.Popen(command, cwd=cwd or run, stdout=out, stderr=err if stdout else subprocess.STDOUT, env=env,
                                     start_new_session=True)
                with lock:
                    procs.add(p)
                try:
                    code = p.wait(timeout=timeout)
                except subprocess.TimeoutExpired:
                    os.killpg(p.pid, signal.SIGKILL)
                    p.wait()
                    code = 124
                finally:
                    with lock:
                        procs.discard(p)
            finally:
                if stdout:
                    out.close()
        with lock:
            records.append({'label': label, 'command': command, 'exit_code': code, 'seconds': round(time.monotonic() - started, 2)})
        print(label, code, flush=True)
        if code:
            raise RuntimeError(label + ' failed (rc=%d):\n' % code + log.read_text()[-3000:])

    coq = run / 'coq'
    extra = []
    for ns, d in LOGIC.items():
        (coq / d).mkdir(parents=True)
        extra += ['-Q', str(coq / d), ns]

    def coqc(dkey, name, label=None, timeout=7200, more=()):
        execute([flags[0], *flags[1:], '-no-glob', *extra, *more, name], label or ('coqc-%s-%s' % (dkey, name)), timeout,
                cwd=coq / dkey, limit=PRLIMIT_COQC)

    def add_coq(dkey, fname, prio=10, timeout=7200, check_forbidden=True):
        """register a compile task for run/coq/<dkey>/<fname>; dependencies = Require'd internal modules"""
        path = coq / dkey / fname
        if check_forbidden:
            gates.check_no_forbidden_text(path)
        name = 'coq:%s.%s' % (DIR_NS[dkey], fname[:-2])
        deps = {'coq:' + m for m in coq_requires(path.read_text())}
        sched.add(name, deps, lambda: coqc(dkey, fname, timeout=timeout), prio)
        return name

    def copy_coq(src, dkey, dst=None):
        shutil.copyfile(src, coq / dkey / (dst or Path(src).name))

    low = PKG / 'proof/lowered'
    tool = PKG / 'tools-vendor/rvv_ptr_lower/rvv_ptr_lower.py'
    parts = {}   # unit name -> dict of directories

    def compare(fresh, checked, what):
        if args.update_lowered:
            checked.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(fresh, checked)
        assert checked.is_file(), 'Missing lowered file: ' + str(checked)
        assert Path(fresh).read_bytes() == checked.read_bytes(), what + ' drift: ' + str(checked)

    def compare_dir(fresh, checked, what):
        produced = sorted(p.name for p in fresh.iterdir())
        for f in produced:
            compare(fresh / f, checked / f, what + ' ' + f)
        assert produced == sorted(p.name for p in checked.iterdir()), what + ': file set differs from proof/lowered'

    def run_qcp(name, inp, qdir, ns, slp):
        if name in reuse:
            for p in (low / name / 'qcp').iterdir():
                shutil.copyfile(p, qdir / p.name)
            return
        execute(['qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info', '--input-file=' + str(inp),
                 '--coq-output-dir=' + str(qdir), '--coq-logic-path=' + ns, '-slp', *slp], name + '-qcp', QCP_TIMEOUT[name],
                limit=PRLIMIT_QCP)

    def run_strategy(name, strategies, sdir, logic, slp=()):
        strategy = Path(shutil.which('qcp')).resolve().parent / 'StrategyCheck'
        execute([strategy, '--arch=64', '--endian=little', '--no-exec-info', '--input-file=' + str(strategies),
                 '--coq-output-dir=' + str(sdir), '--coq-logic-path=' + logic, *(['-slp', *slp] if slp else [])],
                name + '-strategy-check')

    # ------------------------------------------------------------------ front A (NEON)
    def front_neon():
        base = run / 'neon'
        pp, lower, udir, qdir, sdir = (base / d for d in ('pp', 'lower', 'unit', 'qcp', 'strategy'))
        for d in (pp, lower, udir, qdir, sdir):
            d.mkdir(parents=True)
        (base / 'unitA_src.c').write_text('#include "src/f32-vtanh/gen/f32-vtanh-neon-rational-9-8-div.c"\n')
        execute(['gcc', '-E', '-P', '-CC', '-nostdinc', '-D__aarch64__', '-D__ARM_NEON=1', '-D__ARM_FEATURE_FMA=1',
                 '-I', PKG / 'shim/neon', '-I', PKG / 'contracts/neon', '-I', xnn, '-I', PKG / 'impl', base / 'unitA_src.c',
                 '-o', pp / 'unitA_exp.c'], 'neon-preprocess', 120)
        compare(pp / 'unitA_exp.c', low / 'neon/pp/unitA_exp.c', 'neon preprocessed unit')
        execute([sys.executable, '-I', tool, pp / 'unitA_exp.c', '--out-dir', lower, '--isa', 'neon', '--preprocessed',
                 '--entry', KERNEL_A, '--config', PKG / TOOL_CONFIG_A], 'neon-lower', 900, env=env_zig)
        compare_dir(lower, low / 'neon/lower', 'neon rule-tool output')
        execute([sys.executable, PKG / 'proof/annotations/gen_patches_a_xc.py', lower / 'unitA_exp.normalized.c', udir], 'neon-annotate', 300)
        assert (udir / 'qcpo_neon_f32.h').read_bytes() == (PKG / 'contracts/neon/qcpo_neon_f32.h').read_bytes(), \
            'generated NEON contract library differs from contracts/neon/qcpo_neon_f32.h'
        execute(['gcc', '-E', '-P', '-CC', '-nostdinc', udir / 'unit_ann.c', '-o', udir / 'unit_qin.c'], 'neon-preprocess-unit', 120, cwd=udir)
        compare_dir(udir, low / 'neon/unit', 'neon annotated unit')
        run_qcp('neon', udir / 'unit_qin.c', qdir, 'E3Unit', [PKG / 'proof/c/AvxShim', 'AvxShim'])
        compare_dir(qdir, low / 'neon/qcp', 'neon QCP output')
        run_strategy('neon', PKG / 'proof/c/AvxShim/avx_array.strategies', sdir, 'AvxShim', [PKG / 'proof/c/AvxShim', 'AvxShim'])
        compare(sdir / 'avx_array_strategy_goal.v', low / 'neon/strategy/avx_array_strategy_goal.v', 'neon strategy goal')
        parts['neon'] = dict(unit=udir, qcp=qdir, goal=qdir / 'unit_qin_goal.v', strat=sdir / 'avx_array_strategy_goal.v', flat=udir / 'unit_qin.c')
        copy_coq(sdir / 'avx_array_strategy_goal.v', 'AvxShim')
        copy_coq(qdir / 'unit_qin_goal.v', 'unitA')
        add_coq('AvxShim', 'avx_array_strategy_goal.v', 20, check_forbidden=False)
        add_coq('unitA', 'unit_qin_goal.v', 80, check_forbidden=False)
        gen_dir = base / 'proofs'
        execute([sys.executable, PKG / 'proof/lib/gen_proof_a.py', qdir, PKG, gen_dir, 'E3Unit', '--chunks', '1000'], 'neon-genproof', 600)
        names = sorted(p.name for p in gen_dir.glob('*.v'))
        for f in names:
            copy_coq(gen_dir / f, 'unitA')
        for f in names:
            if f in ('Final.v',):
                continue
            heavy = f.startswith('mk_k_')
            add_coq('unitA', f, 70 if heavy else (50 if f.startswith('mk_') else 10))
        add_coq('unitA', 'Final.v', 5)
        status.setdefault('proof_files', {})['neon'] = {'chunks': len([n for n in names if n.startswith('kproof_c')]),
                                                       'manual_modules': len([n for n in names if n.startswith('mk_')])}

    # ------------------------------------------------------------------ front B (FMA3)
    def front_fma3():
        base = run / 'fma3'
        pp, lower, udir, qdir, sdir = (base / d for d in ('pp', 'lower', 'unit', 'qcp', 'strategy'))
        for d in (pp, lower, udir, qdir, sdir):
            d.mkdir(parents=True)
        execute(['gcc', '-E', '-P', '-CC', '-nostdinc', '-mavx', '-mfma', '-I', PKG / 'proof/lib/shim/include', '-I', xnn,
                 PKG / SRC_B, '-o', pp / 'pp.c'], 'fma3-preprocess', 120)
        compare(pp / 'pp.c', low / 'fma3/pp/pp.c', 'fma3 preprocessed unit')
        execute([sys.executable, '-I', tool, '--isa', 'x86', '--preprocessed', '--entry', KERNEL_B, '--out-dir', lower, pp / 'pp.c'],
                'fma3-lower', 900, env=env_zig)
        compare_dir(lower, low / 'fma3/lower', 'fma3 rule-tool output')
        gen_unit_b.generate(str(lower / 'pp.normalized.c'), str(PKG / 'contracts/x86'), str(udir))
        assert gen_unit_b.token_check(str(lower / 'pp.normalized.c'), str(udir / 'unit.c')), \
            'fma3: annotated unit is not token-identical to the rule-tool output'
        execute(['gcc', '-E', '-P', '-CC', '-nostdinc', udir / 'unit.c', '-o', udir / 'flat.c'], 'fma3-preprocess-unit', 120, cwd=udir)
        compare_dir(udir, low / 'fma3/unit', 'fma3 annotated unit')
        run_qcp('fma3', udir / 'flat.c', qdir, 'TanhFma3U', [PKG / 'proof/c/TanhFma3', 'tanh_fma3'])
        compare(qdir / 'flat_goal.v', low / 'fma3/qcp/flat_goal.v', 'fma3 QCP goal')
        run_strategy('fma3', PKG / 'proof/c/TanhFma3/tanh_fma3_array.strategies', sdir, 'tanh_fma3')
        compare(sdir / 'tanh_fma3_array_strategy_goal.v', low / 'fma3/strategy/tanh_fma3_array_strategy_goal.v', 'fma3 strategy goal')
        parts['fma3'] = dict(unit=udir, qcp=qdir, goal=qdir / 'flat_goal.v', strat=sdir / 'tanh_fma3_array_strategy_goal.v', flat=udir / 'flat.c')
        copy_coq(sdir / 'tanh_fma3_array_strategy_goal.v', 'stratB')
        copy_coq(qdir / 'flat_goal.v', 'unitB')
        add_coq('stratB', 'tanh_fma3_array_strategy_goal.v', 20, check_forbidden=False)
        add_coq('unitB', 'flat_goal.v', 80, check_forbidden=False)
        gen_dir = base / 'proofs'
        execute([sys.executable, PKG / 'proof/lib/genvc_b.py', qdir / 'flat_goal.v', 'TanhFma3U', gen_dir, '--chunk', '1'], 'fma3-genvc', 600)
        names = sorted(p.name for p in gen_dir.glob('*.v'))
        for f in names:
            copy_coq(gen_dir / f, 'unitB')
        for f in names:
            if f != 'Final.v':
                add_coq('unitB', f, 40)
        add_coq('unitB', 'Final.v', 5)
        status.setdefault('proof_files', {})['fma3'] = {'chunks': len([n for n in names if n.startswith('c0')])}

    # ------------------------------------------------------------------ front E (equivalent)
    def front_equiv():
        base = run / 'equiv'
        qdir = base / 'qcp'
        qdir.mkdir(parents=True)
        execute(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I', PKG, PKG / 'spec.c', '-o', base / 'flat.c'], 'equiv-preprocess', 120)
        compare(base / 'flat.c', low / 'equiv/flat.c', 'equivalent preprocessed spec')
        run_qcp('equiv', base / 'flat.c', qdir, 'E3Equiv', [PKG / 'proof/c/TanhFma3', 'tanh_fma3'])
        compare(qdir / 'flat_goal.v', low / 'equiv/qcp/flat_goal.v', 'equivalent QCP goal')
        parts['equiv'] = dict(qcp=qdir, goal=qdir / 'flat_goal.v', flat=base / 'flat.c')
        copy_coq(qdir / 'flat_goal.v', 'unitE')
        copy_coq(PKG / 'proof/coq/equivalent/equivalent_proof.v', 'unitE')
        add_coq('unitE', 'flat_goal.v', 80, check_forbidden=False)
        add_coq('unitE', 'equivalent_proof.v', 30)

    # ------------------------------------------------------------------ libraries
    def register_libraries():
        for src, dkey, dst in ([(PKG / 'contracts/x86/lanes/LaneBase.v', 'AvxShim', None), (PKG / 'contracts/x86/lanes/X86Lists.v', 'AvxShim', None),
                                (PKG / 'contracts/x86/X86Lanes.v', 'AvxShim', None), (PKG / 'contracts/neon/NeonLanes.v', 'AvxShim', None),
                                (PKG / 'spec/observation.v', 'spec', 'Observation.v'),
                                (PKG / 'proof/c/TanhFma3/Model.v.in', 'modelB', 'Model.v'),
                                (PKG / 'proof/coq/TanhFma3/tanh_fma3_array_strategy_proof.v', 'stratB', None)] +
                               [(p, 'AvxShim', None) for p in sorted((PKG / 'proof/coq/AvxShim').glob('*.v'))] +
                               [(p, 'bridge', None) for p in sorted((PKG / 'proof/bridge').glob('*.v'))]):
            copy_coq(src, dkey, dst)
        for dkey in ('AvxShim', 'spec', 'bridge', 'modelB'):
            for p in sorted((coq / dkey).glob('*.v')):
                if p.name != 'avx_array_strategy_goal.v':
                    add_coq(dkey, p.name, 30)
        add_coq('stratB', 'tanh_fma3_array_strategy_proof.v', 20)

    # ------------------------------------------------------------------ difftests
    dt = run / 'difftest'
    dt.mkdir()

    def difftests():
        for mode in ('neon', 'x86'):
            out = dt / ('%s_lanes.out' % mode)
            if mode == 'neon':
                def rec(out=out):
                    execute([root / ZIG, 'cc', '-target', 'aarch64-linux-musl', '-O1', '-ffp-contract=off', '-static',
                             PKG / 'difftest/neon_lanes.c', '-o', dt / 'neon_lanes'], 'dt-neon-build', 600, env=env_zig)
                    execute([root / QEMU_AARCH64, dt / 'neon_lanes', '20000'], 'dt-neon-run', 3600, stdout=out)
            else:
                def rec(out=out):
                    execute(['gcc', '-O1', '-mavx', '-mfma', '-ffp-contract=off', PKG / 'difftest/x86_lanes.c', '-o', dt / 'x86_lanes'],
                            'dt-x86-build', 300)
                    execute([dt / 'x86_lanes', '20000'], 'dt-x86-run', 3600, stdout=out)
            sched.add('dt:%s-records' % mode, [], rec, 15)

            def cmp(mode=mode, out=out):
                env = dict(os.environ, VEKTO_LIB=str(coq / 'AvxShim'), VEKTO_TMP=str(dt))
                execute([sys.executable, PKG / 'difftest/lane_dt_par.py', mode, out, dt / ('lane_dt_%s.result.json' % mode), '8'],
                        'dt-%s-lanes-coq' % mode, 7200, env=env)
            lib = 'coq:AvxShim.NeonLanes' if mode == 'neon' else 'coq:AvxShim.X86Lanes'
            sched.add('dt:%s-lanes' % mode, ['dt:%s-records' % mode, lib], cmp, 15)

        def avx_list():
            d = dt / 'avxlist'
            d.mkdir()
            cdir = PKG / 'contracts/x86/difftest'
            execute([sys.executable, cdir / 'gen_pool.py', d / 'pool.bin'], 'dt-avx-pool', 120)
            execute(['gcc', '-O2', '-mavx', '-mfma', '-ffp-contract=off', cdir / 'avx_dt.c', '-o', d / 'avx_dt'], 'dt-avx-build', 300)
            execute([d / 'avx_dt', d / 'pool.bin'], 'dt-avx-run', 900, stdout=d / 'avx_dt.out')
            execute([sys.executable, cdir / 'gen_coq.py', d / 'avx_dt.out', d], 'dt-avx-gen', 600)
            shutil.copyfile(d / 'DiffData.v', coq / 'AvxShim/DiffData.v')
            shutil.copyfile(d / 'DiffCheck.v', coq / 'AvxShim/DiffCheck.v')
            sched.add('coq:AvxShim.DiffData', [], lambda: coqc('AvxShim', 'DiffData.v'), 15)
            sched.add('coq:AvxShim.DiffCheck', ['coq:AvxShim.DiffData', 'coq:AvxShim.X86Lists', 'coq:AvxShim.X86Lanes', 'coq:AvxShim.LaneBase',
                                                'coq:AvxShim.AvxModel'], lambda: coqc('AvxShim', 'DiffCheck.v'), 15)
        sched.add('dt:avx-list-gen', [], avx_list, 15)

        def original_oob():
            # Execution-level reproduction of the original (unconditional) inequivalence, on the unmodified impl/ sources:
            # an input of exactly n floats ending at a PROT_NONE page.  FMA3 (native) is legal for every n; the NEON kernel
            # (qemu-aarch64) reads up to 3 floats past the end when n % 4 != 0 and faults.  With 3 readable floats of slack it runs.
            d = dt / 'oob'
            d.mkdir()
            inc = ['-I', PKG, '-I', xnn, '-I', xnn / 'include', '-I', root / 'tools/rvv_ptr_lower/stub-include']
            execute(['gcc', '-O2', '-mavx2', '-mfma', '-ffp-contract=off', '-DTARGET_FMA3', *inc, PKG / 'difftest/harness.c', '-o', d / 'h_fma3', '-lm'],
                    'oob-build-fma3', 600)
            execute([root / ZIG, 'cc', '-target', 'aarch64-linux-musl', '-O2', '-ffp-contract=off', '-static', '-DTARGET_NEON', *inc,
                     PKG / 'difftest/harness.c', '-o', d / 'h_neon', '-lm'], 'oob-build-neon', 600, env=env_zig)
            rows = []
            for n in (1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 17, 33, 65):
                for target, cmd in (('fma3', [d / 'h_fma3']), ('neon', [root / QEMU_AARCH64, d / 'h_neon'])):
                    for slack in (0, 3):
                        r = subprocess.run(list(map(str, cmd + ['oob', str(n), str(slack)])), capture_output=True, text=True, timeout=120)
                        rows.append({'target': target, 'n': n, 'slack': slack, 'rc': r.returncode, 'survived': 'survived' in r.stdout})
            (d / 'oob.json').write_text(json.dumps(rows, indent=1))
            bad = []
            for x in rows:
                want = True if (x['target'] == 'fma3' or x['slack'] == 3 or x['n'] % 4 == 0) else False
                if x['survived'] != want or (want and x['rc'] != 0) or (not want and x['rc'] == 0):
                    bad.append(x)
            status['original_inequivalence'] = {
                'rows': len(rows), 'unexpected': bad,
                'summary': 'FMA3 survives every n with exact-size input; NEON faults for n%4 in {1,2,3} with exact-size input, survives with slack>=3'}
            assert not bad, 'original inequivalence not reproduced as expected: %r' % bad[:3]
        sched.add('orig:oob', [], original_oob, 15)

    # ------------------------------------------------------------------ witnesses
    def register_witnesses():
        def build(which, key):
            path, statement = witness.build(PKG, run, parts[key]['goal'], which)
            status.setdefault('witness_statement', {})[which] = statement
            deps = {'coq:' + m for m in coq_requires(path.read_text())} | {'coq:AvxShim.AvxModel'}
            sched.add('witness:%s' % which, deps,
                      lambda: execute([flags[0], *flags[1:], '-no-glob', *extra, '-Q', str(run / 'witness' / which), 'VtanhWitness', 'Witness.v'],
                                      'coqc-Witness-' + which, 3600, cwd=run / 'witness' / which, limit=PRLIMIT_COQC), 25)
        return build

    witness_build = register_witnesses()

    try:
        # ---- identity
        for name, info in ledger['sources'].items():
            assert gates.sha_file(PKG / info['path']) == info['sha256'], 'Source changed: ' + name
            if name.startswith('impl/'):
                assert (xnn / info['xnnpack_path']).read_bytes() == (PKG / info['path']).read_bytes(), \
                    'impl differs from the XNNPACK original: ' + name
        head = subprocess.run(['git', '-C', xnn, 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
        assert head == ledger['xnnpack_commit'], 'XNNPACK is not at the recorded commit'
        for path, sha in ledger['xnnpack_headers'].items():
            assert gates.sha_file(xnn / path) == sha, 'XNNPACK header changed: ' + path
        for name, info in ledger['trees'].items():
            assert gates.tree_sha(PKG / info['path']) == info['tree_sha256'], 'Tree changed: ' + name
        assert gates.sha_file(tool) == ledger['tool']['rvv_ptr_lower_sha256']
        for path, sha in ledger['tool']['configs'].items():
            assert gates.sha_file(PKG / path) == sha, 'Tool config changed: ' + path
        status['gates']['identity'] = True

        # ---- task graph
        register_libraries()

        def with_witness(front, name, which_list):
            def go():
                front()
                for which, key in which_list:
                    witness_build(which, key)
            return go
        if not args.dev_skip_neon:
            sched.add('front:neon', [], with_witness(front_neon, 'neon', [('neon', 'neon')]), 100)
        sched.add('front:fma3', [], with_witness(front_fma3, 'fma3', [('fma3', 'fma3')]), 90)
        # `equivalent` needs the equivalent_proof.v copy (done in register_libraries) and its own goal
        sched.add('front:equiv', [], with_witness(front_equiv, 'equiv', [('bridge', 'equiv')]), 80)
        difftests()
        sched.run()
        if args.dev_skip_neon:
            print('dev-skip-neon: scheduler finished; later gates not evaluated', flush=True)
            return 2
        status['gates']['lowering'] = True
        status['gates']['qcp_goals_match_lowered'] = True

        # ---- contracts of the bridge = contracts of the proved kernels; intrinsic declarations = shared library
        bridge_text = (PKG / 'proof/bridge/bridge.c').read_text()
        identical = {}
        for unit, kernel in (('neon', KERNEL_A), ('fma3', KERNEL_B)):
            a = kernel_contract(parts[unit]['flat'].read_text(), kernel)
            b = kernel_contract(bridge_text, kernel)
            assert a == b, 'bridge contract differs from the proved kernel contract: ' + kernel
            identical[kernel] = a
        status['contracts_match'] = sorted(identical)
        libs = {'neon': [PKG / 'contracts/neon/arm_neon.h', PKG / 'contracts/neon/qcpo_neon_f32.h'],
                'fma3': [PKG / 'contracts/x86/decls.h.in']}
        status['intrinsic_library_decls'] = {}
        for unit in ('neon', 'fma3'):
            lib = lib_decls(''.join(p.read_text() for p in libs[unit]))
            flat = parts[unit]['flat'].read_text()
            used = lib_decls(flat)
            mismatch = sorted(k for k in used if k in lib and used[k] != lib[k])
            assert not mismatch, unit + ': intrinsic contract in the unit differs from the shared library: ' + ', '.join(mismatch)
            status['intrinsic_library_decls'][unit] = {'unit_decls': len(used), 'library_decls': len(lib), 'identical_where_present': True}
        status['gates']['contracts_match'] = True

        # ---- B1 scan on every goal file
        scans = {}
        for name in ('neon', 'fma3', 'equiv'):
            scan = subprocess.run([sys.executable, PROOF / 'lib/scan_goal.py', parts[name]['goal']], capture_output=True, text=True)
            (run / 'logs' / ('b1-scan-%s.log' % name)).write_text(scan.stdout + scan.stderr)
            assert scan.returncode == 0 and re.search(r'TOTAL: \d+ VCs, \d+ LHS atoms examined, 0 VCs with duplicate-address LHS', scan.stdout), \
                'B1 scan %s: duplicate-address left-hand sides found' % name
            scans[name] = scan.stdout.strip().splitlines()[-1]
        status['b1_scan'] = scans
        status['gates']['b1_scan'] = True
        status['gates']['compile'] = True

        # ---- Print Assumptions
        allowed = gates.read_allowlist(PROOF / 'assumptions-allowlist.txt')
        eq_fields = vc_fields(parts['equiv']['goal'].read_text(), parts['fma3']['strat'].read_text())
        final_e = ['Require E3Equiv.equivalent_proof.'] + ['Print Assumptions E3Equiv.equivalent_proof.Checked.%s.' % n for n in eq_fields]
        (coq / 'unitE/Final.v').write_text('\n'.join(final_e) + '\n')
        execute([flags[0], *flags[1:], '-no-glob', *extra, 'Final.v'], 'coqc-Final-unitE', 3600, cwd=coq / 'unitE', limit=PRLIMIT_COQC)
        status['assumptions'] = {}
        field_sets = {'unitA': vc_fields(parts['neon']['goal'].read_text(), parts['neon']['strat'].read_text()),
                      'unitB': vc_fields(parts['fma3']['goal'].read_text(), parts['fma3']['strat'].read_text()),
                      'unitE': eq_fields}
        for d, fields in field_sets.items():
            final_path = coq / d / 'Final.v'
            final_text = (run / 'logs' / ('coqc-%s-Final.v.log' % d if d != 'unitE' else 'coqc-Final-unitE.log')).read_text()
            printed = re.findall(r'(?m)^Print Assumptions (?:\w+\.)*Checked\.(\w+)\.', final_path.read_text())
            assert sorted(printed) == sorted(fields), '%s: Final.v prints %d fields, VC_Correct has %d (%s)' % (
                d, len(printed), len(fields), sorted(set(printed) ^ set(fields))[:5])
            blocks = re.split(r'(?m)^(?=Closed under the global context|Axioms:)', final_text)
            blocks = [b for b in blocks if b.startswith(('Closed under', 'Axioms:'))]
            assert len(blocks) == len(printed), '%s: Print Assumptions output blocks %d != %d' % (d, len(blocks), len(printed))
            seen = {}
            for b in blocks:
                for n in gates.axiom_names(b):
                    seen[n] = seen.get(n, 0) + 1
            unknown = sorted(set(seen) - set(allowed))
            assert not unknown, d + ': axioms outside the allowlist: ' + ', '.join(unknown)
            status['assumptions'][d] = {'obligations': len(printed), 'axioms_used': dict(sorted(seen.items()))}
        status['gates']['print_assumptions'] = True

        # ---- difftest results
        status['difftest'] = {}
        for mode in ('neon', 'x86'):
            res = json.loads((dt / ('lane_dt_%s.result.json' % mode)).read_text())
            want = ledger['difftest'][mode + '_lanes']
            assert res['ok'] and res['failed_chunks'] == 0, mode + ': lane difftest failed'
            assert gates.sha_file(dt / ('%s_lanes.out' % mode)) == want['records_sha256'], mode + ': difftest records differ from ledger (real-instruction results)'
            assert {k: v['cases'] for k, v in res['classes'].items()} == want['cases'], mode + ': difftest case counts differ from ledger'
            assert all(v['mismatches'] == 0 for v in res['classes'].values()), mode + ': mismatches'
            assert res['tolerant_classes'] == want['tolerant_classes']
            status['difftest'][mode + '_lanes'] = {'cases': want['cases'], 'mismatches': 0}
        summary = json.loads((dt / 'avxlist/difftest-summary.json').read_text())
        want = ledger['difftest']['x86_lists']
        assert summary['sha256'] == want['records_sha256'], 'x86 list difftest records differ from ledger'
        assert summary['cases'] == want['cases'], 'x86 list difftest case counts differ from ledger'
        assert (coq / 'AvxShim/DiffCheck.vo').is_file(), 'x86 list difftest check did not compile'
        status['difftest']['x86_lists'] = {'total_cases': summary['total_cases']}
        status['gates']['intrinsic_difftest'] = True
        assert status.get('original_inequivalence', {}).get('unexpected') == [], 'original inequivalence gate did not run'
        status['gates']['original_inequivalence'] = True

        # ---- call closure
        status['call_closure'] = {}
        for unit, kernel in (('neon', KERNEL_A), ('fma3', KERNEL_B)):
            flat = parts[unit]['flat'].read_text()
            proved = gates.proved_functions(parts[unit]['goal'].read_text())
            defs = defs_of(flat)
            decl_names = set(lib_decls(''.join(p.read_text() for p in libs[unit])))
            closure, missing, queue = {}, [], [kernel]
            while queue:
                fn = queue.pop()
                if fn in closure:
                    continue
                if fn in defs and fn in proved:
                    closure[fn] = 'proved body'
                    queue += sorted(callees_of(defs[fn][1]))
                elif fn in decl_names:
                    closure[fn] = 'intrinsic (shared contract library)'
                elif fn in SPEC_PRIMITIVES:
                    closure[fn] = 'assert primitive'
                else:
                    missing.append(fn)
                    closure[fn] = None
            status['call_closure'][unit] = closure
            assert not missing, unit + ' call closure: no proved body / intrinsic contract for ' + ', '.join(sorted(missing))
            assert closure.get(kernel) == 'proved body', 'kernel not proved: ' + kernel
        eq_defs = defs_of(parts['equiv']['flat'].read_text())
        eq_proved = gates.proved_functions(parts['equiv']['goal'].read_text())
        assert 'equivalent' in eq_defs and 'equivalent' in eq_proved, '`equivalent` has no proved body'
        callees = callees_of(eq_defs['equivalent'][1]) - SPEC_PRIMITIVES
        assert callees == {KERNEL_A, KERNEL_B}, 'callees of equivalent differ from the two kernels: ' + ', '.join(sorted(callees ^ {KERNEL_A, KERNEL_B}))
        status['call_closure']['equiv'] = {'equivalent': 'proved body', KERNEL_A: 'kernel proved in unit neon, contract identical',
                                           KERNEL_B: 'kernel proved in unit fma3, contract identical'}
        status['gates']['call_closure'] = True

        # ---- non-emptiness witnesses
        status['witness_axioms'] = {}
        for w in ('fma3', 'neon', 'bridge'):
            text = (run / 'logs' / ('coqc-Witness-' + w + '.log')).read_text()
            names = gates.axiom_names(text)
            bad = sorted(n for n in names if not any(a == n or a.endswith('.' + n) for a in allowed))
            assert not bad, 'Witness %s uses axioms outside the allowlist: %s' % (w, ', '.join(bad))
            status['witness_axioms'][w] = sorted(names)
        status['gates']['nonemptiness_witness'] = True

        status['passed'] = not reuse and not args.update_lowered
    except BaseException as error:
        kill_all()
        status['failure'] = str(error)[-3000:]
        raise
    finally:
        (run / 'status.json').write_text(json.dumps(status, indent=2) + '\n')
        print(json.dumps({'passed': status['passed'], 'gates': status['gates']}), flush=True)
    return 0 if status['passed'] else 1


if __name__ == '__main__':
    sys.exit(main())
