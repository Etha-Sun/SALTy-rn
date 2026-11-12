#!/usr/bin/env python3
"""The only final entry of the f32-vexp package (E3-03): NEON `xnn_f32_vexp_ukernel__neon_rational_3_2_div_u16` (A) versus
FMA3 `xnn_f32_vexp_ukernel__fma3_rational_3_2_div_u32` (B).

  python3 proof/check.py --jobs 32 --run-dir <empty dir>

Results of the package (REPORT.md):
  * ORIGINAL A and B are NOT equivalent: they differ exactly on NaN inputs (A: NaN, B: +0.0; x86 max_ps/min_ps return the second
    operand on NaN).  This is reproduced here ON THE ORIGINAL KERNELS (gate original_inequivalence: C/QEMU level, 2^32 inputs) and
    proved at lane level (bridge/ExpBridge.v: exp_lane_nan_counterexample).
  * Conditional result: A == B_fixed (B with the clamp operands swapped, variants/b_fixed.patch, [VEKTO-V-候选]) on all inputs
    (whole-kernel QCP proofs of A, B_fixed and `equivalent`, spec.c).

Three programs are verified in QCP (everything is rebuilt in the fresh run directory):
  neon    A, rule tool (--isa neon --preprocessed, config-neon-xc.json), annotated (comments only), whole-kernel QCP.
  fma3    B_fixed = original B + variants/b_fixed.patch (regenerated here), rule tool (--isa x86 --preprocessed), annotated, QCP.
  equiv   spec.c `equivalent` over the two kernel contracts (proof/bridge/bridge.c), QCP.
Gates (all in status.json):
  identity, lowering, qcp_goals_match_lowered, contracts_match (bridge contract == proved kernel contract, normalised, with name and
  signature; spec.c `equivalent` == bridge; intrinsic declarations == shared contract library), b1_scan, compile,
  print_assumptions (every VC_Correct field of the three units + bridge theorems against proof/assumptions-allowlist.txt),
  intrinsic_difftest (lane functions vs real instructions, RE-RUN here; x86 list functions RE-RUN; records and counts = ledger),
  original_inequivalence (original kernels, exhaustive 2^32), call_closure, nonemptiness_witness.
Exit code: 0 = all gates pass; 1 = a gate failed.  Development flags (--update-lowered, --dev-*) make `passed` false."""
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
import witness  # noqa: E402

SPEC_PRIMITIVES = {'qcp_assert'}
PRLIMIT_COQC = 34359738368
PRLIMIT_QCP = 103079215104
ZIG = 'research/sol-pipeline-comparison-20261030/tools/ziglang/zig'
QEMU_AARCH64 = 'research/sol-pipeline-comparison-20261030/tools/qemu-aarch64-static'
KERNEL_A = 'xnn_f32_vexp_ukernel__neon_rational_3_2_div_u16'
KERNEL_B = 'xnn_f32_vexp_ukernel__fma3_rational_3_2_div_u32'
SRC_A = 'impl/src/f32-vexp/gen/f32-vexp-neon-rational-3-2-div.c'
SRC_B = 'impl/src/f32-vexp/gen/f32-vexp-fma3-rational-3-2-div.c'
SRC_B_FIXED = 'variants/fixed/f32-vexp-fma3-rational-3-2-div.fixed.c'
PATCH_B = 'variants/b_fixed.patch'
TOOL_CONFIG_A = 'tools-vendor/rvv_ptr_lower/config-neon-xc.json'
# logical name -> directory under run/coq
LOGIC = {'AvxShim': 'AvxShim', 'VektoSpec': 'spec', 'VektoBridge': 'bridge', 'E3Unit': 'unit'}
DIR_NS = {d: ns for ns, d in LOGIC.items()}
QCP_TIMEOUT = {'neon': 14400, 'fma3': 7200, 'equiv': 7200}
CHUNKS = {'neon': 128, 'fma3': 64}
# unit name (QCP input file stem) / chunk prefix / strategy module of each program
UNITS = {'neon': dict(unit='a_unit', prefix='ka_', strategy='CheckedAvxArray', strat_goal='avx_array_strategy_goal',
                      strat_proof='avx_array_strategy_proof'),
         'fma3': dict(unit='b_unit', prefix='kb_', strategy='CheckedX86ExpArray', strat_goal='x86_exp_array_strategy_goal',
                      strat_proof='x86_exp_array_strategy_proof'),
         'equiv': dict(unit='e_unit', prefix='', strategy='CheckedX86ExpArray', strat_goal='x86_exp_array_strategy_goal',
                       strat_proof='x86_exp_array_strategy_proof')}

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
    """whitespace-only normalisation: runs of white space -> one blank, blanks next to punctuation removed (the token sequence is unchanged)"""
    return re.sub(r'\s*([^\w\s])\s*', r'\1', re.sub(r'\s+', ' ', text).strip())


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


def final_text(info, fields, modules):
    """Final.v of a unit: Module Checked : VC_Correct = strategy proofs + all proof modules; Print Assumptions of every field."""
    unit = info['unit']
    lines = ['From E3Unit Require Import %s %s.' % (unit + '_goal', ' '.join(modules)),
             'From AvxShim Require Import %s.' % info['strat_proof'],
             'Module Checked : VC_Correct.',
             '  Include %s.' % info['strategy']]
    lines += ['  Include %s.' % m for m in modules]
    lines.append('End Checked.')
    lines += ['Print Assumptions Checked.%s.' % f for f in fields]
    return '\n'.join(lines) + '\n'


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
    parser.add_argument('--dev-gates-only', action='store_true',
                        help='Development only (result is never "passed"): evaluate the final gates on an already populated run directory (no tasks are run)')
    parser.add_argument('--dev-skip', default='',
                        help='Development only (result is never "passed"): comma list of neon,fma3,equiv,difftest,orig,identity; do not schedule / check these parts')
    args = parser.parse_args()
    assert args.jobs > 0
    reuse = {x for x in args.dev_reuse_qcp.split(',') if x}
    skip = {x for x in args.dev_skip.split(',') if x}
    config = json.loads(Path(os.environ['QCP_COQ_FLAGS']).read_text())
    ledger = json.loads((PKG / 'ledger.json').read_text())
    root = next((p for p in PKG.parents if (p / 'benchmark/XNNPACK/src').is_dir() and (p / 'tools/rvv_ptr_lower').is_dir()), None)
    assert root, 'Cannot find benchmark/XNNPACK in an ancestor of the package'
    xnn = root / 'benchmark/XNNPACK'
    if args.run_dir:
        run = args.run_dir.resolve()
        run.mkdir(parents=True, exist_ok=True)
        assert args.dev_gates_only or not any(run.iterdir()), 'Run directory must be empty'
    else:
        (PKG / '.build').mkdir(exist_ok=True)
        run = Path(tempfile.mkdtemp(prefix='run-', dir=PKG / '.build'))
    print('Run:', run, flush=True)
    records = []
    status = {'passed': False, 'run_directory': str(run), 'package': str(PKG), 'parallel_jobs': args.jobs,
              'command_line': [sys.executable] + sys.argv, 'dev_reuse_qcp': sorted(reuse), 'dev_skip': sorted(skip),
              'update_lowered': args.update_lowered, 'gates': {}, 'records': records}
    lock = threading.Lock()
    procs = set()
    aborting = threading.Event()
    flags = config['flags']
    zig_cache = run / 'zig-cache'
    env_zig = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(zig_cache), ZIG_LOCAL_CACHE_DIR=str(zig_cache))
    (run / 'logs').mkdir(exist_ok=True)

    def kill_all(_name=None):
        aborting.set()
        with lock:
            for p in list(procs):
                try:
                    os.killpg(p.pid, signal.SIGKILL)
                except OSError:
                    pass

    sched = Sched(args.jobs, kill_all)

    def execute(command, label, timeout=300, cwd=None, limit=0, env=None, stdout=None, check=True):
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
        if code and check:
            raise RuntimeError(label + ' failed (rc=%d):\n' % code + log.read_text()[-3000:])
        return code

    coq = run / 'coq'
    extra = []
    for ns, d in LOGIC.items():
        (coq / d).mkdir(parents=True, exist_ok=True)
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
    parts = {}   # unit key -> dict of paths
    strategy_bin = Path(shutil.which('qcp')).resolve().parent / 'StrategyCheck'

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

    def run_qcp(name, inp, qdir, slp):
        if name in reuse:
            for p in (low / name / 'qcp').iterdir():
                shutil.copyfile(p, qdir / p.name)
            return
        execute(['qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info', '--input-file=' + str(inp),
                 '--coq-output-dir=' + str(qdir), '--coq-logic-path=E3Unit', '-slp', *slp], name + '-qcp', QCP_TIMEOUT[name],
                limit=PRLIMIT_QCP)

    def run_strategy(name, strategies, sdir, slp=()):
        execute([strategy_bin, '--arch=64', '--endian=little', '--no-exec-info', '--input-file=' + str(strategies),
                 '--coq-output-dir=' + str(sdir), '--coq-logic-path=AvxShim', *(['-slp', *slp] if slp else [])],
                name + '-strategy-check')

    def register_unit_proofs(key, qdir, gen_dir):
        """generate proof modules (gen_proofs.py), register their compilation, and the Final.v with Print Assumptions"""
        info = UNITS[key]
        kind = 'x86' if key == 'fma3' else key
        gen_dir.mkdir(parents=True)
        label = key + '-genproof'
        execute([sys.executable, PKG / 'proof/gen/gen_proofs.py', kind, info['unit'], qdir, gen_dir, CHUNKS.get(key, 1), info['prefix']],
                label, 900)
        modules = json.loads((run / 'logs' / (label + '.log')).read_text().strip().splitlines()[-1])
        for m in modules:
            copy_coq(gen_dir / (m + '.v'), 'unit')
        for m in modules:
            add_coq('unit', m + '.v', 60 if m.startswith(info['prefix'] or 'zz') else 40, check_forbidden=True)
        goal_text = (qdir / (info['unit'] + '_goal.v')).read_text()
        strat_text = (parts[key]['strat']).read_text()
        fields = vc_fields(goal_text, strat_text)
        (coq / 'unit' / (info['unit'] + '_final.v')).write_text(final_text(info, fields, modules))
        add_coq('unit', info['unit'] + '_final.v', 5, check_forbidden=False)
        parts[key]['fields'] = fields
        parts[key]['modules'] = modules
        status.setdefault('proof_files', {})[key] = {'modules': len(modules), 'fields': len(fields)}

    # ------------------------------------------------------------------ front A (NEON)
    def front_neon():
        base = run / 'neon'
        pp, lower, udir, qdir, sdir = (base / d for d in ('pp', 'lower', 'unit', 'qcp', 'strategy'))
        for d in (pp, lower, udir, qdir, sdir):
            d.mkdir(parents=True)
        (base / 'unitA_src.c').write_text('#include "impl/src/f32-vexp/gen/f32-vexp-neon-rational-3-2-div.c"\n')
        execute(['gcc', '-E', '-P', '-CC', '-nostdinc', '-D__aarch64__', '-D__ARM_NEON=1', '-D__ARM_FEATURE_FMA=1',
                 '-I', PKG / 'shim/neon', '-I', PKG / 'contracts/neon', '-I', xnn, '-I', PKG, base / 'unitA_src.c',
                 '-o', pp / 'unitA_exp.c'], 'neon-preprocess', 120)
        compare(pp / 'unitA_exp.c', low / 'neon/pp/unitA_exp.c', 'neon preprocessed unit')
        execute([sys.executable, '-I', tool, pp / 'unitA_exp.c', '--out-dir', lower, '--isa', 'neon', '--preprocessed',
                 '--entry', KERNEL_A, '--config', PKG / TOOL_CONFIG_A], 'neon-lower', 900, env=env_zig)
        compare_dir(lower, low / 'neon/lower', 'neon rule-tool output')
        execute([sys.executable, PKG / 'proof/annotations/gen_patches_a_xc.py', lower / 'unitA_exp.normalized.c', udir], 'neon-annotate', 300)
        assert (udir / 'qcpo_neon_f32.h').read_bytes() == (PKG / 'contracts/neon/qcpo_neon_f32.h').read_bytes(), \
            'generated NEON contract library differs from contracts/neon/qcpo_neon_f32.h'
        execute(['gcc', '-E', '-P', '-CC', '-nostdinc', udir / 'unit_ann.c', '-o', udir / 'a_unit.c'], 'neon-preprocess-unit', 120, cwd=udir)
        compare_dir(udir, low / 'neon/unit', 'neon annotated unit')
        run_qcp('neon', udir / 'a_unit.c', qdir, [PKG / 'proof/c/AvxShim', 'AvxShim'])
        compare_dir(qdir, low / 'neon/qcp', 'neon QCP output')
        run_strategy('neon', PKG / 'proof/c/AvxShim/avx_array.strategies', sdir, [PKG / 'proof/c/AvxShim', 'AvxShim'])
        compare(sdir / 'avx_array_strategy_goal.v', low / 'neon/strategy/avx_array_strategy_goal.v', 'neon strategy goal')
        parts['neon'] = dict(unit=udir, qcp=qdir, goal=qdir / 'a_unit_goal.v', strat=sdir / 'avx_array_strategy_goal.v', flat=udir / 'a_unit.c',
                             ann=udir / 'unit_ann.c')
        copy_coq(sdir / 'avx_array_strategy_goal.v', 'AvxShim')
        copy_coq(qdir / 'a_unit_goal.v', 'unit')
        add_coq('AvxShim', 'avx_array_strategy_goal.v', 20, check_forbidden=False)
        add_coq('unit', 'a_unit_goal.v', 80, check_forbidden=False)
        register_unit_proofs('neon', qdir, base / 'proofs')

    # ------------------------------------------------------------------ front B (FMA3, B_fixed)
    def front_fma3():
        base = run / 'fma3'
        pp, lower, udir, qdir, sdir = (base / d for d in ('pp', 'lower', 'unit', 'qcp', 'strategy'))
        for d in (pp, lower, udir, qdir, sdir):
            d.mkdir(parents=True)
        # B_fixed = original B + the patch (the variant file in variants/ is checked against the regeneration)
        execute(['patch', '-o', base / 'b_fixed.c', PKG / SRC_B, PKG / PATCH_B], 'fma3-patch', 60)
        assert (base / 'b_fixed.c').read_bytes() == (PKG / SRC_B_FIXED).read_bytes(), \
            'variants/fixed is not impl B + variants/b_fixed.patch'
        execute(['gcc', '-E', '-P', '-CC', '-nostdinc', '-mavx', '-mfma', '-I', PKG / 'shim/x86', '-I', xnn, PKG / SRC_B_FIXED,
                 '-o', pp / 'unitB_exp.c'], 'fma3-preprocess', 120)
        compare(pp / 'unitB_exp.c', low / 'fma3/pp/unitB_exp.c', 'fma3 preprocessed unit')
        execute([sys.executable, '-I', tool, pp / 'unitB_exp.c', '--out-dir', lower, '--isa', 'x86', '--preprocessed', '--entry', KERNEL_B],
                'fma3-lower', 900, env=env_zig)
        compare_dir(lower, low / 'fma3/lower', 'fma3 rule-tool output')
        execute([sys.executable, PKG / 'proof/annotations/gen_patches_b_x86.py', lower / 'unitB_exp.normalized.c', udir],
                'fma3-annotate', 300, env=dict(os.environ, X86_VALUES='x86_exp_fixed_values'))
        execute(['gcc', '-E', '-P', '-CC', '-nostdinc', udir / 'unit_ann.c', '-o', udir / 'b_unit.c'], 'fma3-preprocess-unit', 120, cwd=udir)
        compare_dir(udir, low / 'fma3/unit', 'fma3 annotated unit')
        run_qcp('fma3', udir / 'b_unit.c', qdir, [PKG / 'proof/c/AvxShim', 'AvxShim'])
        compare_dir(qdir, low / 'fma3/qcp', 'fma3 QCP output')
        run_strategy('fma3', PKG / 'proof/c/AvxShim/x86_exp_array.strategies', sdir)
        compare(sdir / 'x86_exp_array_strategy_goal.v', low / 'fma3/strategy/x86_exp_array_strategy_goal.v', 'fma3 strategy goal')
        parts['fma3'] = dict(unit=udir, qcp=qdir, goal=qdir / 'b_unit_goal.v', strat=sdir / 'x86_exp_array_strategy_goal.v', flat=udir / 'b_unit.c',
                             ann=udir / 'unit_ann.c')
        copy_coq(sdir / 'x86_exp_array_strategy_goal.v', 'AvxShim')
        copy_coq(qdir / 'b_unit_goal.v', 'unit')
        add_coq('AvxShim', 'x86_exp_array_strategy_goal.v', 20, check_forbidden=False)
        add_coq('unit', 'b_unit_goal.v', 80, check_forbidden=False)
        register_unit_proofs('fma3', qdir, base / 'proofs')

    # ------------------------------------------------------------------ front E (equivalent)
    def front_equiv():
        base = run / 'equiv'
        qdir = base / 'qcp'
        qdir.mkdir(parents=True)
        shutil.copyfile(PKG / 'proof/bridge/bridge.c', base / 'e_unit.c')
        run_qcp('equiv', base / 'e_unit.c', qdir, [PKG / 'proof/c/AvxShim', 'AvxShim'])
        compare_dir(qdir, low / 'equiv/qcp', 'equivalent QCP output')
        parts['equiv'] = dict(qcp=qdir, goal=qdir / 'e_unit_goal.v', flat=base / 'e_unit.c',
                              strat=run / 'fma3/strategy/x86_exp_array_strategy_goal.v')
        copy_coq(qdir / 'e_unit_goal.v', 'unit')
        add_coq('unit', 'e_unit_goal.v', 80, check_forbidden=False)
        # the strategy goal of the x86 array strategies (also used by `equivalent`) is produced by the fma3 front; wait for it
        if 'fma3' in skip:
            parts['equiv']['strat'] = low / 'fma3/strategy/x86_exp_array_strategy_goal.v'
        while not parts['equiv']['strat'].is_file():
            if aborting.is_set():
                raise RuntimeError('aborted')
            time.sleep(2)
        register_unit_proofs('equiv', qdir, base / 'proofs')

    # ------------------------------------------------------------------ libraries
    def register_libraries():
        items = []
        for sub in ('lanes/LaneBase.v', 'lanes/X86Lists.v', 'lanes/X86ListsExp.v', 'X86Lanes.v', 'X86LanesExp.v', 'X86LanesExpFixed.v',
                    'X86Model.v', 'x86_exp_array_strategy_proof.v'):
            items.append((PKG / 'contracts/x86' / sub, 'AvxShim', None))
        for sub in ('NeonLanes.v', 'NeonLanesExp.v'):
            items.append((PKG / 'contracts/neon' / sub, 'AvxShim', None))
        items.append((PKG / 'spec/observation.v', 'spec', 'Observation.v'))
        items += [(p, 'AvxShim', None) for p in sorted((PKG / 'proof/coq/AvxShim').glob('*.v'))]
        items += [(p, 'bridge', None) for p in sorted((PKG / 'proof/bridge').glob('*.v'))]
        for src, dkey, dst in items:
            copy_coq(src, dkey, dst)
        for dkey in ('AvxShim', 'spec', 'bridge'):
            for p in sorted((coq / dkey).glob('*.v')):
                if p.name not in ('avx_array_strategy_goal.v', 'x86_exp_array_strategy_goal.v'):
                    add_coq(dkey, p.name, 30)

    # ------------------------------------------------------------------ difftests
    dt = run / 'difftest'
    dt.mkdir(exist_ok=True)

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
                    execute(['gcc', '-O1', '-mavx2', '-mfma', '-ffp-contract=off', PKG / 'difftest/x86_lanes.c', '-o', dt / 'x86_lanes'],
                            'dt-x86-build', 300)
                    execute([dt / 'x86_lanes', '20000'], 'dt-x86-run', 3600, stdout=out)
            sched.add('dt:%s-records' % mode, [], rec, 15)

            def cmp(mode=mode, out=out):
                env = dict(os.environ, VEKTO_LIB=str(coq / 'AvxShim'), VEKTO_TMP=str(dt))
                execute([sys.executable, PKG / 'difftest/lane_dt_par.py', mode, out, dt / ('lane_dt_%s.result.json' % mode), '8'],
                        'dt-%s-lanes-coq' % mode, 7200, env=env)
            libs = ['coq:AvxShim.NeonLanes', 'coq:AvxShim.NeonLanesExp'] if mode == 'neon' else \
                ['coq:AvxShim.X86Lanes', 'coq:AvxShim.X86LanesExp']
            sched.add('dt:%s-lanes' % mode, ['dt:%s-records' % mode, *libs], cmp, 15)

        def avx_lists(tag, source, gen_script, data, check, includes, deps):
            def go():
                d = dt / ('avxlist_' + tag)
                d.mkdir()
                cdir = PKG / 'contracts/x86/difftest'
                execute([sys.executable, cdir / 'gen_pool.py', d / 'pool.bin'], 'dt-avx-%s-pool' % tag, 120)
                execute(['gcc', '-O2', '-mavx', '-mfma', '-ffp-contract=off', *includes, cdir / source, '-o', d / 'bin'],
                        'dt-avx-%s-build' % tag, 300)
                execute([d / 'bin', d / 'pool.bin'], 'dt-avx-%s-run' % tag, 900, stdout=d / 'out.txt')
                execute([sys.executable, cdir / gen_script, d / 'out.txt', d], 'dt-avx-%s-gen' % tag, 600)
                shutil.copyfile(d / (data + '.v'), coq / 'AvxShim' / (data + '.v'))
                shutil.copyfile(d / (check + '.v'), coq / 'AvxShim' / (check + '.v'))
                sched.add('coq:AvxShim.' + data, [], lambda: coqc('AvxShim', data + '.v'), 15)
                sched.add('coq:AvxShim.' + check, ['coq:AvxShim.' + data, *deps], lambda: coqc('AvxShim', check + '.v'), 15)
            sched.add('dt:avx-%s-gen' % tag, [], go, 15)

        base_deps = ['coq:AvxShim.X86Lists', 'coq:AvxShim.X86Lanes', 'coq:AvxShim.LaneBase', 'coq:AvxShim.AvxModel']
        avx_lists('w13', 'avx_dt.c', 'gen_coq.py', 'DiffData', 'DiffCheck', [], base_deps)
        avx_lists('exp', 'avx_dt_exp.c', 'gen_coq_exp.py', 'DiffDataExp', 'DiffCheckExp', ['-I', xnn, '-I', PKG],
                  base_deps + ['coq:AvxShim.X86ListsExp', 'coq:AvxShim.X86LanesExp', 'coq:AvxShim.X86Model'])

        def original_inequivalence():
            # Execution-level reproduction of the ORIGINAL inequivalence, on the unmodified impl/ sources (A under qemu-aarch64,
            # B natively), over all 2^32 float inputs; B_fixed (impl B + variants/b_fixed.patch) is run alongside.
            d = dt / 'orig'
            d.mkdir()
            inc = ['-I', PKG, '-I', xnn, '-I', xnn / 'include', '-I', PKG / 'tools-vendor/rvv_ptr_lower/stub-include']
            execute(['gcc', '-O2', '-mavx', '-mfma', '-mf16c', '-ffp-contract=off', '-DTARGET_FMA3', *inc, PKG / 'difftest/harness.c',
                     '-o', d / 'h_fma3', '-lm'], 'orig-build-fma3', 600)
            execute(['gcc', '-O2', '-mavx', '-mfma', '-mf16c', '-ffp-contract=off', '-DTARGET_FMA3_FIXED', *inc, PKG / 'difftest/harness.c',
                     '-o', d / 'h_fixed', '-lm'], 'orig-build-fixed', 600)
            execute([root / ZIG, 'cc', '-target', 'aarch64-linux-musl', '-O2', '-ffp-contract=off', '-static', '-DTARGET_NEON', *inc,
                     PKG / 'difftest/harness.c', '-o', d / 'h_neon', '-lm'], 'orig-build-neon', 600, env=env_zig)
            execute(['gcc', '-O2', '-mavx', '-mfma', '-mf16c', '-ffp-contract=off', *inc, PKG / 'difftest/nan_probe.c', '-o', d / 'np_fma3'],
                    'orig-nanprobe-build-fma3', 300)
            execute([root / ZIG, 'cc', '-target', 'aarch64-linux-musl', '-O2', '-ffp-contract=off', '-static', '-DTARGET_NEON', *inc,
                     PKG / 'difftest/nan_probe.c', '-o', d / 'np_neon', '-lm'], 'orig-nanprobe-build-neon', 600, env=env_zig)
            # (1) NaN probe: single calls of the two ORIGINAL kernels
            execute([d / 'np_fma3'], 'orig-nanprobe-fma3', 60, stdout=d / 'np_fma3.txt')
            execute([root / QEMU_AARCH64, d / 'np_neon'], 'orig-nanprobe-neon', 300, stdout=d / 'np_neon.txt')
            pa = dict(re.findall(r'in ([0-9a-f]{8}) -> out ([0-9a-f]{8})', (d / 'np_neon.txt').read_text()))
            pb = dict(re.findall(r'in ([0-9a-f]{8}) -> out ([0-9a-f]{8})', (d / 'np_fma3.txt').read_text()))
            assert set(pa) == set(pb) and len(pa) >= 11

            def is_nan(h):
                v = int(h, 16)
                return (v & 0x7f800000) == 0x7f800000 and (v & 0x007fffff) != 0
            nan_in = [h for h in pa if is_nan(h)]
            assert nan_in, 'no NaN inputs in the probe'
            for h in nan_in:
                assert is_nan(pa[h]), 'NEON A did not return NaN for NaN input ' + h
                assert pb[h] == '00000000', 'original FMA3 B did not return +0.0 for NaN input ' + h
            for h in pa:
                if not is_nan(h):
                    assert pa[h] == pb[h], 'A and B differ on the non-NaN probe input ' + h
            # (2) exhaustive 2^32: 4096 chunks of 2^20 inputs in 32 jobs, modes exh / exhmix
            res = {}
            jobs = []
            for m in ('exh', 'exhmix'):
                for s in range(32):
                    lo, hi = s * 128, s * 128 + 127
                    for tname, cmd in (('fma3', [d / 'h_fma3']), ('fixed', [d / 'h_fixed']), ('neon', [root / QEMU_AARCH64, d / 'h_neon'])):
                        jobs.append((m, tname, s, cmd + [m, str(lo), str(hi)]))

            def one(j):
                m, tname, s, cmd = j
                r = subprocess.run(list(map(str, cmd)), capture_output=True, text=True, timeout=7200)
                assert r.returncode == 0, 'exhaustive harness failed: %r' % (cmd,)
                (d / ('%s.%s.%d.txt' % (m, tname, s))).write_text(r.stdout)
                return j, r.stdout
            with ThreadPoolExecutor(min(args.jobs, 32)) as ex:
                for j, outp in ex.map(one, jobs):
                    res.setdefault((j[0], j[1]), {})[j[2]] = outp
            summary = {}
            for m in ('exh', 'exhmix'):
                rows = {t: [ln.split() for s in range(32) for ln in res[(m, t)][s].splitlines()] for t in ('fma3', 'fixed', 'neon')}
                assert len(rows['fma3']) == len(rows['neon']) == len(rows['fixed']) == 4096, 'unexpected number of chunk rows'
                dn = sum(1 for a, b in zip(rows['fma3'], rows['neon']) if a[4] != b[4])
                dq = sum(1 for a, b in zip(rows['fma3'], rows['neon']) if a[5] != b[5] or a[6] != b[6])
                fixed_same = rows['fixed'] == rows['neon']
                summary[m] = {'chunks': 4096, 'differ_non_nan_inputs': dn, 'differ_nan_inputs': dq, 'fixed_vs_neon_all_columns_identical': fixed_same}
                assert dn == 0, m + ': original A and B differ on non-NaN inputs'
                assert dq > 0, m + ': original A and B do not differ on NaN inputs (counterexample not reproduced)'
                assert fixed_same, m + ': B_fixed and NEON A differ'
            status['original_inequivalence'] = {
                'nan_probe': {h: {'neon_A': pa[h], 'fma3_B_original': pb[h]} for h in nan_in}, 'exhaustive_2^32': summary,
                'summary': 'ORIGINAL A and B differ exactly on NaN inputs (A: NaN, B: +0.0); all non-NaN inputs agree; B_fixed == A on all 2^32 inputs'}
        sched.add('orig:inequivalence', [], original_inequivalence, 15)

    # ------------------------------------------------------------------ witnesses
    def register_witnesses():
        def build(which, key):
            path, statement = witness.build(PKG, run, parts[key]['goal'], which)
            status.setdefault('witness_statement', {})[which] = statement
            deps = {'coq:' + m for m in coq_requires(path.read_text())} | {'coq:AvxShim.AvxModel'}
            sched.add('witness:%s' % which, deps,
                      lambda: execute([flags[0], *flags[1:], '-no-glob', *extra, '-Q', str(run / 'witness' / which), 'VexpWitness', 'Witness.v'],
                                      'coqc-Witness-' + which, 3600, cwd=run / 'witness' / which, limit=PRLIMIT_COQC), 25)
        return build

    witness_build = register_witnesses()

    try:
        # ---- identity
        if 'identity' not in skip:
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
        if args.dev_gates_only:
            for key, sub, unit_name, sname in (('neon', 'neon', 'a_unit', 'avx_array_strategy_goal.v'), ('fma3', 'fma3', 'b_unit', 'x86_exp_array_strategy_goal.v'),
                                              ('equiv', 'equiv', 'e_unit', None)):
                base = run / sub
                if key == 'equiv':
                    parts[key] = dict(qcp=base / 'qcp', goal=base / 'qcp/e_unit_goal.v', flat=base / 'e_unit.c', strat=run / 'fma3/strategy/x86_exp_array_strategy_goal.v')
                else:
                    parts[key] = dict(unit=base / 'unit', qcp=base / 'qcp', goal=base / 'qcp' / (unit_name + '_goal.v'), strat=base / 'strategy' / sname,
                                      flat=base / 'unit' / (unit_name + '.c'), ann=base / 'unit/unit_ann.c')
                parts[key]['fields'] = vc_fields(parts[key]['goal'].read_text(), parts[key]['strat'].read_text())
            status['original_inequivalence'] = json.loads((run / 'status.json').read_text()).get('original_inequivalence')
        else:
            register_libraries()

            def with_witness(front, which_list):
                def go():
                    front()
                    for which, key in which_list:
                        witness_build(which, key)
                return go
            if 'neon' not in skip:
                sched.add('front:neon', [], with_witness(front_neon, [('neon', 'neon')]), 100)
            if 'fma3' not in skip:
                sched.add('front:fma3', [], with_witness(front_fma3, [('fma3', 'fma3')]), 90)
            if 'equiv' not in skip:
                sched.add('front:equiv', [], with_witness(front_equiv, [('bridge', 'equiv')]), 80)
            if 'difftest' not in skip:
                difftests()
                if 'orig' in skip:
                    del sched.tasks['orig:inequivalence']
            sched.run()
            if skip:
                print('dev-skip: scheduler finished; later gates not evaluated', flush=True)
                return 2
        status['gates']['lowering'] = True
        status['gates']['qcp_goals_match_lowered'] = True

        # ---- contracts of the bridge = contracts of the proved kernels; spec.c equivalent = bridge; intrinsic declarations = shared library
        bridge_text = (PKG / 'proof/bridge/bridge.c').read_text()
        identical = {}
        for unit, kernel in (('neon', KERNEL_A), ('fma3', KERNEL_B)):
            a = kernel_contract(parts[unit]['flat'].read_text(), kernel)
            b = kernel_contract(bridge_text, kernel)
            assert a == b, 'bridge contract differs from the proved kernel contract: ' + kernel
            identical[kernel] = a
        status['contracts_match'] = sorted(identical)
        regenerated = run / 'bridge_regenerated.c'
        execute([sys.executable, PKG / 'proof/lib/gen_equiv_unit.py', parts['neon']['ann'], parts['fma3']['ann'], PKG / 'spec.c', regenerated],
                'bridge-regenerate', 60)
        assert regenerated.read_bytes() == (PKG / 'proof/bridge/bridge.c').read_bytes(), \
            'proof/bridge/bridge.c is not generated from spec.c and the two kernel units'
        spec_text = (PKG / 'spec.c').read_text()
        assert squash(spec_text[spec_text.index('void equivalent('):]) == squash(bridge_text[bridge_text.index('void equivalent('):]), \
            '`equivalent` of spec.c differs from the bridge unit'
        libs = {'neon': [PKG / 'contracts/neon/arm_neon.h', PKG / 'contracts/neon/qcpo_neon_f32.h'],
                'fma3': [PKG / 'contracts/x86/decls.h']}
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
        assert not any(n.endswith('addr_of_arrow_field_inv') for n in allowed), 'forbidden axiom in the allowlist'
        status['assumptions'] = {}
        for key in ('neon', 'fma3', 'equiv'):
            info = UNITS[key]
            fields = parts[key]['fields']
            final_path = coq / 'unit' / (info['unit'] + '_final.v')
            log_text = (run / 'logs' / ('coqc-unit-%s_final.v.log' % info['unit'])).read_text()
            printed = re.findall(r'(?m)^Print Assumptions Checked\.(\w+)\.', final_path.read_text())
            assert sorted(printed) == sorted(fields), '%s: Final.v prints %d fields, VC_Correct has %d' % (key, len(printed), len(fields))
            blocks = re.split(r'(?m)^(?=Closed under the global context|Axioms:)', log_text)
            blocks = [b for b in blocks if b.startswith(('Closed under', 'Axioms:'))]
            assert len(blocks) == len(printed), '%s: Print Assumptions output blocks %d != %d' % (key, len(blocks), len(printed))
            seen = {}
            for b in blocks:
                for n in gates.axiom_names(b):
                    seen[n] = seen.get(n, 0) + 1
            unknown = sorted(set(seen) - set(allowed))
            assert not unknown, key + ': axioms outside the allowlist: ' + ', '.join(unknown)
            assert not any(n.endswith('addr_of_arrow_field_inv') for n in seen), key + ': forbidden axiom addr_of_arrow_field_inv'
            status['assumptions'][key] = {'obligations': len(printed), 'axioms_used': dict(sorted(seen.items()))}
        # bridge theorems (lane level: exp_lane_bridge, exp_lane_nan_counterexample, ...) print their assumptions in ExpAssume.v
        text = (run / 'logs/coqc-bridge-ExpAssume.v.log').read_text()
        blocks = [b for b in re.split(r'(?m)^(?=Closed under the global context|Axioms:)', text) if b.startswith(('Closed under', 'Axioms:'))]
        assert len(blocks) == 4, 'ExpAssume.v prints 4 Print Assumptions blocks'
        names = set().union(*(gates.axiom_names(b) for b in blocks))
        unknown = sorted(n for n in names if n not in allowed and not any(a.endswith('.' + n) for a in allowed))
        assert not unknown, 'bridge theorems: axioms outside the allowlist: ' + ', '.join(unknown)
        status['assumptions']['bridge_theorems'] = sorted(names)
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
        for tag, ledger_key, check in (('w13', 'x86_lists', 'DiffCheck'), ('exp', 'x86_lists_exp', 'DiffCheckExp')):
            summary = json.loads((dt / ('avxlist_' + tag) / 'difftest-summary.json').read_text())
            want = ledger['difftest'][ledger_key]
            assert summary['sha256'] == want['records_sha256'], 'x86 list difftest records differ from ledger: ' + tag
            assert summary['cases'] == want['cases'], 'x86 list difftest case counts differ from ledger: ' + tag
            assert (coq / 'AvxShim' / (check + '.vo')).is_file(), 'x86 list difftest check did not compile: ' + tag
            status['difftest']['x86_lists_' + tag] = {'total_cases': summary['total_cases']}
        status['gates']['intrinsic_difftest'] = True
        assert status.get('original_inequivalence'), 'original inequivalence gate did not run'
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

        status['passed'] = not reuse and not skip and not args.update_lowered and not args.dev_gates_only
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
