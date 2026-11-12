#!/usr/bin/env python3
"""The only final entry of the f32-vlrelu package (E3-22, positive control): NEON (aarch64) f32-vlrelu-neon-u8 vs AVX f32-vlrelu-avx-u16.

  python3 proof/check.py --jobs 32 --run-dir <empty dir>

Everything is rebuilt in the fresh run directory.  Three programs are verified in QCP:
  avx     the AVX kernel (functional contract: output = lrelu_avx(input), lane model AvxLists)
  neon    the NEON kernel (functional contract: output = lrelu_neon(input), lane model NeonLists)
  bridge  spec.c `equivalent`: calls the two kernels through their contracts (proof/bridge/bridge.c) and states
          outputs_related(R1, R2); closed with LreluEquiv.lrelu_neon_avx_related.
Gates, in order:
  identity          impl/ == ledger sha256 == XNNPACK@867d5a34 original; XNNPACK headers, rule tool, trees (contract
                    libraries, shims, generators, Coq sources, witnesses) match ledger.json
  lowering          AVX: rvv_ptr_lower --isa x86 (X-C, default config) on the original source; NEON: zig cc aarch64 preprocessing
                    with the shim headers + rvv_ptr_lower --isa neon --preprocessed --config config-neon-xc.json (tool vendored,
                    sha-pinned); regenerates proof/lowered/<unit>/{pp,lower}
  unit              gen_unit*.py regenerates the annotated unit (token-identical to the tool output) = proof/lowered/<unit>/unit
  qcp               QCP symbolic execution regenerates the goal files = proof/lowered/<unit>/qcp; StrategyCheck likewise
  contracts_match   the contract of every kernel in proof/bridge/bridge.c is, after whitespace normalisation, the contract of
                    the proved kernel in its unit
  b1_scan           scan_goal.py on every goal file: no VC with a duplicate-address left-hand side (defect B1)
  compile           lanes, bridge, strategies, models, unit goals, per-witness proofs (genvc*.py), Final.v of each unit,
                    the bridge proof (Checked : VC_Correct)
  assumptions       Print Assumptions of every obligation of the three programs against proof/assumptions-allowlist.txt
  difftest          named lane functions vs the real instructions (AVX: gcc -mavx here; NEON: aarch64 intrinsics in QEMU); rerun inside this check, Coq data regenerated, counts = ledger
  call_closure      every callee has a proved body, or is an intrinsic of the shared contract library, or is the assert primitive;
                    every callee of `equivalent` is a proved kernel
  witness           non-emptiness of the Require of the AVX kernel, NEON kernel and `equivalent` contracts (concrete instances; the address
                    &(params->scalar.slope), opaque to QCP, is an existential ps)
Exit code: 0 = all gates pass and nothing missing; 3 = all gates pass but ledger.json lists missing items; 1 = a gate failed.
"""
import sys
sys.dont_write_bytecode = True
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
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
import genvc_neon  # noqa: E402

SPEC_PRIMITIVES = {'qcp_assert'}
BANNED_AXIOM = 'addr_of_arrow_field_inv'
PRLIMIT = 34359738368
ZIG = 'research/sol-pipeline-comparison-20261030/tools/ziglang/zig'

UNITS = {
    'avx': dict(
        kernels=['xnn_f32_vlrelu_ukernel__avx_u16'],
        source='impl/src/f32-vlrelu/gen/f32-vlrelu-avx-u16.c', ns='LreluAvxU', strat='lrelu_avx', model='LreluAvx',
        contracts='contracts/x86', pdir='proof/c/LreluAvx', strategies='lrelu_avx_array.strategies',
        gen_unit='gen_unit', genvc='genvc.py', isa='x86', tool_config=None, shim='proof/lib/shim/include'),
    'neon': dict(
        kernels=['xnn_f32_vlrelu_ukernel__neon_u8'],
        source='impl/src/f32-vlrelu/gen/f32-vlrelu-neon-u8.c', ns='LreluNeonU', strat='lrelu_neon', model='LreluNeon',
        contracts='contracts/neon', pdir='proof/c/LreluNeon', strategies='lrelu_neon_array.strategies',
        gen_unit='gen_unit_neon', genvc='genvc_neon.py', isa='neon', tool_config='tools-vendor/rvv_ptr_lower/config-neon-xc.json',
        shim='proof/lib/shim-neon/include'),
}
BRIDGE_NS = 'LreluBridgeU'
DIRS = {'lanes': 'X86Lanes', 'nlanes': 'NeonLanes', 'bridge': 'VlreluBridge', 'spec': 'VlreluSpec',
        'strat_avx': 'lrelu_avx', 'strat_neon': 'lrelu_neon', 'model_avx': 'LreluAvx', 'model_neon': 'LreluNeon',
        'unit_avx': 'LreluAvxU', 'unit_neon': 'LreluNeonU', 'unit_bridge': BRIDGE_NS}


def repo_root():
    for p in PKG.parents:
        if (p / 'benchmark/XNNPACK/src').is_dir() and (p / 'tools/rvv_ptr_lower').is_dir():
            return p
    sys.exit('Cannot find benchmark/XNNPACK in an ancestor of the package')


def squash(text):
    return re.sub(r'\s+', ' ', text).strip()


def kernel_contract(text, name):
    """Signature + contract annotation of the kernel `name` in `text` (up to the closing */ of its /*@ With ... */), squashed."""
    m = re.search(r'(?m)^void\s+' + name + r'\s*\(', text)
    assert m, 'kernel not found: ' + name
    start = text.index('/*@ With', m.end())
    assert ';' not in text[m.start():start], 'kernel signature is not a single declaration: ' + name
    return squash(text[m.start():text.index('*/', start) + 2])


def main():
    if not __debug__:
        raise RuntimeError('Run without Python -O; guards use assert.')
    parser = argparse.ArgumentParser()
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--run-dir', type=Path)
    args = parser.parse_args()
    assert args.jobs > 0
    config = json.loads(Path(os.environ['QCP_COQ_FLAGS']).read_text())
    ledger = json.loads((PKG / 'ledger.json').read_text())
    root = repo_root()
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
    status = {'command_line': [sys.executable] + sys.argv, 'passed': False, 'run_directory': str(run), 'package': str(PKG), 'parallel_jobs': args.jobs,
              'gates': {}, 'records': records}
    lock = threading.Lock()
    flags = config['flags']
    zig_cache = run / 'zig-cache'
    env_zig = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(zig_cache), ZIG_LOCAL_CACHE_DIR=str(zig_cache))

    def execute(command, label, timeout=300, cwd=None, limit=False, env=None):
        command = list(map(str, command))
        if limit:
            command = ['prlimit', '--as=%d' % PRLIMIT] + command
        started = time.monotonic()
        log = run / 'logs' / (label + '.log')
        log.parent.mkdir(exist_ok=True)
        with log.open('w') as output:
            result = subprocess.run(command, cwd=cwd or run, stdout=output, stderr=output, timeout=timeout, env=env)
        with lock:
            records.append({'label': label, 'command': command, 'exit_code': result.returncode,
                            'seconds': round(time.monotonic() - started, 2)})
        print(label, result.returncode, flush=True)
        if result.returncode:
            raise RuntimeError(label + ' failed:\n' + log.read_text()[-3000:])

    extra = []
    for d, ns in DIRS.items():
        extra += ['-Q', str(run / 'coq' / d), ns]

    def coqc(directory, name, label=None, timeout=7200, more=()):
        execute([flags[0], *flags[1:], *extra, *more, name], label or ('coqc-%s-%s' % (Path(directory).name, name)),
                timeout, cwd=directory, limit=True)

    def compare(fresh, checked, what):
        assert checked.is_file(), 'Missing lowered file: ' + str(checked)
        assert fresh.read_bytes() == checked.read_bytes(), what + ' drift: ' + str(checked)

    def parallel(function, items):
        with ThreadPoolExecutor(max_workers=max(1, min(args.jobs, len(items)))) as pool:
            for future in [pool.submit(function, item) for item in items]:
                future.result()

    low = PKG / 'proof/lowered'
    tool = PKG / 'tools-vendor/rvv_ptr_lower/rvv_ptr_lower.py'
    qcp_dirs = {}

    def front(name):
        """lowering, annotated unit, QCP goal and strategy goal of one kernel unit"""
        u = UNITS[name]
        base = run / name
        pp = base / 'pp'
        lower = base / 'lower'
        udir = base / 'unit'
        qdir = base / 'qcp'
        sdir = base / 'strategy'
        for d in (pp, lower, qdir, sdir):
            d.mkdir(parents=True)
        source = PKG / u['source']
        cmd = [sys.executable, '-I', tool, '--isa', u['isa']]
        if u['isa'] == 'x86':
            # repo tool v1.13, default config, the ORIGINAL source (real clang headers); the shim headers are used only after the
            # tool, to flatten its output for QCP
            execute(cmd + ['--out-dir', lower, source], name + '-lower', 600, env=env_zig)
            norm = lower / (source.stem + '.normalized.c')
        else:
            execute([root / ZIG, 'cc', '-target', 'aarch64-linux-musl', '-E', '-P', '-CC', '-nostdinc', '-I', PKG / u['shim'],
                     '-I', xnn, source, '-o', pp / 'unit.c'], name + '-preprocess', 300, env=env_zig)
            compare(pp / 'unit.c', low / name / 'pp/unit.c', name + ' preprocessed unit')
            cmd += ['--config', PKG / u['tool_config']]
            execute(cmd + ['--preprocessed', '--out-dir', lower, pp / 'unit.c'], name + '-lower', 600, env=env_zig)
            norm = lower / 'unit.normalized.c'
        produced = sorted(p.name for p in lower.iterdir())
        for f in produced:
            compare(lower / f, low / name / 'lower' / f, name + ' rule-tool output')
        assert produced == sorted(p.name for p in (low / name / 'lower').iterdir()), name + ': lowered file set differs'
        gen = __import__(u['gen_unit'])
        gen.generate(str(norm), str(PKG / u['contracts']), str(udir))
        assert gen.token_check(str(norm), str(udir / 'unit.c')), \
            name + ': annotated unit is not token-identical to the rule-tool output'
        flat_cmd = ['gcc', '-E', '-P', '-CC', '-nostdinc'] + (['-mavx', '-I', PKG / u['shim'], '-I', xnn] if u['isa'] == 'x86' else [])
        execute(flat_cmd + [udir / 'unit.c', '-o', udir / 'flat.c'], name + '-preprocess-unit', 120, cwd=udir)
        for f in ('unit.c', 'flat.c', 'frontend.h', 'decls.h'):
            compare(udir / f, low / name / 'unit' / f, name + ' annotated unit')
        execute(['qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info',
                 '--input-file=' + str(udir / 'flat.c'), '--coq-output-dir=' + str(qdir), '--coq-logic-path=' + u['ns'],
                 '-slp', str(PKG / u['pdir']), u['strat']], name + '-qcp', 7200)
        compare(qdir / 'flat_goal.v', low / name / 'qcp/flat_goal.v', name + ' QCP goal')
        strategy = Path(shutil.which('qcp')).resolve().parent / 'StrategyCheck'
        execute([strategy, '--arch=64', '--endian=little', '--no-exec-info', '--input-file=' + str(PKG / u['pdir'] / u['strategies']),
                 '--coq-output-dir=' + str(sdir), '--coq-logic-path=' + u['strat']], name + '-strategy-check')
        goal_name = u['strat'] + '_array_strategy_goal.v'
        compare(sdir / goal_name, low / name / 'strategy' / goal_name, name + ' strategy goal')
        qcp_dirs[name] = (udir, qdir, sdir)

    def bridge_front():
        base = run / 'bridge_unit'
        qdir = base / 'qcp'
        qdir.mkdir(parents=True)
        execute(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I', PKG, PKG / 'spec.c', '-o', base / 'flat.c'], 'bridge-preprocess', 120)
        compare(base / 'flat.c', low / 'bridge/flat.c', 'bridge preprocessed spec')
        execute(['qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info',
                 '--input-file=' + str(base / 'flat.c'), '--coq-output-dir=' + str(qdir), '--coq-logic-path=' + BRIDGE_NS,
                 '-slp', str(PKG / 'proof/c/LreluNeon'), 'lrelu_neon'], 'bridge-qcp', 7200)
        compare(qdir / 'flat_goal.v', low / 'bridge/qcp/flat_goal.v', 'bridge QCP goal')
        qcp_dirs['bridge'] = (base, qdir, None)

    difftest_error = []

    def run_difftests():
        try:
            parallel(lambda t: execute(['bash', PKG / t[0], run / t[1]], t[2], 7200),
                     [('contracts/x86/difftest/run.sh', 'difftest-avx', 'difftest-avx'),
                      ('contracts/neon/difftest/run.sh', 'difftest-neon', 'difftest-neon')])
        except BaseException as error:   # noqa: BLE001
            difftest_error.append(error)

    difftest_thread = None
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
        for h, info in ledger['shim_stubs']['files'].items():
            assert gates.sha_file(xnn / 'src/xnnpack' / h) == info['xnnpack_sha256'], 'XNNPACK header (replaced by a shim stub) changed: ' + h
            assert gates.sha_file(PKG / 'proof/lib/shim/include/src/xnnpack' / h) == info['shim_x86_sha256'], 'x86 shim stub changed: ' + h
            assert gates.sha_file(PKG / 'proof/lib/shim-neon/include/src/xnnpack' / h) == info['shim_neon_sha256'], 'NEON shim stub changed: ' + h
        for name, info in ledger['trees'].items():
            assert gates.tree_sha(PKG / info['path']) == info['tree_sha256'], 'Tree changed: ' + name
        assert gates.sha_file(tool) == ledger['tool']['rvv_ptr_lower_sha256']
        for path, sha in ledger['tool']['configs'].items():
            assert gates.sha_file(PKG / path) == sha, 'Tool config changed: ' + path
        status['gates']['identity'] = True

        # ---- the three difftests start now (independent of everything below); then the QCP fronts in parallel
        difftest_thread = threading.Thread(target=run_difftests)
        difftest_thread.start()
        fronts = [('avx', lambda: front('avx')), ('neon', lambda: front('neon')), ('bridge', bridge_front)]
        parallel(lambda f: f[1](), fronts)
        status['gates']['lowering'] = True
        status['gates']['unit'] = True
        status['gates']['qcp_goals_match_lowered'] = True

        # ---- contracts of the bridge = contracts of the proved kernels
        bridge_text = (PKG / 'proof/bridge/bridge.c').read_text()
        identical = {}
        for name, u in UNITS.items():
            unit_text = (qcp_dirs[name][0] / 'unit.c').read_text()
            for k in u['kernels']:
                a, b = kernel_contract(unit_text, k), kernel_contract(bridge_text, k)
                assert a == b, 'bridge contract differs from the proved kernel contract: ' + k
                identical[k] = a
        status['contracts_match'] = sorted(identical)
        status['gates']['contracts_match'] = True

        # ---- B1 scan on every goal file
        scans = {}
        for name in ('avx', 'neon', 'bridge'):
            goal = qcp_dirs[name][1] / 'flat_goal.v'
            scan = subprocess.run([sys.executable, PROOF / 'lib/scan_goal.py', goal], capture_output=True, text=True)
            (run / 'logs' / ('b1-scan-%s.log' % name)).write_text(scan.stdout + scan.stderr)
            assert scan.returncode == 0 and re.search(r'TOTAL: \d+ VCs, \d+ LHS atoms examined, 0 VCs with duplicate-address LHS', scan.stdout), \
                'B1 scan %s: duplicate-address left-hand sides found' % name
            scans[name] = scan.stdout.strip().splitlines()[-1]
        status['b1_scan'] = scans
        status['gates']['b1_scan'] = True

        # ---- Coq build
        coq = run / 'coq'
        for d in DIRS:
            (coq / d).mkdir(parents=True)
        copies = [('lanes', PKG / 'contracts/x86/lanes' / f) for f in ('LaneBase.v', 'AvxLanes.v', 'AvxLists.v')]
        copies += [('nlanes', PKG / 'contracts/neon/lanes' / f) for f in ('NeonLanes.v', 'NeonLists.v')]
        copies += [('bridge', PKG / 'proof/bridge' / f) for f in ('LreluAvx.v', 'LreluFacts.v', 'LreluNeon.v', 'LreluNeonFacts.v', 'LreluEquiv.v')]
        copies += [('strat_avx', PKG / 'proof/coq/LreluAvx/lrelu_avx_array_strategy_proof.v'),
                   ('strat_neon', PKG / 'proof/coq/LreluNeon/lrelu_neon_array_strategy_proof.v'),
                   ('unit_bridge', PKG / 'proof/coq/equivalent/equivalent_proof.v')]
        for d, path in copies:
            gates.check_no_forbidden_text(path)
            shutil.copyfile(path, coq / d / path.name)
        gates.check_no_forbidden_text(PKG / 'spec/observation.v')
        shutil.copyfile(PKG / 'spec/observation.v', coq / 'spec/Observation.v')
        for name, u in UNITS.items():
            gates.check_no_forbidden_text(PKG / u['pdir'] / 'Model.v.in')
            shutil.copyfile(PKG / u['pdir'] / 'Model.v.in', coq / ('model_' + name) / 'Model.v')
            goal_name = u['strat'] + '_array_strategy_goal.v'
            shutil.copyfile(qcp_dirs[name][2] / goal_name, coq / ('strat_' + name) / goal_name)
            shutil.copyfile(qcp_dirs[name][1] / 'flat_goal.v', coq / ('unit_' + name) / 'flat_goal.v')
        shutil.copyfile(qcp_dirs['bridge'][1] / 'flat_goal.v', coq / 'unit_bridge/flat_goal.v')
        stages = [
            [('lanes', 'LaneBase.v'), ('spec', 'Observation.v')],
            [('lanes', 'AvxLanes.v'), ('nlanes', 'NeonLanes.v')],
            [('lanes', 'AvxLists.v'), ('nlanes', 'NeonLists.v')],
            [('bridge', 'LreluAvx.v'), ('bridge', 'LreluNeon.v')],
            [('bridge', 'LreluFacts.v'), ('bridge', 'LreluEquiv.v'),
             ('strat_avx', 'lrelu_avx_array_strategy_goal.v'), ('strat_neon', 'lrelu_neon_array_strategy_goal.v'),
             ('model_avx', 'Model.v'), ('model_neon', 'Model.v')],
            [('bridge', 'LreluNeonFacts.v'), ('strat_avx', 'lrelu_avx_array_strategy_proof.v'),
             ('strat_neon', 'lrelu_neon_array_strategy_proof.v')],
            [('unit_avx', 'flat_goal.v'), ('unit_neon', 'flat_goal.v'), ('unit_bridge', 'flat_goal.v')],
        ]
        for stage in stages:
            parallel(lambda t: coqc(coq / t[0], t[1]), stage)

        chunk_jobs = []
        for name, u in UNITS.items():
            cmd = [sys.executable, PROOF / 'lib' / u['genvc'], coq / ('unit_' + name) / 'flat_goal.v', u['ns'], coq / ('unit_' + name)]
            cmd += ['--chunk', '12']
            execute(cmd, 'genvc-' + name, 600)
            chunks = sorted(p.name for p in (coq / ('unit_' + name)).glob('c[0-9][0-9][0-9].v'))
            assert chunks, 'genvc produced no chunk for ' + name
            for c in chunks + ['Final.v']:
                gates.check_no_forbidden_text(coq / ('unit_' + name) / c)
            chunk_jobs += [(coq / ('unit_' + name), c) for c in chunks]
            status.setdefault('witness_proof_chunks', {})[name] = len(chunks)
        # the bridge proof (VC_Correct of `equivalent`) and its Final.v
        goal_text = (coq / 'unit_bridge/flat_goal.v').read_text()
        fields = re.findall(r'^\s*Axiom (proof_of_\S+) : (\S+)\.', goal_text[goal_text.index('Module Type VC_Correct'):], re.M)
        assert fields, 'bridge goal has no obligations'
        final = ['Require %s.equivalent_proof.' % BRIDGE_NS]
        final += ['Print Assumptions %s.equivalent_proof.Checked.%s.' % (BRIDGE_NS, n) for n, _ in fields]
        final += ['Print Assumptions %s.equivalent_proof.Checked.lrelu_neon_array_strategy%d_correctness.' % (BRIDGE_NS, n)
                  for n in genvc_neon.STRAT_FIELDS]
        (coq / 'unit_bridge/Final.v').write_text('\n'.join(final) + '\n')
        chunk_jobs.append((coq / 'unit_bridge', 'equivalent_proof.v'))
        parallel(lambda t: coqc(*t), chunk_jobs)
        parallel(lambda d: coqc(coq / d, 'Final.v', 'coqc-Final-' + d), ['unit_avx', 'unit_neon', 'unit_bridge'])
        status['gates']['compile'] = True

        # ---- Print Assumptions
        allowed = gates.read_allowlist(PROOF / 'assumptions-allowlist.txt')
        status['assumptions'] = {}
        for d in ('unit_avx', 'unit_neon', 'unit_bridge'):
            final_text = (run / 'logs' / ('coqc-Final-' + d + '.log')).read_text()
            assert BANNED_AXIOM not in final_text, d + ': Print Assumptions mentions the banned axiom ' + BANNED_AXIOM
            expected = len(re.findall(r'(?m)^Print Assumptions ', (coq / d / 'Final.v').read_text()))
            blocks = re.split(r'(?m)^(?=Closed under the global context|Axioms:)', final_text)
            blocks = [b for b in blocks if b.startswith(('Closed under', 'Axioms:'))]
            assert len(blocks) == expected, '%s: Print Assumptions output blocks %d != %d' % (d, len(blocks), expected)
            seen = {}
            for b in blocks:
                for n in gates.axiom_names(b):
                    seen[n] = seen.get(n, 0) + 1
            unknown = sorted(set(seen) - set(allowed))
            assert not unknown, d + ': axioms outside the allowlist: ' + ', '.join(unknown)
            status['assumptions'][d] = {'obligations': expected, 'axioms_used': dict(sorted(seen.items()))}
        status['gates']['print_assumptions'] = True

        # ---- difftest results
        difftest_thread.join()
        if difftest_error:
            raise difftest_error[0]
        status['difftest'] = {}
        for key, path in (('avx', 'difftest-avx/lanes/difftest-summary.json'), ('neon', 'difftest-neon/neon/difftest-summary.json')):
            summary = json.loads((run / path).read_text())
            want = ledger['difftest'][key]
            assert summary['sha256'] == want['dt_out_sha256'], key + ': difftest output differs from ledger (real-instruction results)'
            assert summary['cases'] == want['cases'], key + ': difftest case counts differ from ledger'
            status['difftest'][key] = {'total_cases': summary['total_cases'], 'cases': summary['cases'], 'dt_out_sha256': summary['sha256']}
        status['gates']['intrinsic_difftest'] = True

        # ---- call closure
        status['call_closure'] = {}
        for name, u in UNITS.items():
            flat = (qcp_dirs[name][0] / 'flat.c').read_text()
            proved = gates.proved_functions((qcp_dirs[name][1] / 'flat_goal.v').read_text())
            defs = gates.function_defs(flat)
            decl_names = {m.group(1) for m in gates.DECL.finditer((PKG / u['contracts'] / 'decls.h.in').read_text())}
            closure, missing, queue = {}, [], list(u['kernels'])
            while queue:
                fn = queue.pop()
                if fn in closure:
                    continue
                if fn in defs and fn in proved:
                    closure[fn] = 'proved body'
                    queue += sorted(gates.callees(defs[fn][1]))
                elif fn in decl_names:
                    closure[fn] = 'intrinsic (%s/decls.h.in)' % u['contracts']
                elif fn in SPEC_PRIMITIVES:
                    closure[fn] = 'assert primitive'
                else:
                    missing.append(fn)
                    closure[fn] = None
            status['call_closure'][name] = closure
            assert not missing, name + ' call closure: no proved body / intrinsic contract for ' + ', '.join(sorted(missing))
            for k in u['kernels']:
                assert closure.get(k) == 'proved body', 'kernel not proved: ' + k
        bridge_flat = (qcp_dirs['bridge'][0] / 'flat.c').read_text()
        bridge_proved = gates.proved_functions((qcp_dirs['bridge'][1] / 'flat_goal.v').read_text())
        bridge_defs = gates.function_defs(bridge_flat)
        assert 'equivalent' in bridge_defs and 'equivalent' in bridge_proved, '`equivalent` has no proved body'
        kernel_names = {k for u in UNITS.values() for k in u['kernels']}
        callees = gates.callees(bridge_defs['equivalent'][1]) - SPEC_PRIMITIVES
        assert callees == kernel_names, 'callees of equivalent differ from the six kernels: ' + ', '.join(sorted(callees ^ kernel_names))
        status['call_closure']['bridge'] = {'equivalent': 'proved body', **{k: 'kernel proved in its unit, contract identical' for k in sorted(callees)}}
        status['gates']['call_closure'] = True

        # ---- non-emptiness witnesses
        import witness
        statements = {}
        for which, goal_dir in (('avx', 'avx'), ('neon', 'neon'), ('bridge', 'bridge')):
            path, statement = witness.build(PKG, run, qcp_dirs[goal_dir][1] / 'flat_goal.v', which)
            statements[which] = statement
        parallel(lambda w: coqc(run / 'witness' / w, 'Witness.v', 'coqc-Witness-' + w, 3600, ['-Q', str(run / 'witness' / w), 'LreluWitness']),
                 ['avx', 'neon', 'bridge'])
        status['witness_statement'] = statements
        status['witness_axioms'] = {}
        for w in ('avx', 'neon', 'bridge'):
            witness_log = (run / 'logs' / ('coqc-Witness-' + w + '.log')).read_text()
            assert BANNED_AXIOM not in witness_log, 'witness %s: banned axiom' % w
            names = gates.axiom_names(witness_log)
            bad = sorted(n for n in names if not any(a == n or a.endswith('.' + n) for a in allowed))
            assert not bad, 'Witness %s uses axioms outside the allowlist: %s' % (w, ', '.join(bad))
            status['witness_axioms'][w] = sorted(names)
        status['gates']['nonemptiness_witness'] = True

        status['missing_items'] = ledger['missing_items']
        status['passed'] = not ledger['missing_items']
    except BaseException as error:
        status['failure'] = str(error)[-3000:]
        raise
    finally:
        if difftest_thread is not None and difftest_thread.is_alive():
            difftest_thread.join(timeout=1)
        (run / 'status.json').write_text(json.dumps(status, indent=2) + '\n')
        print(json.dumps({'passed': status['passed'], 'gates': status['gates'], 'missing_items': status.get('missing_items')}), flush=True)
    return 0 if status['passed'] else 3


if __name__ == '__main__':
    sys.exit(main())
