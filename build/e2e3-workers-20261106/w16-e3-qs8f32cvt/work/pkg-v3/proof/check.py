#!/usr/bin/env python3
"""The only final entry of the qs8-f32-vcvt package (NEON u32  vs  AVX2 u16).

  python3 proof/check.py --jobs 32 --run-dir <empty dir>

Everything is rebuilt in a fresh run directory. Gates, in order:
  identity            impl/, rule-tool copies, intrinsic contract libraries, difftest harness match ledger.json
  lowering            rvv_ptr_lower regenerates proof/lowered/{x86,neon} byte for byte
  units               kernel units are token-identical to the lowered kernels; contracts equal those of proof/bridge/bridge.c;
                      the spec unit is frontend + bridge.c + spec.c
  qcp_goals           QCP regenerates every goal file (neon kernel, x86 kernel, comparator, spec, 3 strategy files) = proof/lowered/qcp
  proofs_regenerated  the per-VC proof scripts are regenerated from the goal files (gen_proofs.py) = proof/coq
  compile             every Coq module is compiled from scratch (Checked : VC_Correct)
  final_check         module-type instantiation of every VC_Correct
  print_assumptions   Print Assumptions of every obligation against proof/assumptions-allowlist.txt
  witness             non-emptiness of the Require of spec.c::equivalent
  intrinsic_difftest  the named Coq functions of the contract libraries vs the real instructions
  call_closure        every function called (transitively) from spec.c::equivalent has a proved body or is a reviewed intrinsic
"""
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
import difftest  # noqa: E402
import cexrun  # noqa: E402
from parallel import compile_modules  # noqa: E402

NEON_FN = 'xnn_qs8_f32_vcvt_ukernel__neon_u32'
X86_FN = 'xnn_qs8_f32_vcvt_ukernel__avx2_u16'
LANES_LOGIC = 'VcvtLanes'
KERNELS = {
    'neon': dict(ns='VcvtNeon', fn=NEON_FN, strat='vcvt_neon_arrays', mk='mk_neon.py', manual='manual_neon.py',
                 lanes='VcvtLanes.NeonLanes VcvtLanes.NeonModel VcvtLanes.NeonAuto VcvtLanes.VcHeap VcvtLanes.NeonHeap',
                 lowered='proof/lowered/neon/qs8-f32-vcvt-neon-u32.normalized.c'),
    'x86': dict(ns='VcvtX86', fn=X86_FN, strat='vcvt_x86_arrays', mk='mk_x86.py', manual='manual_x86.py',
                lanes='VcvtLanes.AvxLanes VcvtLanes.X86Model VcvtLanes.X86Auto VcvtLanes.VcHeap VcvtLanes.X86Heap',
                lowered='proof/lowered/x86/qs8-f32-vcvt-avx2-u16.normalized.c'),
}
COQC_AS = 32 * 2 ** 30
QCP_AS = 96 * 2 ** 30


def repo_root():
    for p in PKG.parents:
        if (p / 'tools/rvv_ptr_lower/rvv_ptr_lower.py').is_file():
            return p
    sys.exit('Cannot find tools/rvv_ptr_lower in an ancestor of the package')


def main():
    if not __debug__:
        raise RuntimeError('Run without Python -O; guards use assert.')
    parser = argparse.ArgumentParser()
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--run-dir', type=Path)
    parser.add_argument('--update-lowered', action='store_true',
                        help='Development: overwrite proof/lowered/qcp, proof/lowered/{x86,neon} and proof/coq/Vcvt{Neon,X86} with freshly generated output')
    parser.add_argument('--stop-after', choices=['lowering', 'units', 'qcp', 'gen'], help='Development only; the run is then not a pass')
    args = parser.parse_args()
    assert args.jobs > 0
    config = json.loads(Path(os.environ['QCP_COQ_FLAGS']).read_text())
    ledger = json.loads((PKG / 'ledger.json').read_text())
    if args.run_dir:
        run = args.run_dir.resolve()
        run.mkdir(parents=True, exist_ok=True)
        assert not any(run.iterdir()), 'Run directory must be empty'
    else:
        (PKG / '.build').mkdir(exist_ok=True)
        run = Path(tempfile.mkdtemp(prefix='run-', dir=PKG / '.build'))
    print('Run:', run, flush=True)
    records = []
    status = {'passed': False, 'run_directory': str(run), 'package': str(PKG), 'parallel_jobs': args.jobs, 'command_line': [sys.executable] + sys.argv,
              'development_switches': {'update_lowered': args.update_lowered, 'stop_after': args.stop_after},
              'spec_sha256': gates.sha_file(PKG / 'spec.c'), 'records': records, 'gates': {}}
    lock = threading.Lock()

    def execute(command, label, timeout=300, cwd=None):
        command = list(map(str, command))
        started = time.monotonic()
        log = run / (label + '.log')
        if cwd is None:
            cwd = run
            if command[:2] == ['qcp-env', 'coqc']:
                cwd = run / 'jobs' / label
                cwd.mkdir(parents=True, exist_ok=True)
        real = command
        if command[:2] == ['qcp-env', 'coqc']:
            real = ['timeout', str(timeout), 'prlimit', '--as=%d' % COQC_AS] + command
        elif command[0] == 'qcp':
            real = ['timeout', str(timeout), 'prlimit', '--as=%d' % QCP_AS] + command
        with log.open('w') as output:
            result = subprocess.run(real, cwd=cwd, stdout=output, stderr=output, timeout=timeout + 120)
        with lock:
            records.append({'label': label, 'command': command, 'exit_code': result.returncode,
                            'seconds': round(time.monotonic() - started, 2), 'cwd': str(cwd)})
        print(label, result.returncode, flush=True)
        if result.returncode:
            raise RuntimeError(label + ' failed:\n' + log.read_text()[-3000:])

    def compare(fresh, checked, what):
        if args.update_lowered:
            checked.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(fresh, checked)
        assert checked.is_file(), 'Missing checked-in file: ' + str(checked)
        assert fresh.read_bytes() == checked.read_bytes(), what + ' drift: ' + str(checked)

    try:
        # ---- identity
        gates.check_identity(PKG, ledger)
        xnn = repo_root() / 'benchmark/XNNPACK'
        for name, info in ledger['sources'].items():
            assert (xnn / info['xnnpack']).read_bytes() == (PKG / info['path']).read_bytes(), 'Not the original XNNPACK file: ' + info['path']
        head = subprocess.run(['git', '-C', str(xnn), 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
        assert head.startswith(ledger['xnnpack_commit']), 'benchmark/XNNPACK is not at ' + ledger['xnnpack_commit']
        spec_text = (PKG / 'spec.c').read_text()
        defined = re.findall(r'(?m)^[A-Za-z_][\w \*]*\b(\w+)\s*\([^;{]*\)\s*(?:/\*@(?:(?!\*/).)*\*/)?\s*\{', spec_text, re.S)
        assert defined == ['equivalent'], 'spec.c must define exactly `equivalent`'
        libs = ledger['intrinsic_contract_libraries']
        for isa in ('neon', 'x86'):
            for entry in libs[isa]['files']:
                assert gates.sha_file(PKG / entry['path']) == entry['sha256'], 'Intrinsic contract library file changed: ' + entry['path']
        for entry in libs['shared_files'] + libs['difftest_harness'] + ledger['cex_c_level']['files']:
            assert gates.sha_file(PKG / entry['path']) == entry['sha256'], 'Intrinsic contract library / difftest file changed: ' + entry['path']
        assert gates.sha_file(PROOF / 'assumptions-allowlist.txt') == ledger['assumptions_allowlist']['sha256'], 'allowlist changed'
        status['gates']['identity'] = True

        # ---- lowering by the deterministic rule tool
        root = PKG / 'tools-vendor/root'
        for entry in ledger['lowering']:
            tool = root / entry['tool_dir'] / 'rvv_ptr_lower.py'
            assert gates.sha_file(tool) == ledger['tools'][entry['tool_dir']]['rvv_ptr_lower_sha256'], 'rule tool is not the recorded version: ' + entry['tool_dir']
            assert gates.sha_file(tool.parent / 'config.json') == ledger['tools'][entry['tool_dir']]['config_sha256'], 'rule tool config changed'
            out = run / 'lowering' / entry['name']
            out.mkdir(parents=True)
            command = [sys.executable, '-B', tool, PKG / entry['input'], '--out-dir', out, '--config', tool.parent / 'config.json', '--isa', entry['isa']]
            execute(command, 'lower-' + entry['name'], 300, cwd=root)
            produced = sorted(p.name for p in out.iterdir())
            if args.update_lowered:
                shutil.rmtree(PKG / entry['lowered_dir'], ignore_errors=True)
                (PKG / entry['lowered_dir']).mkdir(parents=True)
            for name in produced:
                compare(out / name, PKG / entry['lowered_dir'] / name, 'Lowering')
            assert produced == sorted(p.name for p in (PKG / entry['lowered_dir']).iterdir()), 'lowered file set differs: ' + entry['name']
        status['gates']['lowering'] = True
        if args.stop_after == 'lowering':
            return

        # ---- units
        bridge_text = (PKG / 'proof/bridge/bridge.c').read_text()
        units = run / 'units'
        unit_files = {}
        for isa, k in KERNELS.items():
            udir = units / isa
            subprocess.run([sys.executable, PROOF / 'gen' / k['mk'], PKG / k['lowered'], udir], check=True)
            unit_text = (udir / 'kernel.c').read_text()
            lowered = (PKG / k['lowered']).read_text()
            marker = 'void ' + k['fn'] + '('
            assert gates.tokens(unit_text[unit_text.index(marker):]) == gates.tokens(lowered[lowered.index(marker):]), \
                'kernel unit is not token-identical to the lowered kernel: ' + isa
            bridge_contract = re.search(re.escape(marker) + r'.*?\)\s*(/\*@ With.*?\*/)', bridge_text, re.S).group(1)
            assert gates.contract(unit_text[unit_text.index(marker):]) == gates.contract(bridge_contract), 'kernel contract differs from bridge.c: ' + isa
            for f in ('frontend.h', k['strat'] + '.strategies'):
                assert (udir / f).read_bytes() == (PKG / 'contracts' / isa / f).read_bytes()
            unit_files[isa] = udir / 'kernel.c'
        cdir = units / 'cmp'
        cdir.mkdir(parents=True)
        for f in (PKG / 'proof/c/VcvtCmp').iterdir():
            shutil.copyfile(f, cdir / f.name)
        shutil.copyfile(PKG / 'spec/observation.h', cdir / 'observation.h')
        cmp_text = (cdir / 'comparator.c').read_text()
        cmp_contract = re.search(r'int compare_outputs\(.*?\)\s*(/\*@ With.*?\*/)', cmp_text, re.S).group(1)
        bridge_cmp = re.search(r'int compare_outputs\(.*?\)\s*(/\*@ With.*?\*/)', bridge_text, re.S).group(1)
        assert gates.contract(cmp_contract) == gates.contract(bridge_cmp), 'comparator contract differs from bridge.c'
        sdir = units / 'spec'
        sdir.mkdir(parents=True)
        equivalent = spec_text[spec_text.index('int equivalent('):]
        assert spec_text.endswith(equivalent)
        (sdir / 'spec.c').write_text((PKG / 'contracts/spec_frontend.h.in').read_text() + bridge_text + spec_text)
        status['gates']['units'] = True
        if args.stop_after == 'units':
            return

        # ---- QCP goal files
        jobs = [('neon', 'VcvtNeon', unit_files['neon'], ['-slp', str(units / 'neon'), 'vcvt_neon_arrays']),
                ('x86', 'VcvtX86', unit_files['x86'], ['-slp', str(units / 'x86'), 'vcvt_x86_arrays']),
                ('cmp', 'VcvtCmp', cdir / 'comparator.c', ['-slp', str(cdir), 'VcvtCmp']),
                ('spec', 'VcvtSpec', sdir / 'spec.c', [])]

        def run_qcp(job):
            key, ns, path, extra = job
            work = run / 'qcp' / key
            work.mkdir(parents=True)
            stem = 'comparator' if key == 'cmp' else ('spec' if key == 'spec' else 'kernel')
            flat = work / (stem + '.c')
            execute(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I', PKG, '-I', PKG / 'spec', path, '-o', flat], key + '-cpp', 120)
            execute(['qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info',
                     '--input-file=' + str(flat), '--coq-output-dir=' + str(work), '--coq-logic-path=' + ns, *extra],
                    key + '-qcp', 7200)
            return key, ns, flat.read_text(), work / (stem + '_goal.v')

        strategy = Path(shutil.which('qcp')).resolve().parent / 'StrategyCheck'
        strategy_jobs = [('vcvt_neon_arrays', PKG / 'contracts/neon', 'vcvt_neon_arrays'),
                         ('vcvt_x86_arrays', PKG / 'contracts/x86', 'vcvt_x86_arrays'),
                         ('cmp', PKG / 'proof/c/VcvtCmp', 'VcvtCmp')]

        def run_strategy(job):
            name, src, logic = job
            sd = run / 'strategy' / name
            sd.mkdir(parents=True)
            for f in src.iterdir():
                if f.suffix in ('.strategies', '.h') and f.name != 'frontend.h' and f.name != 'comparator.c':
                    shutil.copyfile(f, sd / f.name)
            if name == 'cmp':
                shutil.copyfile(PKG / 'spec/observation.h', sd / 'observation.h')
            execute([strategy, '--arch=64', '--endian=little', '--no-exec-info', '--input-file=' + str(sd / (name + '.strategies')),
                     '--coq-output-dir=' + str(sd), '--coq-logic-path=' + logic], name + '-strategy', 600)
            return name, sd / (name + '_strategy_goal.v')

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            sfuture = pool.map(run_strategy, strategy_jobs)
            results = list(pool.map(run_qcp, jobs))
            sresults = list(sfuture)
        expanded, goal_paths = {}, {}
        for key, ns, text, fresh in results:
            expanded[key] = text
            goal_paths[key] = fresh
            compare(fresh, PKG / 'proof/lowered/qcp' / key / fresh.name, 'QCP goal')
        sgoals = {}
        for name, fresh in sresults:
            sgoals[name] = fresh
            compare(fresh, PKG / 'proof/lowered/qcp/strategy' / name / fresh.name, 'Strategy goal')
        status['gates']['qcp_goals_match_lowered'] = True
        if args.stop_after == 'qcp':
            return

        # ---- per-VC proof scripts (generated, then re-checked by Coq)
        generated = {}
        for isa, k in KERNELS.items():
            out = run / 'gen' / isa
            execute([sys.executable, PROOF / 'gen/gen_proofs.py', goal_paths[isa], k['fn'], k['ns'], k['strat'], k['lanes'], out,
                     str(ledger['proof_chunks'][isa]), PROOF / 'gen' / k['manual']], 'gen-' + isa, 300)
            generated[isa] = out
            produced = sorted(p.name for p in out.iterdir())
            checked_dir = PKG / 'proof/coq' / k['ns']
            if args.update_lowered:
                shutil.rmtree(checked_dir, ignore_errors=True)
                checked_dir.mkdir(parents=True)
            for name in produced:
                compare(out / name, checked_dir / name, 'Generated proof script')
            assert produced == sorted(p.name for p in checked_dir.iterdir()), 'proof script file set differs: ' + isa
        status['gates']['proofs_regenerated'] = True
        if args.stop_after == 'gen':
            return

        # ---- Coq modules
        modules = []
        coq = run / 'coq'
        flags = config['flags'][2:]
        namespaces = [LANES_LOGIC, 'VektoSpec', 'CmpLogic', 'vcvt_neon_arrays', 'vcvt_x86_arrays', 'VcvtNeon', 'VcvtX86', 'VcvtCmp',
                      'VcvtSpec', 'VektoWitness']
        for ns in namespaces:
            (coq / ns).mkdir(parents=True, exist_ok=True)
            flags += ['-Q', str(coq / ns), ns]

        def add(ns, name, source=None, text=None, goal=False):
            if source is not None:
                gates.check_no_forbidden_text(source, goal)
                text = Path(source).read_text()
            else:
                gates.check_no_forbidden_text_str(text, ns + '/' + name)
            (coq / ns / name).write_text(text)
            modules.append({'namespace': ns, 'name': name, 'path': str(coq / ns / name)})

        for f in sorted((PKG / 'proof/bridge/lanes').glob('*.v')):
            add(LANES_LOGIC, f.name, f)
        add('VektoSpec', 'Observation.v', PKG / 'spec/observation.v')
        for f in sorted((PKG / 'proof/bridge/cmplogic').glob('*.v')):
            add('CmpLogic', f.name, f)
        for isa, k in KERNELS.items():
            add(k['strat'], k['strat'] + '_strategy_goal.v', sgoals[k['strat']], goal=True)
            add(k['strat'], k['strat'] + '_strategy_proof.v', PKG / 'contracts' / isa / (k['strat'] + '_strategy_proof.v'))
            add(k['ns'], 'kernel_goal.v', goal_paths[isa], goal=True)
            for f in sorted(generated[isa].iterdir()):
                add(k['ns'], f.name, f)
        add('VcvtCmp', 'cmp_strategy_goal.v', sgoals['cmp'], goal=True)
        add('VcvtCmp', 'cmp_strategy_proof.v', PKG / 'proof/coq/VcvtCmp/cmp_strategy_proof.v')
        add('VcvtCmp', 'comparator_goal.v', goal_paths['cmp'], goal=True)
        add('VcvtCmp', 'comparator_checked.v', PKG / 'proof/coq/VcvtCmp/comparator_checked.v')
        add('VcvtSpec', 'spec_goal.v', goal_paths['spec'], goal=True)
        add('VcvtSpec', 'spec_checked.v', PKG / 'proof/coq/VcvtSpec/spec_checked.v')
        statement, nonempty, _ = gates.witness_files(PKG, goal_paths['spec'])
        add('VektoWitness', 'Statement.v', text=statement)
        add('VektoWitness', 'NonEmpty.v', text=nonempty)
        compile_modules(modules, run, flags, execute, args.jobs)
        status['freshly_compiled_local_modules'] = len(modules)
        status['gates']['compile'] = True

        proof_units = [('VcvtNeon', 'kernel', ('Final', 'Checked')), ('VcvtX86', 'kernel', ('Final', 'Checked')),
                       ('VcvtCmp', 'comparator', ('comparator_checked', 'CheckedComparator')),
                       ('VcvtSpec', 'spec', ('spec_checked', 'Checked'))]
        obligations = gates.proof_obligations(run, proof_units)
        final_check = run / 'FinalCheck.v'
        final_check.write_text(gates.final_check_text(proof_units, obligations))
        execute(['qcp-env', 'coqc', *flags, final_check], 'FinalCheck', 7200)
        status['gates']['final_check_modules'] = True
        status['assumptions'] = gates.check_assumptions(run, obligations, PROOF / 'assumptions-allowlist.txt')
        status['gates']['print_assumptions'] = True

        status['witness_axioms'] = gates.check_witness_log(run / 'VektoWitness-NonEmpty.log', PROOF / 'assumptions-allowlist.txt')
        status['witness_statement'] = statement
        status['gates']['nonemptiness_witness'] = True

        # ---- differential tests of the intrinsic contract libraries against the real instructions
        status['difftest'] = difftest.run_difftest(PKG, run, flags, execute,
                                                   repo_root() / 'research/sol-pipeline-comparison-20261030/tools')
        status['gates']['intrinsic_difftest'] = True

        # ---- the original inequivalence A != B, re-run on the ORIGINAL kernels at C level (NEON: qemu-aarch64, AVX2: native)
        root = repo_root()
        status['cex_c_level'] = cexrun.run_gate(PKG, run, root / 'research/sol-pipeline-comparison-20261030/tools', root,
                                                PKG / 'tools-vendor/root/tools/rvv_ptr_lower/stub-include')
        status['gates']['original_inequivalence_c_level'] = True

        # ---- call closure from equivalent
        library = {isa: gates.library_declarations((PKG / 'contracts' / isa / 'frontend.h').read_text()) for isa in ('neon', 'x86')}
        reviewed = set(libs['neon']['intrinsics']) | set(libs['x86']['intrinsics'])
        for isa in ('neon', 'x86'):
            assert set(libs[isa]['intrinsics']) == set(library[isa]), 'ledger intrinsic list differs from the library header: ' + isa
        unit_texts = {(k, 'unit'): t for k, t in expanded.items()}
        goal_texts = {(k, 'unit'): goal_paths[k].read_text() for k in goal_paths}
        closure = gates.check_closure(unit_texts, goal_texts, library, ['equivalent'], reviewed)
        for fn in (NEON_FN, X86_FN, 'compare_outputs', 'equivalent'):
            assert closure[fn] and closure[fn]['kind'] == 'proved', 'not proved: ' + fn
        status['call_closure'] = closure
        status['gates']['call_closure'] = True
        assert gates.sha_file(PKG / 'spec.c') == status['spec_sha256'], 'spec.c changed during checking'
        assert not (args.update_lowered or args.stop_after), 'development switches (--update-lowered / --stop-after) cannot produce a passing run'
        status.update(passed=True, reused_experiment_vo_files=False, limits=ledger['limits'])
    except BaseException as error:
        status['failure'] = str(error)[-3000:]
        raise
    finally:
        (run / 'status.json').write_text(json.dumps(status, indent=2) + '\n')
        print(json.dumps({'passed': status['passed'], 'gates': status['gates'],
                          'modules': status.get('freshly_compiled_local_modules')}), flush=True)


if __name__ == '__main__':
    main()
