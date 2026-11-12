#!/usr/bin/env python3
"""The only final entry of the f32-rmax package (NEON u16-acc4  vs  AVX u32-acc4, both ORIGINAL XNNPACK sources).

  python3 proof/check.py --jobs 32 --run-dir <empty dir>

Everything is rebuilt in a fresh run directory. Gates, in order:
  identity            impl/ equals ledger.json and the original XNNPACK files (commit 867d5a34); contract libraries (incl. the NEON/x86
                      shim include trees) and difftest files are pinned by sha256; spec.c defines only `equivalent`
  lowering            the vendored rvv_ptr_lower (v1.12.1) regenerates proof/lowered/{neon,x86} byte for byte; both ISAs: shim-preprocessed
                      unit, --preprocessed, X-C form (NEON: config-neon-xc.json; x86: config.json)
  units               kernel units are token-identical to the lowered kernels (annotations only added); kernel contracts equal the
                      bridge contracts; contract libraries are functional; tool prototypes = library contracts
  qcp_goals           QCP regenerates every goal file (bridge, comparator, NEON kernel, AVX kernel, strategies) byte for byte = proof/lowered
  goal_scan_b1        scan_goal.py (defect B1: duplicate heap atoms in a VC) over every QCP goal file
  compile             every Coq module is compiled from scratch (Checked_* : VC_Correct)
  final_check         module-type instantiation of every VC_Correct
  print_assumptions   Print Assumptions of every obligation against proof/assumptions-allowlist.txt
  witness             non-emptiness of the Require of spec.c::equivalent
  cex                 proof/bridge/Cex/Cex.v (the original kernels are not equivalent) compiles with allowlisted axioms only
  cex_c_level         the ORIGINAL kernels (impl/, byte-identical to XNNPACK) are built and RUN: NEON on qemu-aarch64, AVX natively (gcc/clang
                      -O0/-O2); the named counterexample n=1, Init=NaN, X=[1.0] (A=NaN, B=1.0) and the 1924-case whole-kernel differential are
                      compared byte for byte with proof/cex/expected/{min_cex,diff_kernels}.json
  intrinsic_difftest  named lane functions of the contract libraries against QEMU aarch64 (NEON) and the native CPU (AVX)
  call_closure        every function called (transitively) from spec.c::equivalent is proved in this run or a library intrinsic
The run passes only if all gates pass.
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
import gen_units  # noqa: E402
import gen_unit_neon  # noqa: E402
import gen_unit_x86  # noqa: E402
import difftest  # noqa: E402
import cexrun  # noqa: E402
from parallel import compile_modules  # noqa: E402

NEON_FN = 'xnn_f32_rmax_ukernel__neon_u16_acc4'
AVX_FN = 'xnn_f32_rmax_ukernel__avx_u32_acc4'
QCP_ASSERT_CONTRACT = {'NEON': '/*@ Require c != 0 && emp Ensure emp */', 'AVX': '/*@ Require condition != 0 && emp Ensure emp */'}
COQ_NAMESPACES = ['VektoSpec', 'RmaxF32', 'CmpLogic', 'NeonLib', 'X86Lanes', 'RmaxX86', 'RmaxNeon', 'RmaxAvx', 'RmaxBridge', 'RmaxCmp', 'RmaxCex']
PRLIMIT_COQC = 34359738368      # 32 GiB per coqc (user limit)
PRLIMIT_QCP = 103079215104      # 96 GiB per QCP run (user limit)
MAX_TIMEOUT = 7200


def repo_root():
    for p in PKG.parents:
        if (p / 'tools/rvv_ptr_lower/rvv_ptr_lower.py').is_file():
            return p
    sys.exit('Cannot find tools/rvv_ptr_lower in an ancestor of the package')


def norm(text):
    return re.sub(r'\s+', ' ', text).strip()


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
    if args.run_dir:
        run = args.run_dir.resolve()
        run.mkdir(parents=True, exist_ok=True)
        assert not any(run.iterdir()), 'Run directory must be empty'
    else:
        (PKG / '.build').mkdir(exist_ok=True)
        run = Path(tempfile.mkdtemp(prefix='run-', dir=PKG / '.build'))
    print('Run:', run, flush=True)
    os.environ['ZIG_GLOBAL_CACHE_DIR'] = str(run / 'zig-cache-global')
    os.environ['ZIG_LOCAL_CACHE_DIR'] = str(run / 'zig-cache-local')
    repo = repo_root()
    tools_dir = repo / 'research/sol-pipeline-comparison-20261030/tools'
    records = []
    status = {'passed': False, 'command_line': [sys.executable, *sys.argv], 'run_directory': str(run), 'package': str(PKG), 'parallel_jobs': args.jobs,
              'spec_sha256': gates.sha_file(PKG / 'spec.c'), 'records': records, 'gates': {}}
    lock = threading.Lock()

    def execute(command, label, timeout=300, cwd=None):
        command = list(map(str, command))
        timeout = min(timeout, MAX_TIMEOUT)
        started = time.monotonic()
        log = run / (label + '.log')
        if cwd is None:
            cwd = run
            if command[:2] == ['qcp-env', 'coqc']:
                cwd = run / 'jobs' / label
                cwd.mkdir(parents=True, exist_ok=True)
        real = command
        if command[:2] == ['qcp-env', 'coqc']:
            real = ['prlimit', '--as=%d' % PRLIMIT_COQC] + command
        elif command[0] in ('qcp', 'StrategyCheck') or command[0].endswith('StrategyCheck'):
            real = ['prlimit', '--as=%d' % PRLIMIT_QCP] + command
        with log.open('w') as output:
            result = subprocess.run(real, cwd=cwd, stdout=output, stderr=output, timeout=timeout)
        with lock:
            records.append({'label': label, 'command': command, 'exit_code': result.returncode,
                            'seconds': round(time.monotonic() - started, 2), 'cwd': str(cwd)})
        print(label, result.returncode, flush=True)
        if result.returncode:
            raise RuntimeError(label + ' failed:\n' + log.read_text()[-3000:])

    def compare(fresh, checked, what):
        assert checked.is_file(), 'Missing lowered file: ' + str(checked)
        assert fresh.read_bytes() == checked.read_bytes(), what + ' drift: ' + str(checked)

    try:
        # ---- identity
        gates.check_identity(PKG, ledger)
        for info in ledger['sources'].values():
            if 'xnnpack' in info:
                original = repo / 'benchmark/XNNPACK' / info['xnnpack']
                assert original.read_bytes() == (PKG / info['path']).read_bytes(), 'Not the original XNNPACK file: ' + info['path']
        head = subprocess.run(['git', '-C', str(repo / 'benchmark/XNNPACK'), 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
        assert head.startswith(ledger['xnnpack_commit']), 'benchmark/XNNPACK is not at ' + ledger['xnnpack_commit']
        libs = ledger['intrinsic_contract_libraries']
        for entry in libs['neon']['files'] + libs['x86']['files'] + libs['difftest_harness']:
            assert gates.sha_file(PKG / entry['path']) == entry['sha256'], 'Intrinsic contract library / difftest file changed: ' + entry['path']
        spec_text = (PKG / 'spec.c').read_text()
        assert re.findall(r'(?m)^[A-Za-z_][\w \*]*\b(\w+)\s*\([^;{]*\)\s*(?:/\*@(?:(?!\*/).)*\*/)?\s*\{', spec_text, re.S) == ['equivalent'], \
            'spec.c must define exactly `equivalent`'
        assert '[VEKTO-C-017]' in spec_text and '[VEKTO-C-候选]' not in spec_text, 'the added condition must be marked [VEKTO-C-017]'
        assert [c['marker'] for c in ledger['conditions']] == ['[VEKTO-C-017]'], 'ledger conditions must list exactly C-017'
        status['gates']['identity'] = True

        # ---- lowering by the deterministic rule tool
        root = PKG / 'tools-vendor/root'
        tool = root / 'tools/rvv_ptr_lower/rvv_ptr_lower.py'
        assert gates.sha_file(tool) == ledger['tool']['rvv_ptr_lower_sha256'], 'rvv_ptr_lower is not the recorded version'
        assert gates.sha_file(tool.parent / 'config.json') == ledger['tool']['config_sha256'], 'rvv_ptr_lower config.json is not the recorded version'
        neon_config = tool.parent / 'config-neon-xc.json'
        assert gates.sha_file(neon_config) == ledger['tool']['config_neon_xc_sha256'], 'config-neon-xc.json is not the recorded version'
        for entry in ledger['lowering']:
            out = run / 'lowering' / entry['name']
            out.mkdir(parents=True)
            kernel_file = Path(entry['input']).name
            pp = run / 'preprocess' / entry['name']
            (pp / 'inc/src/xnnpack/simd').mkdir(parents=True)
            if entry['isa'] == 'neon':
                # preprocess the ORIGINAL source against the shim include tree (aarch64 intrinsics stay declarations)
                shutil.copytree(PKG / 'contracts/neon/include', pp / 'inc', dirs_exist_ok=True)
                shutil.copyfile(PKG / 'impl/f32-neon.h', pp / 'inc/src/xnnpack/simd/f32-neon.h')
                cflags = []
                command = [sys.executable, tool, pp / 'unit.i', '--out-dir', out, '--config', neon_config,
                           '--isa', 'neon', '--preprocessed', '--entry', NEON_FN]
            else:
                assert entry['isa'] == 'x86'
                shutil.copytree(PKG / 'contracts/x86/include', pp / 'inc', dirs_exist_ok=True)
                for name in ('f32-avx.h', 'f32-avx-base.h'):
                    shutil.copyfile(PKG / 'impl' / name, pp / 'inc/src/xnnpack/simd' / name)
                cflags = ['-mavx']
                command = [sys.executable, tool, pp / 'unit.i', '--out-dir', out, '--config', tool.parent / 'config.json',
                           '--isa', 'x86', '--preprocessed']
            (pp / 'unit.c').write_text('#include "%s"\n' % kernel_file)
            execute(['gcc', '-E', '-P', '-CC', '-nostdinc', *cflags, '-I', pp / 'inc', '-I', PKG / 'impl', pp / 'unit.c', '-o', pp / 'unit.i'],
                    'preprocess-' + entry['name'], 120)
            compare(pp / 'unit.i', PKG / entry['lowered_dir'] / 'unit.i', 'Preprocessed %s unit' % entry['name'])
            execute(command, 'lower-' + entry['name'], 300, cwd=root)
            produced = sorted(p.name for p in out.iterdir())
            for name in produced:
                compare(out / name, PKG / entry['lowered_dir'] / name, 'Lowering')
            expected = sorted(p.name for p in (PKG / entry['lowered_dir']).iterdir() if p.name != 'unit.i')
            assert produced == expected, 'lowered file set differs: ' + entry['name']
        status['gates']['lowering'] = True

        # ---- units
        unit_jobs = []          # (namespace, stem, unit .c path, extra qcp args)
        expanded = {}           # (namespace, stem) -> preprocessed text
        neon_slp = ['-slp', str(PKG / 'proof/c/RmaxNeon'), 'RmaxNeon']
        avx_slp = ['-slp', str(PKG / 'proof/c/RmaxAvx'), 'RmaxAvx']
        bridge_text = (PKG / 'proof/bridge/bridge.c').read_text()
        bridge_neon = re.search(r'void ' + NEON_FN + r'\(.*?\)\s*(/\*@ With.*?\*/)', bridge_text, re.S).group(1)
        bridge_avx = re.search(r'void ' + AVX_FN + r'\(.*?\)\s*(/\*@ With.*?\*/)', bridge_text, re.S).group(1)
        bridge_cmp = re.search(r'int compare_outputs\(.*?\)\s*(/\*@ With.*?\*/)', bridge_text, re.S).group(1)

        ndir = run / 'units' / 'RmaxNeon'
        neon_norm = PKG / 'proof/lowered/neon/unit.normalized.c'
        gen_unit_neon.generate(str(neon_norm), str(PKG), str(ndir))
        assert gen_unit_neon.token_check(str(neon_norm), str(ndir / 'kernel.c')), \
            'NEON unit is not token-identical to the tool output (only annotations may be added)'
        neon_unit = (ndir / 'kernel.c').read_text()
        neon_decls = (ndir / 'decls.h').read_text()
        gates.audit_contract_library('neon', neon_decls, set())
        marker = 'void ' + NEON_FN + '('
        assert gates.contract(neon_unit[neon_unit.index(marker):]) == norm(bridge_neon), 'NEON kernel contract differs from bridge.c'
        status['neon_tool_prototypes_checked'] = gates.check_proto_against_decls(
            (PKG / 'proof/lowered/neon/qcp_neon_ptr_ops.proto.h').read_text(), neon_decls)
        neon_contracts = gates.declared_contracts(neon_decls)
        unit_jobs.append(('RmaxNeon', 'kernel', ndir / 'kernel.c', neon_slp))

        xdir = run / 'units' / 'RmaxAvx'
        x86_norm = PKG / 'proof/lowered/x86/unit.normalized.c'
        gen_unit_x86.generate(str(x86_norm), str(PKG), str(xdir))
        assert gen_unit_x86.token_check(str(x86_norm), str(xdir / 'kernel.c')), \
            'AVX unit is not token-identical to the tool output (only annotations may be added)'
        avx_unit = (xdir / 'kernel.c').read_text()
        avx_decls = (xdir / 'decls.h').read_text()
        gates.audit_contract_library('x86', avx_decls, set())
        marker = 'void ' + AVX_FN + '('
        assert gates.contract(avx_unit[avx_unit.index(marker):]) == norm(bridge_avx), 'AVX kernel contract differs from bridge.c'
        status['x86_tool_prototypes_checked'] = gates.check_proto_against_decls(
            (PKG / 'proof/lowered/x86/qcp_x86_ptr_ops.proto.h').read_text(), avx_decls)
        avx_contracts = gates.declared_contracts(avx_decls)
        unit_jobs.append(('RmaxAvx', 'kernel', xdir / 'kernel.c', avx_slp))

        for label, unit in (('NEON', neon_unit), ('AVX', avx_unit)):
            declared = gates.declared_contracts(unit)
            assert set(declared) == {'qcp_assert'} and declared['qcp_assert'][1] == norm(QCP_ASSERT_CONTRACT[label]), \
                'the %s unit may declare only qcp_assert, with the contract %s' % (label, QCP_ASSERT_CONTRACT[label])

        # bridge and comparator
        bdir = run / 'units' / 'RmaxBridge'
        bdir.mkdir(parents=True)
        (bdir / 'bridge.c').write_text((PKG / 'contracts/spec_frontend.h.in').read_text() + bridge_text + '\n' + spec_text)
        unit_jobs.append(('RmaxBridge', 'bridge', bdir / 'bridge.c', avx_slp))
        comparator = (PKG / 'proof/c/RmaxCmp/comparator.c').read_text()
        cmp_unit = comparator[comparator.index('int compare_outputs('):]
        assert gates.contract(cmp_unit) == norm(bridge_cmp), 'compare_outputs contract differs between comparator.c and bridge.c'
        unit_jobs.append(('RmaxCmp', 'comparator', PKG / 'proof/c/RmaxCmp/comparator.c', []))
        status['gates']['units'] = True

        def run_qcp(job):
            ns, stem, path, extra = job
            work = run / 'qcp' / ns / stem
            work.mkdir(parents=True)
            flat = work / (stem + '.c')
            execute(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I', PKG, path, '-o', flat], '%s-%s-cpp' % (ns, stem), 120)
            execute(['qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info',
                     '--input-file=' + str(flat), '--coq-output-dir=' + str(work), '--coq-logic-path=' + ns, *extra],
                    '%s-%s-qcp' % (ns, stem), 3600)
            return job, flat.read_text(), work / (stem + '_goal.v')

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results = list(pool.map(run_qcp, unit_jobs))
        for (ns, stem, path, extra), text, fresh in results:
            expanded[ns, stem] = text
            compare(fresh, PKG / 'proof/lowered' / ns / fresh.name, 'QCP goal')

        strategy = Path(shutil.which('qcp')).resolve().parent / 'StrategyCheck'
        for ns in ('RmaxNeon', 'RmaxAvx'):
            sdir = run / 'strategy' / ns
            sdir.mkdir(parents=True)
            execute([strategy, '--arch=64', '--endian=little', '--no-exec-info',
                     '--input-file=' + str(PKG / 'proof/c' / ns / 'rmax_array.strategies'),
                     '--coq-output-dir=' + str(sdir), '--coq-logic-path=' + ns], ns + '-strategy')
            compare(sdir / 'rmax_array_strategy_goal.v', PKG / 'proof/lowered' / ns / 'rmax_array_strategy_goal.v', 'Strategy goal')
        status['gates']['qcp_goals_match_lowered'] = True
        assert gates.sha_file(PROOF / 'lib/scan_goal.py') == ledger['tool']['scan_goal_sha256'], 'scan_goal.py is not the recorded version'
        execute([sys.executable, PROOF / 'lib/scan_goal.py', *sorted((PKG / 'proof/lowered').glob('*/*_goal.v'))], 'scan_goal', 600)
        scan_text = (run / 'scan_goal.log').read_text()
        total = re.search(r'TOTAL: (\d+) VCs, (\d+) LHS atoms examined, (\d+) VCs with duplicate-address LHS in (\d+) files', scan_text)
        assert total and int(total.group(1)) > 0 and total.group(3) == '0', 'scan_goal (defect B1): duplicate-address LHS found:\n' + scan_text[-2000:]
        status['scan_goal'] = total.group(0)
        status['gates']['goal_scan_b1'] = True

        # ---- Coq modules
        modules = []
        coq = run / 'coq'
        flags = config['flags'][2:]
        for ns in COQ_NAMESPACES:
            (coq / ns).mkdir(parents=True, exist_ok=True)
            flags += ['-Q', str(coq / ns), ns]

        def add(ns, name, source=None, text=None, goal=False):
            if source is not None:
                text = Path(source).read_text()
            path = coq / ns / name
            path.write_text(text)
            if not goal:
                gates.check_no_forbidden_text(path)
            modules.append({'namespace': ns, 'name': name, 'path': str(path)})

        add('VektoSpec', 'Observation.v', PKG / 'spec/observation.v')
        for name in ('LaneBase', 'Core', 'NanLink'):
            add('RmaxF32', name + '.v', PKG / 'proof/bridge/RmaxF32' / (name + '.v'))
        add('CmpLogic', 'CmpLogic.v', PKG / 'proof/bridge/Cmp/CmpLogic.v')
        add('NeonLib', 'NeonLanes.v', PKG / 'contracts/neon/NeonLanes.v')
        add('X86Lanes', 'AvxLists.v', PKG / 'contracts/x86/AvxLists.v')
        for name in ('MaxV', 'EqLink'):
            add('RmaxX86', name + '.v', PKG / 'proof/bridge/RmaxX86' / (name + '.v'))
        add('RmaxCex', 'Cex.v', PKG / 'proof/bridge/Cex/Cex.v')
        for ns in ('RmaxNeon', 'RmaxAvx'):
            add(ns, 'Lanes.v', PKG / 'proof/coq' / ns / 'Lanes.v')
            add(ns, 'rmax_array_strategy_goal.v', PKG / 'proof/lowered' / ns / 'rmax_array_strategy_goal.v', goal=True)
            add(ns, 'rmax_array_strategy_proof.v', PKG / 'proof/coq' / ns / 'rmax_array_strategy_proof.v')
            add(ns, 'rmax_array_strategy_final.v', PKG / 'proof/coq' / ns / 'rmax_array_strategy_final.v')
        add('RmaxNeon', 'Model.v', PKG / 'contracts/neon/Model.v')
        add('RmaxAvx', 'Model.v', PKG / 'contracts/x86/Model.v')
        add('RmaxBridge', 'Model.v', PKG / 'proof/coq/RmaxBridge/Model.v')
        add('RmaxBridge', 'bridge_goal.v', PKG / 'proof/lowered/RmaxBridge/bridge_goal.v', goal=True)
        add('RmaxBridge', 'bridge_checked.v', PKG / 'proof/coq/RmaxBridge/bridge_checked.v')
        add('RmaxCmp', 'comparator_goal.v', PKG / 'proof/lowered/RmaxCmp/comparator_goal.v', goal=True)
        add('RmaxCmp', 'comparator_checked.v', PKG / 'proof/coq/RmaxCmp/comparator_checked.v')
        units = [('RmaxBridge', 'bridge', ('bridge_checked', 'Checked')),
                 ('RmaxCmp', 'comparator', ('comparator_checked', 'CheckedComparator'))]
        add('RmaxNeon', 'kernel_goal.v', PKG / 'proof/lowered/RmaxNeon/kernel_goal.v', goal=True)
        add('RmaxNeon', 'kernel_checked.v', text=gen_units.neon_checked(
            (PKG / 'proof/lowered/RmaxNeon/kernel_goal.v').read_text(), (PKG / 'proof/coq/RmaxNeon/header.v.in').read_text(),
            (PKG / 'proof/coq/RmaxNeon/helpers.v').read_text(), (PKG / 'proof/coq/RmaxNeon/kernel.hand.v').read_text()))
        units.append(('RmaxNeon', 'kernel', ('kernel_checked', 'Checked_kernel')))
        add('RmaxAvx', 'kernel_goal.v', PKG / 'proof/lowered/RmaxAvx/kernel_goal.v', goal=True)
        add('RmaxAvx', 'kernel_checked.v', text=gen_units.x86_checked(
            (PKG / 'proof/lowered/RmaxAvx/kernel_goal.v').read_text(), (PKG / 'proof/coq/RmaxAvx/header.v.in').read_text(),
            (PKG / 'proof/coq/RmaxAvx/helpers.v').read_text(), (PKG / 'proof/coq/RmaxAvx/kernel.hand.v').read_text()))
        units.append(('RmaxAvx', 'kernel', ('kernel_checked', 'Checked_kernel')))
        for path in ['proof/witness/NonEmpty.v', 'proof/coq/RmaxAvx/kernel.hand.v', 'proof/coq/RmaxAvx/helpers.v',
                     'proof/coq/RmaxNeon/kernel.hand.v', 'proof/coq/RmaxNeon/helpers.v']:
            gates.check_no_forbidden_text(PKG / path)
        compile_modules(modules, run, flags, execute, args.jobs)
        status['freshly_compiled_local_modules'] = len(modules)
        status['gates']['compile'] = True

        allowlist = PROOF / 'assumptions-allowlist.txt'
        obligations = gates.proof_obligations(run, units)
        final_check = run / 'FinalCheck.v'
        final_check.write_text(gates.final_check_text(units, obligations))
        execute(['qcp-env', 'coqc', *flags, final_check], 'FinalCheck', 7200)
        status['gates']['final_check_modules'] = True
        status['assumptions'] = gates.check_assumptions(run, obligations, allowlist)
        status['gates']['print_assumptions'] = True

        witness, statement = gates.build_witness(PKG, run, run / 'coq/RmaxBridge/bridge_goal.v')
        execute(['qcp-env', 'coqc', *flags, witness], 'Witness', 1800)
        status['witness_axioms'] = gates.check_witness_log(run, allowlist)
        status['witness_statement'] = statement
        status['gates']['nonemptiness_witness'] = True

        cex_log = (run / 'RmaxCex-Cex.log').read_text()
        assert 'original_kernels_not_equivalent' in (PKG / 'proof/bridge/Cex/Cex.v').read_text()
        allowed = set(gates.read_allowlist(allowlist))
        cex_axioms = gates.axiom_names(cex_log)
        unknown = sorted(n for n in cex_axioms if not any(a == n or a.endswith('.' + n) for a in allowed))
        assert not unknown, 'Cex.v uses axioms outside the allowlist: ' + ', '.join(unknown)
        status['cex_axioms'] = sorted(cex_axioms)
        status['gates']['original_inequivalence_cex'] = True

        # ---- the same counterexample on the ORIGINAL kernels (NEON: qemu-aarch64, AVX: native gcc/clang)
        status['cex_c_level'] = cexrun.run_gate(PKG, run, tools_dir, repo, tool.parent / 'stub-include')
        status['gates']['original_inequivalence_c_level'] = True

        # ---- differential tests of the intrinsic contract libraries against the real instructions
        status['difftest'] = difftest.run_difftest(PKG, run, flags, execute, tools_dir, PKG / 'tools-vendor/root')
        status['gates']['intrinsic_difftest'] = True

        # ---- call closure from equivalent
        proved = {}   # function name -> set of unit keys whose goal file has witnesses for it
        for (ns, stem), _text in expanded.items():
            goal = (coq / ns / (stem + '_goal.v')).read_text()
            for fn in gates.proved_functions(goal):
                proved.setdefault(fn, set()).add((ns, stem))
        defs = {}
        for (ns, stem), text in expanded.items():
            for fn, (_sig, body) in gates.function_defs(text).items():
                defs.setdefault(fn, []).append((ns, stem, body))
        library = {'neon': set(neon_contracts) | {'qcp_assert'}, 'x86': set(avx_contracts) | {'qcp_assert'}}
        closure, missing = {}, []
        queue = [('equivalent', None)]
        while queue:
            fn, context = queue.pop()
            if fn in closure:
                continue
            bodies = [b for b in defs.get(fn, []) if (b[0], b[1]) in proved.get(fn, set())]
            isa = None if context is None else ('x86' if context[0] == 'RmaxAvx' else 'neon' if context[0] == 'RmaxNeon' else None)
            if bodies:
                closure[fn] = {'kind': 'proved', 'units': sorted({'%s/%s' % (ns, stem) for ns, stem, _ in bodies})}
                for ns, stem, body in bodies:
                    queue += [(c, (ns, stem)) for c in sorted(gates.callees(body))]
            elif isa and fn in library[isa]:
                closure[fn] = {'kind': 'library intrinsic', 'isa': isa}
            else:
                missing.append(fn)
                closure[fn] = None
        status['call_closure'] = closure
        assert 'RmaxAvx/kernel' in closure[AVX_FN]['units'], 'AVX kernel not proved'
        assert 'RmaxNeon/kernel' in closure[NEON_FN]['units'], 'NEON kernel not proved'
        assert not missing, 'Call closure: no proved body or library contract for ' + ', '.join(sorted(missing))
        status['gates']['call_closure'] = True
        assert gates.sha_file(PKG / 'spec.c') == status['spec_sha256'], 'spec.c changed during checking'
        status.update(passed=True, reused_experiment_vo_files=False, limits=ledger['limits'],
                      completeness='conditional on C-017 (no NaN in Init or X); the original kernels are not equivalent (Cex.v)')
    except SystemExit:
        raise
    except BaseException as error:
        status['failure'] = str(error)[-3000:]
        raise
    finally:
        (run / 'status.json').write_text(json.dumps(status, indent=2) + '\n')
        print(json.dumps({'passed': status['passed'], 'gates': status['gates'],
                          'modules': status.get('freshly_compiled_local_modules')}), flush=True)


if __name__ == '__main__':
    main()
