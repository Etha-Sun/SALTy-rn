#!/usr/bin/env python3
"""The only final entry of the f32-rmax package (NEON u16-acc4  vs  RVV u8v, both ORIGINAL XNNPACK sources).

  python3 proof/check.py --jobs 32 --run-dir <empty dir>

Everything is rebuilt in a fresh run directory. Gates, in order:
  identity            impl/ equals ledger.json and the original XNNPACK files (commit 867d5a34); contract libraries (incl. the NEON shim
                      include tree) and difftest files are pinned by sha256; spec.c defines only `equivalent`
  lowering            the vendored rvv_ptr_lower (v1.13.0) regenerates proof/lowered/{rvv,neon} byte for byte (RVV: original source;
                      NEON: shim-preprocessed unit, --isa neon --preprocessed --config config-neon-xc.json, X-C form)
  units               kernel units are token-identical to the lowered kernels (annotations only added); kernel contracts equal the
                      bridge contracts; contract libraries are functional; tool prototypes = library contracts
  qcp_goals           QCP regenerates every goal file (bridge, comparator, RVV kernel at VLEN 128/256/512, NEON kernel, strategies)
                      byte for byte = proof/lowered
  compile             every Coq module is compiled from scratch (Checked_* : VC_Correct)
  final_check         module-type instantiation of every VC_Correct
  print_assumptions   Print Assumptions of every obligation against proof/assumptions-allowlist.txt
  witness             non-emptiness of the Require of spec.c::equivalent
  cex                 proof/bridge/Cex/Cex.v (the original kernels are not equivalent) compiles with allowlisted axioms only
  cex_c_level         the same counterexample on the ORIGINAL kernels at C level: A on qemu-aarch64, B on qemu-riscv64 (VLEN 128/256/512,
                      rvv_ta_all_1s false/true); results must equal proof/cex/expected_results.json
  intrinsic_difftest  named lane functions of the contract libraries against QEMU (NEON, RVV VLEN 128/256/512)
  goal_scan           scan_goal.py (defect B1: duplicate heap atoms in a VC) over every QCP goal file
  call_closure        every function called (transitively) from spec.c::equivalent is proved in this run, a library intrinsic
                      (qcpo_* / qcp_copy_* / qcp_p_*), or a ledger-listed primitive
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
import difftest  # noqa: E402
import cexrun  # noqa: E402
from parallel import compile_modules  # noqa: E402

VLENS = (128, 256, 512)
RVV_FN = 'xnn_f32_rmax_ukernel__rvv_u8v'
NEON_FN = 'xnn_f32_rmax_ukernel__neon_u16_acc4'
RVV_TAIL_EXISTS = {'qcp_p_vle32_v_f32m8', 'qcp_p_vle32_v_f32m1', 'qcp_p_vfredmax_vs_f32m8_f32m1'}
COQ_NAMESPACES = ['VektoSpec', 'RmaxF32', 'CmpLogic', 'RvvLib', 'NeonLib', 'RmaxRvv', 'RmaxNeon', 'RmaxBridge', 'RmaxCmp', 'RmaxCex'] + \
                 ['RmaxRvv%d' % v for v in VLENS]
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


def rvv_contract_from_bridge(bridge_contract, vlen):
    """The RVV kernel contract proved at VLEN V is the bridge contract with vmax := V/4, `(vmax : Z)` and `vmax_checked(vmax) &&` dropped."""
    c = bridge_contract
    assert c.count(' (vmax : Z)') == 1 and c.count('vmax_checked(vmax) && ') == 1, 'unexpected shape of the bridge RVV contract'
    c = c.replace(' (vmax : Z)', '').replace('vmax_checked(vmax) && ', '')
    assert len(re.findall(r'\bvmax\b', c)) == 1, 'vmax occurs elsewhere in the bridge RVV contract'
    return re.sub(r'\bvmax\b', str(vlen // 4), c)


def main():
    if not __debug__:
        raise RuntimeError('Run without Python -O; guards use assert.')
    parser = argparse.ArgumentParser()
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--run-dir', type=Path)
    parser.add_argument('--update-lowered', action='store_true',
                        help='Development: overwrite proof/lowered with freshly generated output instead of comparing')
    parser.add_argument('--stop-after', choices=['identity', 'lowering', 'units', 'qcp_goals', 'compile'],
                        help='Development: stop (and report passed=false) after the named gate')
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
    status = {'passed': False, 'run_directory': str(run), 'package': str(PKG), 'parallel_jobs': args.jobs,
              'command_line': [sys.executable] + sys.argv, 'spec_sha256': gates.sha_file(PKG / 'spec.c'), 'records': records, 'gates': {}}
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
        if args.update_lowered:
            checked.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(fresh, checked)
        assert checked.is_file(), 'Missing lowered file: ' + str(checked)
        assert fresh.read_bytes() == checked.read_bytes(), what + ' drift: ' + str(checked)

    def stop(name):
        if args.stop_after == name:
            print('stopped after', name, flush=True)
            raise SystemExit(0)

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
        for entry in libs['neon']['files'] + libs['rvv']['files'] + libs['difftest_harness'] + libs['cex_c_level']['files']:
            assert gates.sha_file(PKG / entry['path']) == entry['sha256'], 'Intrinsic contract library / difftest file changed: ' + entry['path']
        spec_text = (PKG / 'spec.c').read_text()
        assert re.findall(r'(?m)^[A-Za-z_][\w \*]*\b(\w+)\s*\([^;{]*\)\s*(?:/\*@(?:(?!\*/).)*\*/)?\s*\{', spec_text, re.S) == ['equivalent'], \
            'spec.c must define exactly `equivalent`'
        assert '[VEKTO-C-017]' in spec_text, 'the added condition must be marked'
        status['gates']['identity'] = True
        stop('identity')

        # ---- lowering by the deterministic rule tool
        tool = PKG / 'tools-vendor/tools/rvv_ptr_lower/rvv_ptr_lower.py'
        os.environ['RVV_PTR_LOWER_REPO'] = str(repo)
        assert gates.sha_file(tool) == ledger['tool']['rvv_ptr_lower_sha256'], 'rvv_ptr_lower is not the recorded version'
        assert gates.sha_file(tool.parent / 'config.json') == ledger['tool']['config_sha256'], 'rvv_ptr_lower config.json is not the recorded version'
        neon_config = tool.parent / 'config-neon-xc.json'
        assert gates.sha_file(neon_config) == ledger['tool']['config_neon_xc_sha256'], 'config-neon-xc.json is not the recorded version'
        for entry in ledger['lowering']:
            out = run / 'lowering' / entry['name']
            out.mkdir(parents=True)
            source = PKG / entry['input']
            command = [sys.executable, tool, source, '--out-dir', out, '--config', tool.parent / 'config.json']
            if entry['isa'] != 'rvv':
                # NEON: preprocess the ORIGINAL source against the shim include tree (aarch64 intrinsics stay declarations),
                # then run the tool on the preprocessed unit in X-C form
                pp = run / 'preprocess' / entry['name']
                (pp / 'inc/src/xnnpack/simd').mkdir(parents=True)
                shutil.copytree(PKG / 'contracts/neon/include', pp / 'inc', dirs_exist_ok=True)
                shutil.copyfile(PKG / 'impl/f32-neon.h', pp / 'inc/src/xnnpack/simd/f32-neon.h')
                (pp / 'unit.c').write_text('#include "%s"\n' % Path(entry['input']).name)
                execute(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I', pp / 'inc', '-I', PKG / 'impl', pp / 'unit.c', '-o', pp / 'unit.i'],
                        'preprocess-' + entry['name'], 120)
                command = [sys.executable, tool, pp / 'unit.i', '--out-dir', out, '--config', neon_config,
                           '--isa', entry['isa'], '--preprocessed', '--entry', NEON_FN]
                compare(pp / 'unit.i', PKG / entry['lowered_dir'] / 'unit.i', 'Preprocessed NEON unit')
            execute(command, 'lower-' + entry['name'], 300)
            produced = sorted(p.name for p in out.iterdir())
            if args.update_lowered:
                keep = PKG / entry['lowered_dir'] / 'unit.i'
                keep_text = keep.read_bytes() if keep.is_file() else None
                shutil.rmtree(PKG / entry['lowered_dir'], ignore_errors=True)
                (PKG / entry['lowered_dir']).mkdir(parents=True)
                if keep_text is not None:
                    keep.write_bytes(keep_text)
            for name in produced:
                compare(out / name, PKG / entry['lowered_dir'] / name, 'Lowering')
            expected = sorted(p.name for p in (PKG / entry['lowered_dir']).iterdir() if p.name != 'unit.i')
            assert produced == expected, 'lowered file set differs: ' + entry['name']
        status['gates']['lowering'] = True
        stop('lowering')

        # ---- units
        unit_jobs = []          # (namespace, stem, unit .c path, extra qcp args)
        expanded = {}           # (namespace, stem) -> preprocessed text
        rvv_slp = ['-slp', str(PKG / 'proof/c/RmaxRvv'), 'RmaxRvv']
        neon_slp = ['-slp', str(PKG / 'proof/c/RmaxNeon'), 'RmaxNeon']
        bridge_text = (PKG / 'proof/bridge/bridge.c').read_text()
        bridge_rvv = re.search(r'void ' + RVV_FN + r'\(.*?\)\s*(/\*@ With.*?\*/)', bridge_text, re.S).group(1)
        bridge_neon = re.search(r'void ' + NEON_FN + r'\(.*?\)\s*(/\*@ With.*?\*/)', bridge_text, re.S).group(1)
        bridge_cmp = re.search(r'int compare_outputs\(.*?\)\s*(/\*@ With.*?\*/)', bridge_text, re.S).group(1)
        rvv_lowered = (PKG / 'proof/lowered/rvv/f32-rmax-rvv-u8v.lowered.c').read_text()
        rvv_lowered_fn = rvv_lowered[rvv_lowered.index('void ' + RVV_FN + '('):]
        for vlen in VLENS:
            ns = 'RmaxRvv%d' % vlen
            udir = run / 'units' / ns
            gen_units.rvv_unit(vlen, udir, PKG)
            unit = (udir / 'kernel.c').read_text()
            unit_fn = unit[unit.index('void ' + RVV_FN + '('):]
            assert gates.tokens(unit_fn) == gates.tokens(rvv_lowered_fn), \
                'RVV kernel unit is not token-identical to the lowered kernel (VLEN %d)' % vlen
            assert gates.signature(unit_fn, RVV_FN) == gates.signature(bridge_text, RVV_FN), 'RVV kernel name/signature differs from bridge.c'
            assert gates.contract(unit_fn) == norm(rvv_contract_from_bridge(norm(bridge_rvv), vlen)), 'RVV kernel contract differs from bridge.c (VLEN %d)' % vlen
            unit_jobs.append((ns, 'kernel', udir / 'kernel.c', rvv_slp))
        rvv_decls = (run / 'units/RmaxRvv128/decls.h').read_text()
        gates.audit_contract_library('rvv', rvv_decls, RVV_TAIL_EXISTS)
        status['rvv_tool_prototypes_checked'] = gates.check_proto_against_decls(
            (PKG / 'proof/lowered/rvv/qcp_rvv_ptr_ops.proto.h').read_text(), rvv_decls)

        ndir = run / 'units' / 'RmaxNeon'
        neon_norm = PKG / 'proof/lowered/neon/unit.normalized.c'
        gen_unit_neon.generate(str(neon_norm), str(PKG), str(ndir))
        assert gen_unit_neon.token_check(str(neon_norm), str(ndir / 'kernel.c')), \
            'NEON unit is not token-identical to the tool output (only annotations may be added)'
        neon_unit = (ndir / 'kernel.c').read_text()
        neon_decls = (ndir / 'decls.h').read_text()
        gates.audit_contract_library('neon', neon_decls, set())
        marker = 'void ' + NEON_FN + '('
        assert gates.signature(neon_unit[neon_unit.index(marker):], NEON_FN) == gates.signature(bridge_text, NEON_FN), 'NEON kernel name/signature differs from bridge.c'
        assert gates.contract(neon_unit[neon_unit.index(marker):]) == norm(bridge_neon), 'NEON kernel contract differs from bridge.c'
        status['neon_tool_prototypes_checked'] = gates.check_proto_against_decls(
            (PKG / 'proof/lowered/neon/qcp_neon_ptr_ops.proto.h').read_text(), neon_decls)
        neon_contracts = gates.declared_contracts(neon_decls)
        unit_jobs.append(('RmaxNeon', 'kernel', ndir / 'kernel.c', neon_slp))

        # bridge and comparator
        bdir = run / 'units' / 'RmaxBridge'
        bdir.mkdir(parents=True)
        (bdir / 'bridge.c').write_text((PKG / 'contracts/spec_frontend.h.in').read_text() + bridge_text + '\n' + spec_text)
        unit_jobs.append(('RmaxBridge', 'bridge', bdir / 'bridge.c', rvv_slp))
        comparator = (PKG / 'proof/c/RmaxCmp/comparator.c').read_text()
        cmp_unit = comparator[comparator.index('int compare_outputs('):]
        assert gates.signature(cmp_unit, 'compare_outputs') == gates.signature(bridge_text, 'compare_outputs'), 'compare_outputs name/signature differs between comparator.c and bridge.c'
        assert gates.contract(cmp_unit) == norm(bridge_cmp), 'compare_outputs contract differs between comparator.c and bridge.c'
        unit_jobs.append(('RmaxCmp', 'comparator', PKG / 'proof/c/RmaxCmp/comparator.c', []))
        status['gates']['units'] = True
        stop('units')

        def run_qcp(job):
            ns, stem, path, extra = job
            work = run / 'qcp' / ns / stem
            work.mkdir(parents=True)
            flat = work / (stem + '.c')
            execute(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I', PKG, path, '-o', flat], '%s-%s-cpp' % (ns, stem), 120)
            execute(['qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info',
                     '--input-file=' + str(flat), '--coq-output-dir=' + str(work), '--coq-logic-path=' + ns, *extra],
                    '%s-%s-qcp' % (ns, stem), 900)
            return job, flat.read_text(), work / (stem + '_goal.v')

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results = list(pool.map(run_qcp, unit_jobs))
        for (ns, stem, path, extra), text, fresh in results:
            expanded[ns, stem] = text
            compare(fresh, PKG / 'proof/lowered' / ns / fresh.name, 'QCP goal')

        strategy = Path(shutil.which('qcp')).resolve().parent / 'StrategyCheck'
        for ns in ('RmaxRvv', 'RmaxNeon'):
            sdir = run / 'strategy' / ns
            sdir.mkdir(parents=True)
            execute([strategy, '--arch=64', '--endian=little', '--no-exec-info',
                     '--input-file=' + str(PKG / 'proof/c' / ns / 'rmax_array.strategies'),
                     '--coq-output-dir=' + str(sdir), '--coq-logic-path=' + ns], ns + '-strategy')
            compare(sdir / 'rmax_array_strategy_goal.v', PKG / 'proof/lowered' / ns / 'rmax_array_strategy_goal.v', 'Strategy goal')
        status['gates']['qcp_goals_match_lowered'] = True
        assert gates.sha_file(PROOF / 'lib/scan_goal.py') == ledger['tool']['scan_goal_sha256'], 'scan_goal.py is not the recorded version'
        scan_log = run / 'scan_goal.log'
        execute([sys.executable, PROOF / 'lib/scan_goal.py', *sorted((PKG / 'proof/lowered').glob('*/*_goal.v'))], 'scan_goal', 600)
        scan_text = (run / 'scan_goal.log').read_text()
        total = re.search(r'TOTAL: (\d+) VCs, (\d+) LHS atoms examined, (\d+) VCs with duplicate-address LHS in (\d+) files', scan_text)
        assert total and int(total.group(1)) > 0 and total.group(3) == '0', 'scan_goal (defect B1): duplicate-address LHS found:\n' + scan_text[-2000:]
        status['scan_goal'] = total.group(0)
        status['gates']['goal_scan_b1'] = True
        stop('qcp_goals')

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
        add('RvvLib', 'RvvLanes.v', PKG / 'contracts/rvv/RvvLanes.v')
        add('NeonLib', 'NeonLanes.v', PKG / 'contracts/neon/NeonLanes.v')
        add('RmaxCex', 'Cex.v', PKG / 'proof/bridge/Cex/Cex.v')
        for ns in ('RmaxRvv', 'RmaxNeon'):
            add(ns, 'Lanes.v', PKG / 'proof/coq' / ns / 'Lanes.v')
            add(ns, 'rmax_array_strategy_goal.v', PKG / 'proof/lowered' / ns / 'rmax_array_strategy_goal.v', goal=True)
            add(ns, 'rmax_array_strategy_proof.v', PKG / 'proof/coq' / ns / 'rmax_array_strategy_proof.v')
            add(ns, 'rmax_array_strategy_final.v', PKG / 'proof/coq' / ns / 'rmax_array_strategy_final.v')
        add('RmaxNeon', 'Model.v', PKG / 'contracts/neon/Model.v')
        add('RmaxBridge', 'Model.v', PKG / 'proof/coq/RmaxBridge/Model.v')
        add('RmaxBridge', 'bridge_goal.v', PKG / 'proof/lowered/RmaxBridge/bridge_goal.v', goal=True)
        add('RmaxBridge', 'bridge_checked.v', PKG / 'proof/coq/RmaxBridge/bridge_checked.v')
        add('RmaxCmp', 'comparator_goal.v', PKG / 'proof/lowered/RmaxCmp/comparator_goal.v', goal=True)
        add('RmaxCmp', 'comparator_checked.v', PKG / 'proof/coq/RmaxCmp/comparator_checked.v')
        units = [('RmaxBridge', 'bridge', ('bridge_checked', 'Checked')),
                 ('RmaxCmp', 'comparator', ('comparator_checked', 'CheckedComparator'))]
        rvv_header = (PKG / 'proof/coq/RmaxRvv/header.v.in').read_text()
        rvv_hand = (PKG / 'proof/coq/RmaxRvv/kernel.hand.v').read_text()
        for vlen in VLENS:
            ns = 'RmaxRvv%d' % vlen
            add(ns, 'Model.v', source=run / 'units' / ns / 'Model.v')
            goal_path = PKG / 'proof/lowered' / ns / 'kernel_goal.v'
            add(ns, 'kernel_goal.v', goal_path, goal=True)
            add(ns, 'kernel_checked.v', text=gen_units.rvv_checked(vlen, ns, goal_path.read_text(), rvv_header, rvv_hand))
            units.append((ns, 'kernel', ('kernel_checked', 'Checked_kernel')))
        add('RmaxNeon', 'kernel_goal.v', PKG / 'proof/lowered/RmaxNeon/kernel_goal.v', goal=True)
        add('RmaxNeon', 'kernel_checked.v', text=gen_units.neon_checked(
            (PKG / 'proof/lowered/RmaxNeon/kernel_goal.v').read_text(), (PKG / 'proof/coq/RmaxNeon/header.v.in').read_text(),
            (PKG / 'proof/coq/RmaxNeon/helpers.v').read_text(), (PKG / 'proof/coq/RmaxNeon/kernel.hand.v').read_text()))
        units.append(('RmaxNeon', 'kernel', ('kernel_checked', 'Checked_kernel')))
        for path in ['proof/witness/NonEmpty.v', 'proof/coq/RmaxRvv/kernel.hand.v', 'proof/coq/RmaxNeon/kernel.hand.v',
                     'proof/coq/RmaxNeon/helpers.v']:
            gates.check_no_forbidden_text(PKG / path)
        compile_modules(modules, run, flags, execute, args.jobs)
        status['freshly_compiled_local_modules'] = len(modules)
        status['gates']['compile'] = True
        stop('compile')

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

        # ---- the same counterexample on the ORIGINAL kernels at C level (NEON: qemu-aarch64, RVV: qemu-riscv64)
        status['cex_c_level'] = cexrun.run_gate(PKG, run, tools_dir, repo, tool.parent / 'stub-include')
        status['gates']['original_inequivalence_c_level'] = True

        # ---- differential tests of the intrinsic contract libraries against the real instructions
        status['difftest'] = difftest.run_difftest(PKG, run, flags, execute, tools_dir, VLENS, repo, tool.parent / 'stub-include')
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
        unit_declared = gates.declared_contracts(neon_unit)
        assert set(unit_declared) == {'qcp_assert'} and unit_declared['qcp_assert'][1] == \
            gates.declared_contracts(rvv_decls)['qcp_assert'][1], 'the NEON unit may declare only qcp_assert, with the RVV library contract'
        library = {'rvv': set(gates.declared_contracts(rvv_decls)), 'neon': set(neon_contracts) | set(unit_declared)}
        primitives = ledger['primitives']
        for name, info in primitives.items():
            body = comparator[comparator.index('unsigned int ' + name + '('):]
            assert gates.contract(body) == info['contract'], 'primitive contract differs from the ledger: ' + name
        closure, missing = {}, []
        queue = [('equivalent', None)]
        while queue:
            fn, context = queue.pop()
            if fn in closure:
                continue
            bodies = [b for b in defs.get(fn, []) if (b[0], b[1]) in proved.get(fn, set())]
            isa = None if context is None else ('rvv' if context[0].startswith('RmaxRvv') else 'neon' if context[0] == 'RmaxNeon' else None)
            if bodies:
                closure[fn] = {'kind': 'proved', 'units': sorted({'%s/%s' % (ns, stem) for ns, stem, _ in bodies})}
                for ns, stem, body in bodies:
                    queue += [(c, (ns, stem)) for c in sorted(gates.callees(body))]
            elif isa and fn in library[isa]:
                closure[fn] = {'kind': 'library intrinsic', 'isa': isa}
            elif context is not None and context[0] == 'RmaxCmp' and fn in primitives:
                closure[fn] = {'kind': 'primitive (ledger)', 'note': primitives[fn]['note']}
            else:
                missing.append(fn)
                closure[fn] = None
        status['call_closure'] = closure
        for vlen in VLENS:
            assert 'RmaxRvv%d/kernel' % vlen in closure[RVV_FN]['units'], 'RVV kernel not proved at VLEN %d' % vlen
        assert 'RmaxNeon/kernel' in closure[NEON_FN]['units'], 'NEON kernel not proved'
        assert not missing, 'Call closure: no proved body or library contract for ' + ', '.join(sorted(missing))
        status['gates']['call_closure'] = True
        assert gates.sha_file(PKG / 'spec.c') == status['spec_sha256'], 'spec.c changed during checking'
        assert not (args.update_lowered or args.stop_after), 'development switches cannot produce a passing run'
        status.update(passed=True, reused_experiment_vo_files=False, limits=ledger['limits'], completeness='conditional on [VEKTO-C-017] (no NaN in Init and X; awaiting P-NaN ruling), narrower than the original spec; original kernels NOT equivalent (Cex.v + C-level QEMU run)')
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
