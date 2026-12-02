#!/usr/bin/env python3
"""The only final entry of the s8-rmax package (NEON u32-acc2  vs  RVV u8v).

  python3 proof/check.py --jobs 32 --run-dir <empty dir>

Everything is rebuilt in a fresh run directory. Gates, in order:
  identity            impl/, variants/, shim/ templates match ledger.json
  lowering            rvv_ptr_lower regenerates proof/lowered/{rvv-orig,rvv-fixed,neon} byte for byte
  units               RVV kernel unit is token-identical to the lowered kernel; bridge unit = bridge.c + spec.c::equivalent
  qcp_goals           QCP regenerates every goal file (bridge, 9 RVV units x VLEN 128/256/512, strategies) = proof/lowered
  compile             every Coq module is compiled from scratch (Checked_* : VC_Correct)
  final_check         module-type instantiation of every VC_Correct
  print_assumptions   Print Assumptions of every obligation against proof/assumptions-allowlist.txt
  witness             non-emptiness of the Require of spec.c::equivalent
  call_closure        every function called (transitively) from spec.c::equivalent has a proved body in this run
  intrinsic_difftest  every named Coq function of the intrinsic contract libraries is re-run against the real instructions (QEMU)
  original_counterexample  the ORIGINAL RVV kernel differs from the ORIGINAL NEON kernel on QEMU (rvv_ta_all_1s=true); V-006 does not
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
import difftest  # noqa: E402
import cexgate  # noqa: E402
from parallel import compile_modules  # noqa: E402

VLENS = (128, 256, 512)
STEMS = ['shim_assert', 'shim_vsetvl', 'shim_copy', 'shim_vle8m8', 'shim_vmax', 'shim_vle8m1', 'shim_vredmax', 'shim_vmvxs', 'kernel']
STRATEGIES = ['rmax_char', 'mod1']
NEON_SHIMS = ['qcp_assert', 'qcp_max_s8', 'qcp_read_s8', 'qcp_lane8', 'qcp_pack8', 'vdupq_n_s8', 'vld1q_s8', 'vmaxq_s8',
              'qcp_vget_low_s8', 'qcp_vget_high_s8', 'vpmax_s8', 'vget_lane_s8']
NEON_STEMS = NEON_SHIMS + ['kernel']
NEON_STRATEGY = 'byte_arrays'
RVV_KERNEL = 'xnn_s8_rmax_ukernel__rvv_u8v'
NEON_KERNEL = 'xnn_s8_rmax_ukernel__neon_u32_acc2'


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
        with log.open('w') as output:
            result = subprocess.run(command, cwd=cwd, stdout=output, stderr=output, timeout=timeout)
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
        patched = run / 'variant-check.c'
        execute(['patch', '-o', patched, PKG / 'impl/s8-rmax-rvv-u8v.c', PKG / 'variants/b_fixed.patch'], 'variant-patch')
        assert gates.sha_file(patched) == ledger['sources']['variants/s8-rmax-rvv-u8v.fixed.c']['sha256'], \
            'variant is not impl + b_fixed.patch'
        spec_text = (PKG / 'spec.c').read_text()
        assert [m for m in re.findall(r'(?m)^[A-Za-z_][\w \*]*\b(\w+)\s*\([^;{]*\)\s*(?:/\*@(?:(?!\*/).)*\*/)?\s*\{', spec_text, re.S)] == ['equivalent'], \
            'spec.c must define exactly `equivalent`'
        libs = ledger['intrinsic_contract_libraries']
        for entry in libs['neon']['files'] + libs['rvv']['files'] + libs['difftest_harness']:
            assert gates.sha_file(PKG / entry['path']) == entry['sha256'], 'Intrinsic contract library / difftest file changed: ' + entry['path']
        status['gates']['identity'] = True

        # ---- lowering by the deterministic rule tool
        root = PKG / 'tools-vendor/root'
        tool = root / 'tools/rvv_ptr_lower/rvv_ptr_lower.py'
        assert gates.sha_file(tool) == ledger['tool']['rvv_ptr_lower_sha256'], 'rvv_ptr_lower is not the recorded version'
        for entry in ledger['lowering']:
            out = run / 'lowering' / entry['name']
            out.mkdir(parents=True)
            command = [sys.executable, tool, PKG / entry['input'], '--out-dir', out, '--config', tool.parent / 'config.json']
            if entry['isa'] != 'rvv':
                command += ['--isa', entry['isa']]
            execute(command, 'lower-' + entry['name'], 300, cwd=root)
            produced = sorted(p.name for p in out.iterdir())
            for name in produced:
                compare(out / name, PKG / entry['lowered_dir'] / name, 'Lowering')
            assert produced == sorted(p.name for p in (PKG / entry['lowered_dir']).iterdir()), 'lowered file set differs: ' + entry['name']
        status['gates']['lowering'] = True

        # ---- units
        slp = ['-slp', str(PKG / 'proof/c/RmaxRvv'), 'RmaxRvv']
        unit_jobs = []          # (namespace, stem, unit .c path, extra qcp args)
        expanded = {}           # (namespace, stem) -> preprocessed text
        for vlen in VLENS:
            ns = 'RmaxRvv%d' % vlen
            udir = run / 'units' / ns
            gen_units.generate(vlen, udir, PKG)
            lowered = (PKG / 'proof/lowered/rvv-fixed/s8-rmax-rvv-u8v.fixed.lowered.c').read_text()
            lowered_fn = lowered[lowered.index('void ' + RVV_KERNEL + '('):]
            unit_fn = (udir / 'kernel.c').read_text()
            unit_fn = unit_fn[unit_fn.index('void ' + RVV_KERNEL + '('):]
            assert gates.tokens(unit_fn) == gates.tokens(lowered_fn), 'RVV kernel unit is not token-identical to the lowered kernel (VLEN %d)' % vlen
            for stem in STEMS:
                unit_jobs.append((ns, stem, udir / (stem + '.c'), slp))
        neon_slp = ['-slp', str(PKG / 'proof/c/RmaxNeon'), 'RmaxNeon']
        for stem in NEON_SHIMS:
            unit_jobs.append(('RmaxNeon', stem, PKG / 'shim/neon/units' / (stem + '.c'), neon_slp))
        gates.check_neon_contracts(PKG, NEON_SHIMS)
        neon_unit = (PKG / 'proof/units/neon/kernel.c').read_text()
        unit_jobs.append(('RmaxNeon', 'kernel', PKG / 'proof/units/neon/kernel.c', neon_slp))
        neon_lowered = (PKG / 'proof/lowered/neon/s8-rmax-neon-u32-acc2.normalized.c').read_text()
        marker = 'void ' + NEON_KERNEL + '('
        assert gates.tokens(neon_unit[neon_unit.index(marker):]) == gates.tokens(neon_lowered[neon_lowered.index(marker):]), \
            'NEON kernel unit is not token-identical to the lowered kernel'
        simd_header = (PKG / 'impl/s8-neon.h').read_text()
        for fn in ['xnn_set1_s8', 'xnn_loadu_s8', 'xnn_max_s8', 'xnn_reduce_max_s8']:
            assert gates.fn_tokens(neon_unit, fn) == gates.fn_tokens(simd_header, fn), 'NEON wrapper differs from impl/s8-neon.h: ' + fn
        for line in ['typedef int8x16_t xnn_simd_s8_t;', '#define xnn_simd_size_s8 16',
                     '#define xnn_simd_bytes_s8 (xnn_simd_size_s8 * sizeof(int8_t))']:
            assert line in simd_header and line in neon_unit, 'NEON simd definition differs from impl/s8-neon.h: ' + line
        bdir = run / 'units' / 'RmaxBridge'
        bdir.mkdir(parents=True)
        bridge_text = (PKG / 'proof/bridge/bridge.c').read_text()
        equivalent = spec_text[spec_text.index('int equivalent('):]
        norm = lambda t: re.sub(r'\s+', ' ', t)
        for line in re.findall(r'(?m)^(?:/\*@ Import[^\n]*\*/|typedef[^\n]*;)$', spec_text):
            assert norm(line) in norm(bridge_text), 'spec.c preamble line absent from bridge.c: ' + line
        extern = re.search(r'/\*@ Extern Coq.*?\*/', spec_text, re.S).group()
        assert norm(extern) in norm(bridge_text), 'spec.c Extern differs from bridge.c'
        (bdir / 'bridge.c').write_text(bridge_text + '\n' + equivalent)
        unit_jobs.append(('RmaxBridge', 'bridge', bdir / 'bridge.c', []))
        # contract identity: the contract of each callee in bridge.c equals the contract of its kernel unit
        for vlen in VLENS:
            text = (run / 'units' / ('RmaxRvv%d' % vlen) / 'kernel.c').read_text()
            bridge_contract = re.search(r'void ' + RVV_KERNEL + r'\(.*?\)\s*(/\*@ With.*?\*/)', bridge_text, re.S).group(1)
            assert gates.contract(text[text.index('void ' + RVV_KERNEL):]) == gates.contract(bridge_contract), 'RVV contract differs from bridge.c'
        text = neon_unit
        bridge_contract = re.search(r'void ' + NEON_KERNEL + r'\(.*?\)\s*(/\*@ With.*?\*/)', bridge_text, re.S).group(1)
        assert gates.contract(text[text.index('void ' + NEON_KERNEL):]) == gates.contract(bridge_contract), 'NEON contract differs from bridge.c'
        status['gates']['units'] = True

        def run_qcp(job):
            ns, stem, path, extra = job
            work = run / 'qcp' / ns / stem
            work.mkdir(parents=True)
            flat = work / (stem + '.c')
            execute(['gcc', '-E', '-P', '-CC', '-nostdinc', path, '-o', flat], '%s-%s-cpp' % (ns, stem), 120)
            execute(['qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info',
                     '--input-file=' + str(flat), '--coq-output-dir=' + str(work), '--coq-logic-path=' + ns, *extra],
                    '%s-%s-qcp' % (ns, stem), 300)
            return job, flat.read_text(), work / (stem + '_goal.v')

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results = list(pool.map(run_qcp, unit_jobs))
        for (ns, stem, path, extra), text, fresh in results:
            expanded[ns, stem] = text
            compare(fresh, PKG / 'proof/lowered' / ns / fresh.name, 'QCP goal')

        strategy = Path(shutil.which('qcp')).resolve().parent / 'StrategyCheck'
        for name in STRATEGIES:
            sdir = run / 'strategy' / name
            sdir.mkdir(parents=True)
            execute([strategy, '--arch=64', '--endian=little', '--no-exec-info',
                     '--input-file=' + str(PKG / 'proof/c/RmaxRvv' / (name + '.strategies')),
                     '--coq-output-dir=' + str(sdir), '--coq-logic-path=RmaxRvv'], name + '-strategy')
            compare(sdir / (name + '_strategy_goal.v'), PKG / 'proof/lowered/RmaxRvv' / (name + '_strategy_goal.v'), 'Strategy goal')
        sdir = run / 'strategy' / ('RmaxNeon-' + NEON_STRATEGY)
        sdir.mkdir(parents=True)
        execute([strategy, '--arch=64', '--endian=little', '--no-exec-info',
                 '--input-file=' + str(PKG / 'proof/c/RmaxNeon' / (NEON_STRATEGY + '.strategies')),
                 '--coq-output-dir=' + str(sdir), '--coq-logic-path=RmaxNeon'], 'neon-' + NEON_STRATEGY + '-strategy')
        compare(sdir / (NEON_STRATEGY + '_strategy_goal.v'), PKG / 'proof/lowered/RmaxNeon' / (NEON_STRATEGY + '_strategy_goal.v'), 'Strategy goal')
        status['gates']['qcp_goals_match_lowered'] = True

        # ---- Coq modules
        modules = []
        coq = run / 'coq'
        flags = config['flags'][2:]
        for ns in ['RmaxSpec', 'VektoSpec', 'RmaxRvv', 'RmaxNeon', 'RmaxBridge'] + ['RmaxRvv%d' % v for v in VLENS]:
            (coq / ns).mkdir(parents=True, exist_ok=True)
            flags += ['-Q', str(coq / ns), ns]

        def add(ns, name, source=None, text=None, goal=False):
            if source is not None:
                gates.check_no_forbidden_text(source, goal)
                text = Path(source).read_text()
            (coq / ns / name).write_text(text)
            modules.append({'namespace': ns, 'name': name, 'path': str(coq / ns / name)})

        add('RmaxSpec', 'RmaxSpec.v', PKG / 'proof/bridge/RmaxSpec.v')
        add('VektoSpec', 'Observation.v', PKG / 'spec/observation.v')
        add('RmaxRvv', 'Lanes.v', PKG / 'proof/coq/RmaxRvv/Lanes.v')
        for name in STRATEGIES:
            add('RmaxRvv', name + '_strategy_goal.v', PKG / 'proof/lowered/RmaxRvv' / (name + '_strategy_goal.v'), goal=True)
            add('RmaxRvv', name + '_strategy_proof.v', PKG / 'proof/coq/RmaxRvv' / (name + '_strategy_proof.v'))
        add('RmaxNeon', 'Model.v', PKG / 'proof/coq/RmaxNeon/Model.v')
        add('RmaxNeon', 'Lanes.v', PKG / 'proof/coq/RmaxNeon/Lanes.v')
        add('RmaxNeon', NEON_STRATEGY + '_strategy_goal.v', PKG / 'proof/lowered/RmaxNeon' / (NEON_STRATEGY + '_strategy_goal.v'), goal=True)
        add('RmaxNeon', NEON_STRATEGY + '_strategy_proof.v', PKG / 'proof/coq/RmaxNeon' / (NEON_STRATEGY + '_strategy_proof.v'))
        add('RmaxBridge', 'bridge_goal.v', PKG / 'proof/lowered/RmaxBridge/bridge_goal.v', goal=True)
        add('RmaxBridge', 'bridge_checked.v', PKG / 'proof/bridge/RmaxBridge/bridge_checked.v')
        header = (PKG / 'proof/coq/RmaxRvv/header.v.in').read_text()
        units = [('RmaxBridge', 'bridge', ('bridge_checked', 'CheckedBridge'))]
        for vlen in VLENS:
            ns = 'RmaxRvv%d' % vlen
            sub = lambda t: t.replace('@N@', str(vlen)).replace('@N8@', str(vlen // 8))
            add(ns, 'Model.v', text=sub((PKG / 'proof/coq/RmaxRvv/Model.v.in').read_text()))
            gates.check_no_forbidden_text(PKG / 'proof/coq/RmaxRvv/Model.v.in')
            for stem in STEMS:
                add(ns, stem + '_goal.v', PKG / 'proof/lowered' / ns / (stem + '_goal.v'), goal=True)
                bodyfile = PKG / 'proof/coq/RmaxRvv' / (stem + '.body.v')
                gates.check_no_forbidden_text(bodyfile)
                text = header.replace('@NS@', ns).replace('@STEM@', stem) + sub(bodyfile.read_text()) + 'End Checked_%s.\n' % stem
                add(ns, stem + '_checked.v', text=text)
                units.append((ns, stem, (stem + '_checked', 'Checked_' + stem)))
        neon_header = (PKG / 'proof/coq/RmaxNeon/header.v.in').read_text()
        for stem in NEON_STEMS:
            add('RmaxNeon', stem + '_goal.v', PKG / 'proof/lowered/RmaxNeon' / (stem + '_goal.v'), goal=True)
            bodyfile = PKG / 'proof/coq/RmaxNeon' / (stem + '.body.v')
            gates.check_no_forbidden_text(bodyfile)
            text = neon_header.replace('@STEM@', stem) + bodyfile.read_text() + 'End Checked_%s.\n' % stem
            add('RmaxNeon', stem + '_checked.v', text=text)
            units.append(('RmaxNeon', stem, (stem + '_checked', 'Checked_' + stem)))
        compile_modules(modules, run, flags, execute, args.jobs)
        status['freshly_compiled_local_modules'] = len(modules)
        status['gates']['compile'] = True

        obligations = gates.proof_obligations(run, units)
        final_check = run / 'FinalCheck.v'
        final_check.write_text(gates.final_check_text(units, obligations))
        execute(['qcp-env', 'coqc', *flags, final_check], 'FinalCheck', 3600)
        status['gates']['final_check_modules'] = True
        status['assumptions'] = gates.check_assumptions(run, obligations, PROOF / 'assumptions-allowlist.txt')
        status['gates']['print_assumptions'] = True

        witness, statement = gates.build_witness(PKG, run, PKG / 'proof/lowered/RmaxBridge/bridge_goal.v')
        execute(['qcp-env', 'coqc', *flags, witness], 'Witness', 300)
        status['witness_axioms'] = gates.check_witness_log(run, PROOF / 'assumptions-allowlist.txt')
        status['witness_statement'] = statement
        status['gates']['nonemptiness_witness'] = True

        # ---- differential tests of the intrinsic contract libraries against the real instructions
        status['difftest'] = difftest.run_difftest(PKG, run, flags, execute,
                                                   repo_root() / 'research/sol-pipeline-comparison-20261030/tools', VLENS)
        status['gates']['intrinsic_difftest'] = True

        # ---- the original RVV kernel is not equivalent to the original NEON kernel (QEMU), the repaired variant is
        status['cex'] = cexgate.run(PKG, run, repo_root() / 'research/sol-pipeline-comparison-20261030/tools', VLENS)
        status['gates']['original_counterexample'] = True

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
        closure, missing, queue = {}, [], ['equivalent']
        while queue:
            fn = queue.pop()
            if fn in closure:
                continue
            bodies = [b for b in defs.get(fn, []) if (b[0], b[1]) in proved.get(fn, set())]
            if not bodies:
                missing.append(fn)
                closure[fn] = None
                continue
            closure[fn] = sorted({(ns, stem) for ns, stem, _ in bodies})
            for ns, stem, body in bodies:
                queue += sorted(gates.callees(body))
        status['call_closure'] = {k: v for k, v in closure.items()}
        # the RVV kernel must be proved at every VLEN
        for vlen in VLENS:
            assert ('RmaxRvv%d' % vlen, 'kernel') in {tuple(x) for x in (closure.get(RVV_KERNEL) or [])}, 'RVV kernel not proved at VLEN %d' % vlen
        assert not missing, 'Call closure: no proved body for ' + ', '.join(sorted(missing))
        status['gates']['call_closure'] = True
        assert gates.sha_file(PKG / 'spec.c') == status['spec_sha256'], 'spec.c changed during checking'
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
