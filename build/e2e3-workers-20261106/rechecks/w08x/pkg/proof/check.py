#!/usr/bin/env python3
"""The only final entry of the f32-ibilinear package (A = SSE u8, B = RVV u4v).

  python3 proof/check.py --jobs 32 --run-dir <empty dir>

Everything is rebuilt in a fresh run directory. Gates, in order:
  identity            impl/ (sha256), intrinsic contract library, difftest harness, spec.c shape
  lowering            rvv_ptr_lower (vendored) regenerates proof/lowered/rvv and proof/lowered/x86 byte for byte
  units               RVV kernel unit == lowered kernel + contract + 2 loop invariants (token identical);
                      SSE kernel unit == normalized (X-C) kernel + bridge.c contract + loop invariants/assert (token identical);
                      bridge unit = bridge.c + spec.c::equivalent; callee contracts coincide
  contract_equality   the contract (return type, name, parameter list, With/Require/Ensure) of each kernel, as written in the unit that proves its
                      body (RVV VLEN 128/256/512, SSE) and in the bridge/spec unit that uses it, == proof/bridge/bridge.c, token for token, whitespace-only
                      normalisation (the only exception: the `restrict` qualifier of the parameters, which the bridge omits); checked
                      (on the QCP inputs, after gcc -E and before the QCP runs); mutation self-test: every single-edit mutant is rejected
  qcp_goals           QCP regenerates every goal file (bridge, RVV unit x VLEN 128/256/512, SSE unit, strategies) = proof/lowered
  compile             every Coq module is compiled from scratch (Checked_* : VC_Correct)
  final_check         module-type instantiation of every VC_Correct
  print_assumptions   Print Assumptions of every obligation against proof/assumptions-allowlist.txt
  witness             non-emptiness of the Require of spec.c::equivalent
  intrinsic_difftest  named Coq lane functions of the RVV intrinsic contracts vs real instructions (QEMU), of the SSE contracts vs native gcc
  call_closure        every function called (transitively) from spec.c::equivalent has a proved body in this run or is an
                      intrinsic of the reviewed contract library
The run passes only if all gates pass. There is no partial-run switch (no --stop-after/--only/--update*): the only options are --jobs and --run-dir.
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
import gen_checked  # noqa: E402
import gen_sse_unit  # noqa: E402
import rvv_difftest  # noqa: E402
import contract_eq  # noqa: E402
import sse_difftest  # noqa: E402
from parallel import compile_modules  # noqa: E402

VLENS = (128, 256, 512)
RVV_KERNEL = 'xnn_f32_ibilinear_ukernel__rvv_u4v'
SSE_KERNEL = 'xnn_f32_ibilinear_ukernel__sse_u8'
STRATEGIES = ['float_array', 'ptr_array', 'uint_full_undef']
LOWERED_RVV = ['f32-ibilinear-rvv-u4v.lowered.c', 'f32-ibilinear-rvv-u4v.lowering.json',
               'f32-ibilinear-rvv-u4v.normalized.c', 'qcp_rvv_ptr_ops.h', 'qcp_rvv_ptr_ops.proto.h']
LOWERED_X86 = ['f32-ibilinear-sse-u8.lowering.json', 'f32-ibilinear-sse-u8.normalization.json',
               'f32-ibilinear-sse-u8.normalized.c', 'qcp_x86_ptr_ops.h', 'qcp_x86_ptr_ops.proto.h']
HAND_COQ = ['proof/bridge/IbSpec/IbSpec.v', 'proof/bridge/Refl.v', 'spec/observation.v', 'shim/rvv/RvvLanes.v',
            'shim/rvv/Model.v.in', 'proof/coq/IbRvv/Lanes.v', 'proof/coq/IbRvv/header.v.in', 'proof/coq/IbRvv/tac.v.in',
            'proof/bridge/IbBridge/bridge_checked.v', 'proof/coq/IbStrat/float_array_strategy_proof.v',
            'proof/coq/IbStrat/ptr_array_strategy_proof.v', 'proof/coq/IbStrat/uint_full_undef_strategy_proof.v',
            'shim/x86/SseLanes.v', 'shim/x86/Model.v', 'proof/coq/IbSse/Lanes.v', 'proof/coq/IbSse/header.v.in',
            'proof/coq/IbSse/tac.v.in']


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
    os.environ['RVV_PTR_LOWER_REPO'] = str(repo_root())   # the rule tool resolves its toolchain paths against the repository root, whatever the depth of this package
    records = []
    status = {'passed': False, 'run_directory': str(run), 'package': str(PKG), 'parallel_jobs': args.jobs,
              'command_line': [sys.executable, *sys.argv], 'spec_sha256': gates.sha_file(PKG / 'spec.c'), 'records': records, 'gates': {}}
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

    status['inequivalence_of_original_kernels'] = 'not applicable: no inequivalence (the original SSE and RVV kernels are proved equivalent under C-008/C-013/C-014; no counterexample was found)'
    status['partial_run_switches'] = 'none: proof/check.py accepts only --jobs and --run-dir'
    status['contract_helper_functions_with_c_body'] = 'not applicable: checked below, the contract libraries shim/rvv/decls.h.in and shim/x86/decls.h contain declarations only (no function body)'

    def contract_gate(stage, bridge_text, spec_unit_text, kernel_texts):
        # COMMON-RULES gate requirement 1: exact equality of the callee contract (name, signature, With/Require/Ensure), whitespace-only normalisation
        # (plus the one documented exception: the `restrict` qualifier of the kernel units' parameters).
        results = []
        for isa, name, units in (('rvv', RVV_KERNEL, [('IbRvv%d' % v, 'kernel') for v in VLENS]), ('sse', SSE_KERNEL, [('IbSse', 'kernel')])):
            cb, tb = contract_eq.extract(bridge_text, name)
            cs, ts = contract_eq.extract(spec_unit_text, name)
            assert contract_eq.equal(cb, cs) and tb == ts == ';', '%s %s: bridge.c contract != contract in the bridge/spec unit' % (stage, name)
            assert 'restrict' not in cb[cb.index('/*@'):], 'restrict inside the contract annotation'
            for unit in units:
                ck, tk = contract_eq.extract(kernel_texts[unit], name)
                assert contract_eq.equal(ck, cb, modulo_restrict=True) and tk == '{', \
                    '%s %s: contract of the unit %s/%s that proves the body != contract of bridge.c' % (stage, name, unit[0], unit[1])
            # mutation self-test: single-edit mutants of either side must be rejected, whitespace-only edits accepted
            ck0 = contract_eq.extract(kernel_texts[units[0]], name)[0]
            n_mut = 0
            for side, text, other in (('bridge/spec side', spec_unit_text, ck0), ('kernel-proof side', kernel_texts[units[0]], cb)):
                for desc, mut in contract_eq.mutants(text, name):
                    n_mut += 1
                    try:
                        differs = not contract_eq.equal(contract_eq.extract(mut, name)[0], other, modulo_restrict=True)
                    except ValueError:
                        differs = True
                    assert differs, 'contract mutant not rejected (%s): %s' % (side, desc)
            ws = contract_eq.whitespace_variant(spec_unit_text, name)
            assert ws != spec_unit_text and contract_eq.equal(contract_eq.extract(ws, name)[0], ck0, modulo_restrict=True), 'whitespace-only edit rejected'
            assert n_mut == 18, n_mut
            results.append({'stage': stage, 'kernel': name, 'units': ['%s/%s' % u for u in units], 'contract_chars': len(cb),
                            'mutants_rejected': n_mut, 'whitespace_variant_accepted': True})
        status.setdefault('contract_equality', []).extend(results)

    try:
        # ---- identity
        gates.check_identity(PKG, ledger)
        spec_text = (PKG / 'spec.c').read_text()
        assert re.findall(r'(?m)^[A-Za-z_][\w \*]*\b(\w+)\s*\([^;{]*\)\s*(?:/\*@(?:(?!\*/).)*\*/)?\s*\{', spec_text, re.S) == ['equivalent'], \
            'spec.c must define exactly `equivalent`'
        lib = ledger['intrinsic_contract_libraries']['rvv']
        xlib = ledger['intrinsic_contract_libraries']['x86']
        for entry in lib['files'] + lib['difftest'] + xlib['files'] + xlib['difftest']:
            assert gates.sha_file(PKG / entry['path']) == entry['sha256'], 'Intrinsic contract library / difftest file changed: ' + entry['path']
        for entry in ledger['hand_written_coq']:
            assert gates.sha_file(PKG / entry['path']) == entry['sha256'], 'Hand-written Coq file changed: ' + entry['path']
        assert sorted(e['path'] for e in ledger['hand_written_coq']) == sorted(
            HAND_COQ + [str(p.relative_to(PKG)) for p in sorted((PKG / 'proof/coq/IbRvv/chunks').glob('*.v'))]
            + [str(p.relative_to(PKG)) for p in sorted((PKG / 'proof/coq/IbSse/chunks').glob('*.v'))]
            + ['proof/witness/NonEmpty.v']), 'ledger.hand_written_coq does not list exactly the hand-written Coq files'
        for decls_path in ('shim/rvv/decls.h.in', 'shim/x86/decls.h'):
            body = re.sub(r'/\*.*?\*/', '', (PKG / decls_path).read_text(), flags=re.S)
            assert '{' not in body and '}' not in body, 'contract library has a C function body (a helper with a body must be run in the difftest): ' + decls_path
        status['gates']['identity'] = True

        # ---- lowering by the deterministic rule tool
        root = PKG / 'tools-vendor/root'
        tool = root / 'tools/rvv_ptr_lower/rvv_ptr_lower.py'
        assert gates.sha_file(tool) == ledger['tool']['rvv_ptr_lower_sha256'], 'rvv_ptr_lower is not the recorded version'
        assert gates.sha_file(tool.parent / 'config.json') == ledger['tool']['config_sha256'], 'tool config changed'
        out = run / 'lowering' / 'rvv'
        out.mkdir(parents=True)
        execute([sys.executable, tool, PKG / 'impl/f32-ibilinear-rvv-u4v.c', '--out-dir', out, '--config', tool.parent / 'config.json'],
                'lower-rvv', 300, cwd=root)
        assert sorted(p.name for p in out.iterdir()) == sorted(LOWERED_RVV), 'unexpected lowering output set'
        for name in LOWERED_RVV:
            compare(out / name, PKG / 'proof/lowered/rvv' / name, 'Lowering')
        xout = run / 'lowering' / 'x86'
        xout.mkdir(parents=True)
        execute([sys.executable, tool, PKG / 'impl/f32-ibilinear-sse-u8.c', '--isa', 'x86', '--out-dir', xout, '--config', tool.parent / 'config.json'],
                'lower-x86', 300, cwd=root)
        assert sorted(p.name for p in xout.iterdir()) == sorted(LOWERED_X86), 'unexpected x86 lowering output set'
        for name in LOWERED_X86:
            compare(xout / name, PKG / 'proof/lowered/x86' / name, 'x86 lowering')
        status['gates']['lowering'] = True

        # ---- units
        slp = ['-slp', str(PKG / 'proof/c/IbStrat'), 'IbStrat']
        unit_jobs = []
        expanded = {}
        lowered = (PKG / 'proof/lowered/rvv/f32-ibilinear-rvv-u4v.lowered.c').read_text()
        lowered_fn = lowered[lowered.index('void ' + RVV_KERNEL + '('):]
        bridge_text = (PKG / 'proof/bridge/bridge.c').read_text()
        bridge_contract = re.search(r'void ' + RVV_KERNEL + r'\(.*?\)\s*(/\*@ With.*?\*/)', bridge_text, re.S).group(1)
        for vlen in VLENS:
            ns = 'IbRvv%d' % vlen
            udir = run / 'units' / ns
            gen_units.generate(vlen, udir, PKG)
            text = (udir / 'kernel.c').read_text()
            unit_fn = text[text.index('void ' + RVV_KERNEL + '('):]
            assert gates.tokens(unit_fn) == gates.tokens(lowered_fn), 'RVV kernel unit is not token-identical to the lowered kernel (VLEN %d)' % vlen
            assert gates.contract(unit_fn) == gates.contract(bridge_contract), 'RVV contract differs from bridge.c (VLEN %d)' % vlen
            unit_jobs.append((ns, 'kernel', udir / 'kernel.c', slp, udir))
        sse_dir = run / 'units' / 'IbSse'
        gen_sse_unit.generate(sse_dir, PKG)
        sse_norm = (PKG / 'proof/lowered/x86/f32-ibilinear-sse-u8.normalized.c').read_text()
        sse_norm_fn = sse_norm[sse_norm.index('void ' + SSE_KERNEL + '('):]
        sse_text = (sse_dir / 'kernel.c').read_text()
        sse_unit_fn = sse_text[sse_text.index('void ' + SSE_KERNEL + '('):]
        sse_bridge_contract = re.search(r'void ' + SSE_KERNEL + r'\(.*?\)\s*(/\*@ With.*?\*/)', bridge_text, re.S).group(1)
        assert gates.tokens(sse_unit_fn) == gates.tokens(sse_norm_fn), 'SSE kernel unit is not token-identical to the normalized kernel'
        assert gates.contract(sse_unit_fn) == gates.contract(sse_bridge_contract), 'SSE contract differs from bridge.c'
        for name in ('frontend.h', 'decls.h', 'Model.v'):
            assert (sse_dir / name).read_bytes() == (PKG / 'shim/x86' / name).read_bytes()
        unit_jobs.append(('IbSse', 'kernel', sse_dir / 'kernel.c', slp, sse_dir))
        bdir = run / 'units' / 'IbBridge'
        bdir.mkdir(parents=True)
        equivalent = spec_text[spec_text.index('void equivalent('):]
        norm = lambda t: re.sub(r'\s+', ' ', t)
        for line in re.findall(r'(?m)^(?:/\*@ Import[^\n]*\*/|typedef[^\n]*;|/\*@ include strategies[^\n]*\*/)$', spec_text):
            assert norm(line) in norm(bridge_text), 'spec.c preamble line absent from bridge.c: ' + line
        extern = re.search(r'/\*@ Extern Coq.*?\*/', spec_text, re.S).group()
        assert norm(extern) in norm(bridge_text), 'spec.c Extern differs from bridge.c'
        (bdir / 'bridge.c').write_text(bridge_text + '\n' + equivalent)
        unit_jobs.append(('IbBridge', 'bridge', bdir / 'bridge.c', slp, bdir))
        status['gates']['units'] = True

        # gcc -E of every unit (the QCP input), then the contract equality gate (before the expensive QCP runs), then QCP
        def run_cpp(job):
            ns, stem, path, extra, cwd = job
            work = run / 'qcp' / ns / stem
            work.mkdir(parents=True)
            flat = work / (stem + '.c')
            execute(['gcc', '-E', '-P', '-CC', '-nostdinc', path.name, '-o', flat], '%s-%s-cpp' % (ns, stem), 120, cwd=cwd)
            return flat

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            flats = list(pool.map(run_cpp, unit_jobs))
        for (ns, stem, path, extra, cwd), flat in zip(unit_jobs, flats):
            expanded[ns, stem] = flat.read_text()
        contract_gate('QCP inputs', bridge_text, expanded['IbBridge', 'bridge'], {k: v for k, v in expanded.items() if k[1] == 'kernel'})
        status['gates']['contract_equality'] = True

        def run_qcp(job_flat):
            (ns, stem, path, extra, cwd), flat = job_flat
            work = flat.parent
            execute(['qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info',
                     '--input-file=' + str(flat), '--coq-output-dir=' + str(work), '--coq-logic-path=' + ns, *extra],
                    '%s-%s-qcp' % (ns, stem), 7200 if ns == 'IbSse' else 1800)
            return (ns, stem, path, extra, cwd), flat.read_text(), work / (stem + '_goal.v')

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results = list(pool.map(run_qcp, zip(unit_jobs, flats)))
        for (ns, stem, path, extra, cwd), text, fresh in results:
            compare(fresh, PKG / 'proof/lowered' / ns / fresh.name, 'QCP goal')
        strategy = Path(shutil.which('qcp')).resolve().parent / 'StrategyCheck'
        for name in STRATEGIES:
            sdir = run / 'strategy' / name
            sdir.mkdir(parents=True)
            execute([strategy, '--arch=64', '--endian=little', '--no-exec-info',
                     '--input-file=' + str(PKG / 'proof/c/IbStrat' / (name + '.strategies')),
                     '--coq-output-dir=' + str(sdir), '--coq-logic-path=IbStrat'], name + '-strategy')
            compare(sdir / (name + '_strategy_goal.v'), PKG / 'proof/lowered/IbStrat' / (name + '_strategy_goal.v'), 'Strategy goal')
        status['gates']['qcp_goals_match_lowered'] = True

        # ---- Coq modules
        modules = []
        coq = run / 'coq'
        flags = config['flags'][2:]
        for ns in ['IbSpec', 'IbRvvLib', 'IbSseLib', 'VektoSpec', 'IbStrat', 'IbRvv', 'IbSse', 'IbBridge'] + ['IbRvv%d' % v for v in VLENS]:
            (coq / ns).mkdir(parents=True, exist_ok=True)
            flags += ['-Q', str(coq / ns), ns]

        def add(ns, name, source=None, text=None, goal=False):
            if source is not None:
                gates.check_no_forbidden_text(source, goal)
                text = Path(source).read_text()
            (coq / ns / name).write_text(text)
            modules.append({'namespace': ns, 'name': name, 'path': str(coq / ns / name)})

        add('IbSpec', 'IbSpec.v', PKG / 'proof/bridge/IbSpec/IbSpec.v')
        add('IbRvvLib', 'RvvLanes.v', PKG / 'shim/rvv/RvvLanes.v')
        add('VektoSpec', 'Observation.v', PKG / 'spec/observation.v')
        add('VektoSpec', 'Refl.v', PKG / 'proof/bridge/Refl.v')
        add('IbRvv', 'Lanes.v', PKG / 'proof/coq/IbRvv/Lanes.v')
        add('IbSseLib', 'SseLanes.v', PKG / 'shim/x86/SseLanes.v')
        add('IbSse', 'Lanes.v', PKG / 'proof/coq/IbSse/Lanes.v')
        for name in STRATEGIES:
            add('IbStrat', name + '_strategy_goal.v', PKG / 'proof/lowered/IbStrat' / (name + '_strategy_goal.v'), goal=True)
            add('IbStrat', name + '_strategy_proof.v', PKG / 'proof/coq/IbStrat' / (name + '_strategy_proof.v'))
        add('IbBridge', 'bridge_goal.v', PKG / 'proof/lowered/IbBridge/bridge_goal.v', goal=True)
        add('IbBridge', 'bridge_checked.v', PKG / 'proof/bridge/IbBridge/bridge_checked.v')
        units = [('IbBridge', 'bridge', ('bridge_checked', 'CheckedBridge'))]
        gates.check_no_forbidden_text(PKG / 'shim/rvv/Model.v.in')
        gates.check_no_forbidden_text(PKG / 'proof/coq/IbRvv/header.v.in')
        gates.check_no_forbidden_text(PKG / 'proof/coq/IbRvv/tac.v.in')
        for chunk in gen_checked.chunk_files(PKG):
            gates.check_no_forbidden_text(chunk)
        gates.check_no_forbidden_text(PKG / 'shim/x86/Model.v')
        gates.check_no_forbidden_text(PKG / 'proof/coq/IbSse/header.v.in')
        gates.check_no_forbidden_text(PKG / 'proof/coq/IbSse/tac.v.in')
        for chunk in gen_checked.chunk_files(PKG, 'IbSse'):
            gates.check_no_forbidden_text(chunk)
        add('IbSse', 'Model.v', PKG / 'shim/x86/Model.v')
        sse_goal = PKG / 'proof/lowered/IbSse/kernel_goal.v'
        add('IbSse', 'kernel_goal.v', sse_goal, goal=True)
        for chunk in gen_checked.chunk_files(PKG, 'IbSse'):
            idx = chunk.name.split('.')[0]
            add('IbSse', 'chunk_%s.v' % idx, text=gen_checked.chunk_text(PKG, 'IbSse', chunk, 'IbSse'))
        add('IbSse', 'kernel_checked.v', text=gen_checked.final_text(PKG, 'IbSse', sse_goal.read_text(), 'IbSse'))
        units.append(('IbSse', 'kernel', ('kernel_checked', 'Checked_kernel')))
        for vlen in VLENS:
            ns = 'IbRvv%d' % vlen
            sub = lambda t: t.replace('@L@', str(gen_units.LANES[vlen])).replace('@V@', str(vlen))
            add(ns, 'Model.v', text=sub((PKG / 'shim/rvv/Model.v.in').read_text()))
            goal_path = PKG / 'proof/lowered' / ns / 'kernel_goal.v'
            add(ns, 'kernel_goal.v', goal_path, goal=True)
            for chunk in gen_checked.chunk_files(PKG):
                idx = chunk.name.split('.')[0]
                add(ns, 'chunk_%s.v' % idx, text=gen_checked.chunk_text(PKG, ns, chunk))
            add(ns, 'kernel_checked.v', text=gen_checked.final_text(PKG, ns, goal_path.read_text()))
            units.append((ns, 'kernel', ('kernel_checked', 'Checked_kernel')))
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

        witness, statement = gates.build_witness(PKG, run, PKG / 'proof/lowered/IbBridge/bridge_goal.v')
        execute(['qcp-env', 'coqc', *flags, witness], 'Witness', 600)
        status['witness_axioms'] = gates.check_witness_log(run, PROOF / 'assumptions-allowlist.txt')
        status['witness_statement'] = statement
        status['gates']['nonemptiness_witness'] = True

        # ---- differential tests of the intrinsic contract library against the real instructions
        status['difftest'] = rvv_difftest.run_rvv_difftest(PKG, run, flags, execute,
                                                           repo_root() / 'research/sol-pipeline-comparison-20261030/tools', VLENS)
        status['difftest_sse'] = sse_difftest.run_sse_difftest(PKG, run, flags, execute, (1, 2))
        status['gates']['intrinsic_difftest'] = True

        # ---- call closure from equivalent
        decls_names = set()
        for vlen in VLENS:
            decls_names |= set(gates.declared_functions((run / 'units' / ('IbRvv%d' % vlen) / 'decls.h').read_text()))
        assert decls_names == set(lib['intrinsics']), 'intrinsic library names differ from ledger: %s' % sorted(decls_names ^ set(lib['intrinsics']))
        sse_decls = set(gates.declared_functions((sse_dir / 'decls.h').read_text()))
        assert sse_decls == set(xlib['intrinsics']), 'x86 intrinsic library names differ from ledger: %s' % sorted(sse_decls ^ set(xlib['intrinsics']))
        xproto = (PKG / 'proof/lowered/x86/qcp_x86_ptr_ops.proto.h').read_text()
        xwrappers = set(re.findall(r'(?m)^void (qcpo_\w+|qcp_copy_\w+)\(', xproto))
        assert xwrappers == {n for n in sse_decls if n.startswith(('qcpo_', 'qcp_copy_'))}, 'tool out-parameter wrappers differ from the x86 contract library'
        decls_names |= sse_decls
        proto = (PKG / 'proof/lowered/rvv/qcp_rvv_ptr_ops.proto.h').read_text()
        tool_wrappers = set(re.findall(r'(?m)^\w[\w \*]*?\b(qcp_p_\w+)\(', proto))
        assert tool_wrappers == {n for n in decls_names if n.startswith('qcp_p_')}, 'tool pointer-form wrappers differ from the contract library'
        proved = {}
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
            if bodies:
                closure[fn] = sorted({(ns, stem) for ns, stem, _ in bodies})
                for ns, stem, body in bodies:
                    queue += sorted(gates.callees(body))
            elif fn in decls_names:
                closure[fn] = 'intrinsic'
            else:
                missing.append(fn)
                closure[fn] = None
        status['call_closure'] = closure
        for vlen in VLENS:
            assert ('IbRvv%d' % vlen, 'kernel') in {tuple(x) for x in (closure.get(RVV_KERNEL) or [])}, 'RVV kernel not proved at VLEN %d' % vlen
        assert ('IbSse', 'kernel') in {tuple(x) for x in (closure.get(SSE_KERNEL) or [])}, 'SSE kernel not proved'
        assert not missing, 'Call closure: no proved body and not an intrinsic: ' + ', '.join(sorted(missing))
        status['gates']['call_closure'] = True
        assert gates.sha_file(PKG / 'spec.c') == status['spec_sha256'], 'spec.c changed during checking'
        status.update(passed=True, reused_experiment_vo_files=False)
    except BaseException as error:
        status['failure'] = str(error)[-3000:]
        raise
    finally:
        (run / 'status.json').write_text(json.dumps(status, indent=2) + '\n')
        print(json.dumps({'passed': status['passed'], 'gates': status['gates'],
                          'modules': status.get('freshly_compiled_local_modules')}), flush=True)


if __name__ == '__main__':
    main()
