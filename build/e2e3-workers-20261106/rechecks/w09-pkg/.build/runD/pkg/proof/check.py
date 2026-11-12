#!/usr/bin/env python3
"""The only final entry of the f32-velu (AVX2 rr1-lut4-p4-perm-u32  vs  RVV rr1-lut4-p4-perm-u2v) package.

  python3 proof/check.py --jobs 32 [--run-dir DIR]

Everything is rebuilt in a fresh run directory from a filtered copy of the package sources (no .vo / generated file of the
package is used).  Exit code 0 only if every gate passes:
  identity        impl/ sha256 (and equality with the XNNPACK files); pinned shared files
  tool            rvv_ptr_lower sha256 / stub-include / config pins; fresh lowering == proof/lowered
  contracts       reviewed per-ISA contract libraries: sha256, functional (no False / loose existentials), forwarding wrappers,
                  differential test against the real instructions (QEMU for RVV, native gcc for AVX2) with zero mismatches
  closure         every callee of every kernel has a contract in the library
  qcp             QCP regenerates the goals of every unit (kernels at VLEN 128/256/512, bridge units, x86 kernel)
  coq             every module compiled by this run (coqc <= --jobs concurrent, per-coqc timeout)
  assumptions     Print Assumptions of every proof obligation, only axioms of the allowlist
  witness         non-emptiness witness of spec.c::equivalent's Require
"""
from pathlib import Path
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

PROOF = Path(__file__).resolve().parent
PKG = PROOF.parent
sys.path.insert(0, str(PROOF / 'lib'))


def ensure_environment():
    if os.environ.get('QCP_COQ_FLAGS') and shutil.which('qcp') and shutil.which('coqc'):
        return
    if os.environ.get('VEKTO_ENV_REEXEC'):
        sys.exit('QCP environment not available after re-exec')
    cands = [Path(os.environ['QCP_ENV_EXEC'])] if os.environ.get('QCP_ENV_EXEC') else []
    cands += [p / '.local/qcp/env-exec.sh' for p in PKG.parents]
    for s in cands:
        if s.is_file():
            os.environ['VEKTO_ENV_REEXEC'] = '1'
            os.execv(str(s), [str(s), sys.executable, *sys.argv])
    sys.exit('cannot find .local/qcp/env-exec.sh; set QCP_ENV_EXEC')


ensure_environment()

import gates  # noqa: E402
import witness_gate  # noqa: E402
import runlib  # noqa: E402
from runlib import Run, compile_modules, sha_file  # noqa: E402

REPO = Path(os.environ.get('VEKTO_REPO', '/srv/home/yuechunsun/tools/lean'))
KERNEL_RVV = 'xnn_f32_velu_ukernel__rvv_rr1_lut4_p4_perm_u2v'
VLENS = (128, 256, 512)
COPY_IGNORE = shutil.ignore_patterns('*.vo', '*.vok', '*.vos', '*.glob', '.*.aux', '*.tmp', '__pycache__', 'dev', 'scratch',
                                     'logs', '.build', 'run-*', 'probe', 'out', 'shim-probe-include', 'zigcache*', 'exh', 'mut',
                                     'bin', 'run[0-9]*', 'final[0-9]*', 'smoke*', 'REPORT.md', 'SUPERVISOR-NOTICE*')
BRIDGE_PROOF_FILES = ['BridgeLogic', 'ListBridge', 'ComparatorLogic', 'WrapperLogic', 'float_array_strategy_proof', 'array_read_checked',
                      'comparator_strategy_proof', 'comparator_checked', 'bridge_checked', 'wrapper_strategy_proof', 'wrapper_checked']
BRIDGE_UNITS = {
    'array_read': 'EluBridge.array_read_checked.CheckedArrayRead',
    'bridge': 'EluBridge.bridge_checked.Checked',
    'comparator': 'EluBridge.comparator_checked.CheckedComparator',
    'wrapper': 'EluBridge.wrapper_checked.CheckedWrapper',
}


def module_type_fields(texts):
    table = {}
    for t in texts:
        for m in re.finditer(r'Module Type (\w+)\.(.*?)End \1\.', t, re.S):
            table[m.group(1)] = (re.findall(r'(?m)^\s*Axiom\s+proof_of_(\w+)\s*:', m.group(2)),
                                 re.findall(r'(?m)^\s*Include\s+(\w+)\s*\.', m.group(2)))
    return table


def obligations(units, extra_texts):
    """[(qualified module, field)] for every VC of every unit: fields of VC_Correct and of the included strategy types."""
    texts = [goal.read_text() for _, goal in units] + extra_texts
    table = module_type_fields(texts)

    def fields(name):
        axioms, includes = table[name]
        out = list(axioms)
        for i in includes:
            out += fields(i)
        return out
    result = []
    for module, goal in units:
        m = re.search(r'Module Type VC_Correct\.(.*?)End VC_Correct\.', goal.read_text(), re.S)
        ax = re.findall(r'(?m)^\s*Axiom\s+proof_of_(\w+)\s*:', m.group(1))
        for i in re.findall(r'(?m)^\s*Include\s+(\w+)\s*\.', m.group(1)):
            ax += fields(i)
        assert ax, module
        result += [(module, a) for a in ax]
    return result


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    ap = argparse.ArgumentParser()
    ap.add_argument('--jobs', type=int, default=32)
    ap.add_argument('--run-dir', type=Path)
    ap.add_argument('--rvv-only', action='store_true', help='development: skip the x86 gates; the exit code is then 3 (INCOMPLETE) at best')
    ap.add_argument('--dt-cases', type=int, default=500, help='differential-test cases per contract function and VLEN')
    args = ap.parse_args()
    assert 0 < args.jobs <= 32, '--jobs must be in 1..32'
    config = json.loads(Path(os.environ['QCP_COQ_FLAGS']).read_text())
    ledger = json.loads((PKG / 'ledger.json').read_text())
    if args.run_dir:
        R = args.run_dir.resolve()
        R.mkdir(parents=True, exist_ok=True)
        assert not any(R.iterdir()), 'run directory must be empty'
    else:
        (PKG / '.build').mkdir(exist_ok=True)
        R = Path(tempfile.mkdtemp(prefix='run-', dir=PKG / '.build')).resolve()
    run = Run(R, args.jobs)
    st = run.status
    st.update(run_directory=str(R), package=str(PKG), jobs=args.jobs, rvv_only=args.rvv_only)
    G = st['gates']
    print('Run:', R, flush=True)
    W = R / 'pkg'
    try:
        gates.check_identity(PKG, REPO, ledger)
        G['identity'] = True
        shutil.copytree(PKG, W, ignore=COPY_IGNORE)
        env = dict(os.environ)

        gates.tool_pin(REPO, ledger)
        st['tool'] = {'version': ledger['tool']['version'], 'sha256': ledger['tool']['rvv_ptr_lower_sha256']}
        fresh = {}
        for item in ledger['lowering']:
            if args.rvv_only and item['isa'] != 'rvv':
                continue
            out = R / 'lowered' / item['name']
            gates.lower(run, REPO, W, item, out)
            gates.compare_dirs(out, W / item['committed'])
            fresh[item['name']] = out
        G['tool_pin_and_lowering'] = True

        rv = W / 'contracts/rvv'
        for rel, want in ledger['contract_libraries']['rvv']['files'].items():
            assert sha_file(W / rel) == want, 'contract library file changed: ' + rel
        named, fwd = gates.audit_contract_library((rv / 'contracts.h.in').read_text(), (rv / 'Lanes.v').read_text(),
                                                  (fresh['rvv'] / 'qcp_rvv_ptr_ops.h').read_text())
        st['rvv_contracts'] = {'functions': named, 'forwarding_wrappers': fwd}
        G['contract_library_audit_rvv'] = True

        import gen_units
        import gen_body
        import prepare
        manifest = json.loads((W / 'proof/manifest.json').read_text())
        (R / 'build').mkdir()
        slp_rvv = ['-slp', str(W / 'proof/c/VektoElu'), 'VektoElu']
        slp_br = ['-slp', str(W / 'proof/c/EluBridge'), 'EluBridge']
        strat = Path(shutil.which('qcp')).resolve().parent / 'StrategyCheck'
        gen_dir = R / 'build/br/gen'
        gen_dir.mkdir(parents=True)

        def kernel_unit(v):
            u = R / 'build' / ('u%d' % v)
            gen_units.generate(str(W), v, str(u), str(fresh['rvv'] / 'f32-velu-rvv-rr1-lut4-p4-perm-u2v.lowered.c'))
            (R / 'build' / ('m%d' % v)).mkdir()
            (R / 'build' / ('m%d' % v) / 'Model.v').write_text((rv / 'Model.v.in').read_text().replace('@N@', str(2 * v // 32)))
            run.execute(['gcc', '-E', '-P', '-CC', '-nostdinc', 'kernel.c', '-o', 'kflat.c'], 'cpp-kernel%d' % v, 300, cwd=u)
            run.execute(['qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info', '--input-file=kflat.c',
                         '--coq-output-dir=.', '--coq-logic-path=VektoElu%d' % v, *slp_rvv], 'qcp-kernel%d' % v, 1800, cwd=u)
            gates.check_closure((u / 'kflat.c').read_text(), KERNEL_RVV, set(named) | {'assert'}, fwd)
            gen_body.generate_proof(str(W), v, str(u), 'kflat', str(u / 'kflat_proof.v'))

        def strategy_goals(directory, ns, stems, dest, committed=None):
            for s in stems:
                o = R / 'build' / ('strat-%s-%s' % (ns, s))
                o.mkdir()
                run.execute([strat, '--arch=64', '--endian=little', '--no-exec-info',
                             '--input-file=%s' % (W / 'proof/c' / directory / (s + '.strategies')),
                             '--coq-output-dir=%s' % o, '--coq-logic-path=%s' % ns], 'strategy-%s-%s' % (ns, s), 600)
                g = o / (s + '_strategy_goal.v')
                if committed is not None:
                    assert g.read_bytes() == (committed / g.name).read_bytes(), 'strategy goal drift: ' + g.name
                shutil.copyfile(g, dest / g.name)

        def bridge_units():
            strategy_goals('EluBridge', 'EluBridge', ['float_array', 'comparator', 'wrapper'], gen_dir)
            review, _ = prepare.review_units(manifest)
            for (ns, stem), text in review.items():
                q = R / 'build/br' / ('q_' + stem)
                q.mkdir()
                raw = q / (stem + '_in.c')
                prepare.write_unit(W / 'proof/bridge/bridge.c', text, raw)
                run.execute(['gcc', '-E', '-P', '-CC', '-nostdinc', raw, '-o', q / (stem + '.c')], 'cpp-bridge-' + stem, 300)
                run.execute(['qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info',
                             '--input-file=%s' % (q / (stem + '.c')), '--coq-output-dir=%s' % gen_dir,
                             '--coq-logic-path=EluBridge', *slp_br], 'qcp-bridge-' + stem, 1800)

        tasks = [('kernel%d' % v, (lambda v=v: kernel_unit(v))) for v in VLENS]
        tasks.append(('bridge', bridge_units))
        tasks.append(('strategy-rvv', lambda: strategy_goals('VektoElu', 'VektoElu', ['float_array'], W / 'proof/coq/VektoElu',
                                                              W / 'proof/coq/VektoElu')))
        run.parallel(tasks, workers=len(tasks))
        G['qcp_goal_generation'] = True
        G['call_closure_rvv'] = True
        G['strategy_goals_match_committed'] = True

        mods = [W / 'contracts/rvv/Lanes.v', W / 'spec/observation.v', W / 'x86/contracts/avx2/Lanes.v']
        mods += [W / 'proof/bridge/EluSpec' / (n + '.v') for n in ('EluSpec', 'EluConsts', 'EluChain')]
        mods += [W / 'proof/coq/VektoElu' / (n + '.v') for n in ('float_array_strategy_goal', 'float_array_strategy_proof')]
        mods += [W / 'x86/proof' / (n + '.v') for n in ('EluX86', 'EluBridge1', 'EluBridge2')]
        mods += [W / 'proof/bridge/EluBridge' / (n + '.v') for n in BRIDGE_PROOF_FILES]
        mods += [gen_dir / (n + '.v') for n in ('array_read_goal', 'bridge_goal', 'comparator_goal', 'wrapper_goal',
                                                'float_array_strategy_goal', 'comparator_strategy_goal', 'wrapper_strategy_goal')]
        for v in VLENS:
            b = R / 'build'
            mods += [b / ('m%d' % v) / 'Model.v', b / ('u%d' % v) / 'kflat_goal.v', b / ('u%d' % v) / 'kflat_proof.v']
            mods += sorted((b / ('u%d' % v)).glob('kflat_proof_c*.v'))
        for m in mods:
            assert m.is_file(), 'module missing: ' + str(m)
        flags = list(config['flags'][2:])
        maps = [('VektoRvv', W / 'contracts/rvv'), ('EluSpec', W / 'proof/bridge/EluSpec'), ('VektoElu', W / 'proof/coq/VektoElu'),
                ('VektoSpec', W / 'spec'), ('VektoAvx2', W / 'x86/contracts/avx2'), ('VektoEluX', W / 'x86/proof'),
                ('EluBridge', W / 'proof/bridge/EluBridge'), ('EluBridge', gen_dir)]
        for v in VLENS:
            maps += [('VektoRvv%d' % (2 * v // 32), R / 'build' / ('m%d' % v)), ('VektoElu%d' % v, R / 'build' / ('u%d' % v))]
        for ns, d in maps:
            flags += ['-Q', str(d), ns]
        compile_modules(run, mods, flags, args.jobs)
        st['compiled_modules'] = len(mods)
        G['coq_compile'] = True

        denv = dict(env, VEKTO_WORK=str(W))
        run.execute(['bash', 'difftest/build.sh'], 'difftest-build', 900, cwd=W, env=denv)
        dt = {}
        used = {f for fs in named.values() for f in fs}
        for v in VLENS:
            run.execute([sys.executable, 'difftest/run_difftest.py', str(v), str(args.dt_cases), '20261107', str(R / 'difftest' / str(v))],
                        'difftest-rvv%d' % v, 1800, cwd=W, env=denv)
            res = json.loads((R / 'difftest' / str(v) / 'result.json').read_text())
            assert not res['mismatch_examples'], 'difftest mismatches at VLEN %d' % v
            dt[v] = {'cases': res['total_cases'], 'functions': res['functions'], 'vsetvl_pairs_proved': res['vsetvl_pairs_proved_in_coq']}
            covered = {k.split('/', 1)[1] for k in res['per_fn']}
            assert used <= covered, 'Lanes functions without difftest: %s' % sorted(used - covered)
            assert all(x['mismatches'] == 0 and x['cases'] >= args.dt_cases for x in res['per_fn'].values())
        st['difftest_rvv'] = dt
        G['difftest_rvv'] = True

        xl = W / 'x86/contracts/avx2'
        for rel, want in ledger['contract_libraries']['x86']['files'].items():
            assert sha_file(W / rel) == want, 'x86 contract library file changed: ' + rel
        xdt = R / 'difftest' / 'x86'
        run.execute(['python3', 'x86/difftest/run_difftest_x86.py', str(args.dt_cases), '20261107', str(xdt)], 'difftest-x86', 1800, cwd=W,
                    env=dict(env, PYTHONDONTWRITEBYTECODE='1'))
        xres = json.loads((xdt / 'result.json').read_text())
        assert not xres['mismatch_examples'] and all(x['mismatches'] == 0 and x['cases'] >= args.dt_cases for x in xres['per_fn'].values()), 'x86 difftest mismatches'
        st['difftest_x86'] = {'cases': xres['total_cases'], 'functions': xres['functions'], 'nan_lanes_matched_by_nanness_only': xres['nan_lanes_matched_by_nanness_only']}
        G['difftest_x86'] = True
        if 'x86' in fresh:
            xgen = subprocess.run([sys.executable, 'x86/contracts/avx2/gen_contracts.py'], cwd=W, capture_output=True, text=True, check=True).stdout
            xnamed, xfwd = gates.audit_x86_contract_library((xl / 'contracts.h').read_text(), xgen, (xl / 'Lanes.v').read_text(),
                                                            (fresh['x86'] / 'qcp_x86_ptr_ops.h').read_text(),
                                                            (fresh['x86'] / 'qcp_x86_ptr_ops.proto.h').read_text())
            xused = {f for fs in xnamed.values() for f in fs}
            assert xused <= set(xres['xv_functions_tested']), 'xv functions without difftest: %s' % sorted(xused - set(xres['xv_functions_tested']))
            st['x86_contracts'] = {'functions': xnamed, 'forwarding_host_definitions': xfwd}
            G['x86_contract_library'] = True

        units = [('VektoElu%d.kflat_proof.Checked_kflat' % v, R / 'build' / ('u%d' % v) / 'kflat_goal.v') for v in VLENS]
        units += [(BRIDGE_UNITS[s], gen_dir / (s + '_goal.v')) for s in BRIDGE_UNITS]
        extra = [p.read_text() for p in gen_dir.glob('*_strategy_goal.v')] + [(W / 'proof/coq/VektoElu/float_array_strategy_goal.v').read_text()]
        obl = obligations(units, extra)
        fc = R / 'jobs/FinalCheck'
        fc.mkdir(parents=True)
        lines = ['Require %s.' % ' '.join(sorted({m.rsplit('.', 1)[0] for m, _ in obl}))]
        lines += ['Redirect "pa_%d" Print Assumptions %s.proof_of_%s.' % (i, m, f) for i, (m, f) in enumerate(obl)]
        (fc / 'FinalCheck.v').write_text('\n'.join(lines) + '\n')
        run.execute(['coqc', *flags, 'FinalCheck.v'], 'FinalCheck', 1800, cwd=fc)
        allow = runlib.read_allowlist(W / 'proof/assumptions-allowlist.txt')
        assert sha_file(W / 'proof/assumptions-allowlist.txt') == ledger['allowlist']['sha256']
        seen = {}
        for i, (m, f) in enumerate(obl):
            for a in runlib.axiom_names((fc / ('pa_%d' % i)).read_text()):
                assert runlib.allowed(a, allow), 'axiom outside the allowlist: %s (in %s.%s)' % (a, m, f)
                seen[a] = seen.get(a, 0) + 1
        st['assumptions'] = {'obligations': len(obl), 'axioms_used': seen}
        G['print_assumptions'] = True

        wd = R / 'witness'
        wd.mkdir()
        stmt, wnames = witness_gate.statement((gen_dir / 'wrapper_goal.v').read_text())
        (wd / 'Statement.v').write_text(witness_gate.HEADER + '\n' + stmt)
        wsrc = (W / 'proof/witness/NonEmpty.v').read_text()
        witness_gate.check_source(wsrc)
        (wd / 'NonEmpty.v').write_text(wsrc)
        (wd / 'WitnessCheck.v').write_text(
            'Require VektoWitness.Statement VektoWitness.NonEmpty.\n'
            'Check (VektoWitness.NonEmpty.equivalent_pre_nonempty : VektoWitness.Statement.equivalent_pre_satisfiable).\n'
            'Redirect "pa_witness" Print Assumptions VektoWitness.NonEmpty.equivalent_pre_nonempty.\n')
        wflags = flags + ['-Q', str(wd), 'VektoWitness']
        for f in ('Statement.v', 'NonEmpty.v', 'WitnessCheck.v'):
            run.execute(['coqc', *wflags, f], 'witness-' + f[:-2], 1800, cwd=wd)
        wax = runlib.axiom_names((wd / 'pa_witness').read_text())
        for a in wax:
            assert runlib.allowed(a, allow), 'witness: axiom outside the allowlist: %s' % a
        st['witness'] = {'statement_variables': wnames, 'axioms': wax, 'sha256': sha_file(W / 'proof/witness/NonEmpty.v')}
        G['nonemptiness_witness'] = True

        pending = []
        if args.rvv_only:
            pending.append('x86 gates skipped (--rvv-only)')
        else:
            for name in ('x86_kernel_proof', 'x86_contract_library', 'nonemptiness_witness'):
                if not G.get(name):
                    pending.append(name + ' NOT IMPLEMENTED')
        if pending:
            st['pending'] = pending
            run.save()
            print('INCOMPLETE:', '; '.join(pending), file=sys.stderr)
            sys.exit(3)
        st['passed'] = True
    except SystemExit:
        run.save()
        raise
    except Exception as e:  # noqa: BLE001
        st['error'] = str(e)[-4000:]
        run.save()
        print('CHECK FAILED:', str(e)[-4000:], file=sys.stderr)
        sys.exit(1)
    run.save()
    print(json.dumps({'passed': st['passed'], 'gates': G}))


if __name__ == '__main__':
    main()
