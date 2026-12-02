#!/usr/bin/env python3
"""The only final entry of the f32-vmulcaddc-minmax package (x86 SSE 2x  vs  RVV 2x, VLEN 128/256/512).

    python3 proof/check.py --jobs 32 --run-dir <empty dir>

Everything is rebuilt in the run directory from a copy of the package sources; no .vo and no generated file of the package is
used.  Exit code 0 only if every gate passes.  There is no --update* switch; the full command line is stored in status.json.

  identity      sha256 of every package file (exact inventory); impl/ equals XNNPACK 867d5a34 (x86 source) and the frozen target;
                the unified intrinsic library is the pinned copy (SHA256SUMS, every file checked); no CJK in C sources
  tool          rvv_ptr_lower (vendored, pinned sha256) is re-run on both originals with --do-while-normalise (R58);
                its output must equal proof/lowered byte for byte
  coq_libs      intrinsic library, observation, Vmc libraries and the two strategy rules compiled from source in this run
  qcp           qcp regenerates the goals of 7 units: kernels at VLEN 128/256/512, the x86 kernel, spec.c::equivalent at 3 VLEN
  closure       every callee of both kernels is an intrinsic of the library header (verbatim) or the proved local helper doz
  contracts     the contract the spec unit uses for each kernel equals the contract the kernel body is proved against
  b1            scan_goal.py: no verification condition with two points-to atoms on one address (QCP defect B1)
  proofs        every obligation of every unit proved; `Module Checked : VC_Correct` assembled; Print Assumptions on every
                field, only axioms of the allowlist (this also excludes addr_of_arrow_field_inv unless it is allowlisted)
  difftest      the library's differential tests (RVV: qemu 7.2 / 11.1.3 at 3 VLEN; x86: native, 6 builds) are re-run and the
                intrinsics used by the two kernels must be covered with zero mismatches
  kernels       the two original kernels and the scalar references are run: equal on the input domain, different for NaN bounds
  witness       non-emptiness of the input domain of spec.c::equivalent, one statement per VLEN
"""
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

PKG = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PKG / 'proof/lib'))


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

REPO = Path(os.environ.get('VEKTO_REPO', '/srv/home/yuechunsun/tools/lean'))
KR = 'xnn_f32_vmulcaddc_minmax_ukernel_c4__rvv_2x'
KX = 'xnn_f32_vmulcaddc_minmax_ukernel_c4__sse_2x'
VLENS = (128, 256, 512)
COPY_IGNORE = shutil.ignore_patterns('*.vo', '*.vok', '*.vos', '*.glob', '.build', '__pycache__', '*.aux')
CJK = re.compile('[\\u3400-\\u9fff\\uff00-\\uffef\\u3000-\\u303f]')


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


class Run:
    def __init__(self, rd, jobs):
        self.rd, self.jobs = rd, jobs
        (rd / 'logs').mkdir(parents=True, exist_ok=True)
        self.status = dict(passed=False, gates={}, commands=[], jobs=jobs)
        self.t0 = time.monotonic()

    def save(self):
        self.status['seconds'] = round(time.monotonic() - self.t0, 1)
        (self.rd / 'status.json').write_text(json.dumps(self.status, indent=1) + '\n')

    def execute(self, argv, label, seconds=1800, cwd=None, env=None, memory=34359738368, expected=0):
        cmd = ['timeout', str(seconds), 'prlimit', '--as=%d' % memory, '--', *map(str, argv)]
        t = time.monotonic()
        p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
        (self.rd / 'logs' / (label + '.log')).write_text(p.stdout + p.stderr)
        self.status['commands'].append(dict(label=label, argv=[str(a) for a in argv], cwd=str(cwd) if cwd else None, rc=p.returncode,
                                            seconds=round(time.monotonic() - t, 1), timeout_seconds=seconds, memory_bytes=memory))
        if expected is not None and p.returncode != expected:
            raise RuntimeError('%s: rc=%d, see logs/%s.log\n%s' % (label, p.returncode, label, (p.stdout + p.stderr)[-1500:]))
        return p

    def parallel(self, tasks, workers):
        errs = []
        with cf.ThreadPoolExecutor(max_workers=workers) as ex:
            futs = {ex.submit(f): n for n, f in tasks}
            for fu in cf.as_completed(futs):
                try:
                    fu.result()
                except Exception as e:  # noqa: BLE001
                    errs.append('%s: %s' % (futs[fu], e))
        if errs:
            raise RuntimeError('\n'.join(errs))


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--jobs', type=int, default=32)
    ap.add_argument('--run-dir', type=Path, required=True)
    args = ap.parse_args()
    assert 0 < args.jobs <= 32
    R = args.run_dir.resolve()
    assert not R.is_relative_to(PKG), 'the run directory must be outside the package'
    R.mkdir(parents=True, exist_ok=True)
    assert not any(R.iterdir()), 'run directory must be empty'
    run = Run(R, args.jobs)
    st = run.status
    st.update(run_directory=str(R), package=str(PKG), command_line=[sys.executable] + sys.argv)
    G = st['gates']
    flags = json.loads(Path(os.environ['QCP_COQ_FLAGS']).read_text())['flags'][2:]
    try:
        ledger = json.loads((PKG / 'ledger.json').read_text())
        st['ledger_sha256'] = sha(PKG / 'ledger.json')

        # ------------------------------------------------------------------ identity
        pins = ledger['package_sha256']
        inv = {f.relative_to(PKG).as_posix() for f in PKG.rglob('*') if f.is_file() and f.name != 'ledger.json'
               and '__pycache__' not in f.parts and '.build' not in f.parts and 'contracts/unified/' not in f.relative_to(PKG).as_posix()
               and f.suffix not in ('.vo', '.vok', '.vos', '.glob', '.aux')}
        assert inv == set(pins), 'package inventory differs from ledger: %s' % sorted(inv ^ set(pins))
        for rel, d in pins.items():
            assert sha(PKG / rel) == d, 'changed package file: ' + rel
        lib = PKG / 'contracts/unified'
        assert sha(lib / 'SHA256SUMS') == ledger['library']['SHA256SUMS_sha256'], 'library pin'
        listed = set()
        for line in (lib / 'SHA256SUMS').read_text().splitlines():
            d, rel = line.split(None, 1)
            rel = rel.strip().lstrip('*')
            rel = rel[2:] if rel.startswith('./') else rel
            listed.add(rel)
            assert sha(lib / rel) == d, 'library file changed: ' + rel
        have = {f.relative_to(lib).as_posix() for f in lib.rglob('*') if f.is_file() and '__pycache__' not in f.parts}
        assert have == listed | {'SHA256SUMS'}, 'library inventory: %s' % sorted(have ^ (listed | {'SHA256SUMS'}))[:5]
        xnn = REPO / 'benchmark/XNNPACK'
        rev = subprocess.run(['git', '-C', str(xnn), 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
        assert rev.startswith(ledger['xnnpack']['commit_prefix']), 'XNNPACK is not the pinned commit: ' + rev
        assert (PKG / 'impl/f32-vmulcaddc-c4-minmax-sse-2x.c').read_bytes() == (xnn / ledger['xnnpack']['x86_source']).read_bytes(), 'impl/ differs from XNNPACK'
        assert sha(PKG / 'impl/f32-vmulcaddc-c4-minmax-rvv-2x.c') == ledger['frozen_target']['sha256'] == sha(PKG / 'target-gen/f32-vmulcaddc-c4-minmax-rvv-2x.c')
        for p in PKG.rglob('*'):
            if p.is_file() and p.suffix in ('.c', '.h', '.patch') and 'contracts/unified' not in p.relative_to(PKG).as_posix():
                assert not CJK.search(p.read_text(errors='replace')), 'CJK text in ' + str(p)
        assert not (PKG / 'manual-rewrites').exists(), 'no manual rewrite is part of this package (R58 replaces them)'
        G['identity'] = True
        print('identity ok', flush=True)

        W = R / 'pkg'
        shutil.copytree(PKG, W, ignore=COPY_IGNORE)
        env = dict(os.environ)
        allow = W / 'proof/assumptions-allowlist.txt'
        assert sha(allow) == ledger['allowlist']['sha256']

        # ------------------------------------------------------------------ tool + lowering (R58 opt-in flag recorded)
        tool = W / 'proof/vendor/rvv_ptr_lower/rvv_ptr_lower.py'
        assert sha(tool) == ledger['tool']['rvv_ptr_lower_sha256'], 'vendored tool changed'
        assert sha(tool.parent / 'config.json') == ledger['tool']['config_sha256']
        flag = ledger['tool']['flags']
        assert flag == ['--do-while-normalise']
        low = R / 'lowered'
        for isa, src in (('x86', 'f32-vmulcaddc-c4-minmax-sse-2x.c'), ('rvv', 'f32-vmulcaddc-c4-minmax-rvv-2x.c')):
            run.execute([sys.executable, tool, W / 'impl' / src, '--isa', isa, '--out-dir', low / isa, '--config', tool.parent / 'config.json', *flag],
                        'lower-' + isa, 600, cwd=W)
            fresh = {f.name: f.read_bytes() for f in (low / isa).iterdir()}
            comm = {f.name: f.read_bytes() for f in (W / 'proof/lowered' / isa).iterdir()}
            assert fresh == comm, 'fresh lowering differs from proof/lowered/%s: %s' % (isa, sorted(set(fresh) ^ set(comm)) or [k for k in fresh if fresh[k] != comm[k]])
            for f in (low / isa).glob('*.lowering.json'):
                assert not json.loads(f.read_text()).get('rejections'), f.name
        G['tool_pin_and_lowering'] = True
        print('lowering ok', flush=True)

        # ------------------------------------------------------------------ Coq libraries
        C = R / 'coq'
        for d in ('rvv', 'x86', 'spec', 'vmc', 'strat'):
            (C / d).mkdir(parents=True)
        for n in ('RvvModel', 'RvvNan', 'RvvArray'):
            shutil.copyfile(lib / 'rvv' / (n + '.v'), C / 'rvv' / (n + '.v'))
        for n in ('X86Base', 'X86Lib', 'X86Range'):
            shutil.copyfile(lib / 'x86' / (n + '.v'), C / 'x86' / (n + '.v'))
        shutil.copyfile(W / 'spec/observation.v', C / 'spec/observation.v')
        for f in (W / 'proof/coq').glob('*.v'):
            shutil.copyfile(f, C / 'vmc' / f.name)
        qmap = ['-Q', C / 'rvv', 'VektoRvv', '-Q', C / 'x86', 'X86Lib', '-Q', C / 'spec', 'VektoSpec', '-Q', C / 'vmc', 'Vmc', '-Q', C / 'strat', 'VmcStrat']

        def coqc(label, file, extra=(), seconds=7200, cwd=None):
            return run.execute(['coqc', *flags, *qmap, *extra, file], label, seconds, cwd=cwd or Path(file).parent)

        for n in ('RvvModel', 'RvvNan', 'RvvArray'):
            coqc('lib-' + n, C / 'rvv' / (n + '.v'))
        for n in ('X86Base', 'X86Lib', 'X86Range'):
            coqc('lib-' + n, C / 'x86' / (n + '.v'))
        coqc('lib-observation', C / 'spec/observation.v')
        layers = [['VmcSpec'], ['VmcMem', 'VmcLists', 'VmcX86', 'VmcLane', 'VmcExtra'], ['VmcTac', 'VmcStep', 'VmcStepG', 'VmcObs'], ['VmcStepX']]
        assert {n for l in layers for n in l} == {f.stem for f in (C / 'vmc').glob('*.v')}, 'Vmc library inventory'
        for layer in layers:
            run.parallel([(n, (lambda n=n: coqc('lib-' + n, C / 'vmc' / (n + '.v')))) for n in layer], len(layer))
        # the two strategy rules: goals generated by StrategyCheck, proved by proof/strat/vmc_strategy_proof.v
        ss = R / 'strat-src'
        shutil.copytree(W / 'proof/strat', ss)
        strat = Path(shutil.which('qcp')).resolve().parent / 'StrategyCheck'
        run.execute([strat, '--arch=64', '--endian=little', '--no-exec-info', '--input-file=' + str(ss / 'vmc.strategies'),
                     '--coq-output-dir=' + str(C / 'strat'), '--coq-logic-path=VmcStrat'], 'strategy-generate', 600, cwd=ss)
        shutil.copyfile(ss / 'vmc_strategy_proof.v', C / 'strat/vmc_strategy_proof.v')
        coqc('strategy-goal', C / 'strat/vmc_strategy_goal.v')
        coqc('strategy-proof', C / 'strat/vmc_strategy_proof.v')
        G['coq_libraries_compiled'] = True
        print('coq libraries ok', flush=True)

        # ------------------------------------------------------------------ units + QCP
        U = R / 'units'
        U.mkdir()
        unit_table = [dict(name='rvv%d' % v, kind='rvv', vlen=v, ns='VmcRvv%d' % v, layout='VmcLayout%d' % v) for v in VLENS]
        unit_table.append(dict(name='x86', kind='x86', vlen=0, ns='VmcX86', layout='VmcLayoutX86'))
        unit_table += [dict(name='spec%d' % v, kind='spec', vlen=v, ns='VmcSpecU', layout='VmcLayoutSpec') for v in VLENS]
        gen_unit = W / 'proof/lib/gen_unit.py'

        def build(u):
            d = U / u['name']
            if u['kind'] == 'rvv':
                run.execute([sys.executable, gen_unit, lib, low, 'rvv', u['vlen'], d], 'gen-' + u['name'], 300, cwd=W)
            elif u['kind'] == 'x86':
                run.execute([sys.executable, gen_unit, lib, low, 'x86', d], 'gen-' + u['name'], 300, cwd=W)
            else:
                run.execute([sys.executable, W / 'proof/lib/gen_spec.py', W / 'spec.c', U / ('rvv%d' % u['vlen']), U / 'x86', u['vlen'], d],
                            'gen-' + u['name'], 300, cwd=W)
            run.execute(['coqc', *flags, '-Q', d / 'layout', u['layout'], d / 'layout/Layout.v'], 'layout-' + u['name'], 600, cwd=d / 'layout')
            (d / 'flat').mkdir()
            run.execute(['gcc', '-E', '-P', '-CC', '-nostdinc', d / 'unit.c', '-o', d / 'flat/unit.i'], 'cpp-' + u['name'], 300, cwd=d)
            (d / 'qcp').mkdir()
            run.execute(['qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info', '-slp', W / 'proof/strat', 'VmcStrat',
                         '--input-file=' + str(d / 'flat/unit.i'), '--coq-output-dir=' + str(d / 'qcp'), '--coq-logic-path=' + u['ns']],
                        'qcp-' + u['name'], 3600, cwd=d, memory=103079215104)
            assert 'Successfully finished symbolic execution' in (R / 'logs' / ('qcp-' + u['name'] + '.log')).read_text(), 'qcp did not finish: ' + u['name']

        run.parallel([(u['name'], (lambda u=u: build(u))) for u in unit_table[:4]], 4)
        run.parallel([(u['name'], (lambda u=u: build(u))) for u in unit_table[4:]], 3)
        G['qcp_symbolic_execution_all_units'] = True
        print('qcp ok', flush=True)

        # ------------------------------------------------------------------ closure, contract equality, B1
        closure = {}
        for v in VLENS:
            ut = (U / ('rvv%d' % v) / 'unit.c').read_text()
            closure['rvv%d' % v] = gates.check_closure(ut, (lib / ('rvv/rvv_contracts_vlen%d.h' % v)).read_text(), KR)
        closure['x86'] = gates.check_closure((U / 'x86/unit.c').read_text(), (lib / 'x86/x86_contracts.h').read_text(), KX)
        st['call_closure'] = closure
        G['call_closure'] = True
        ceq = {}
        for v in VLENS:
            su = (U / ('spec%d' % v) / 'unit.c').read_text()
            ceq['rvv%d' % v] = gates.check_kernel_contract_equal((U / ('rvv%d' % v) / 'unit.c').read_text(), su, KR)
            ceq['x86@spec%d' % v] = gates.check_kernel_contract_equal((U / 'x86/unit.c').read_text(), su, KX)
            sc = (PKG / 'spec.c').read_text()
            assert sc[sc.index('void equivalent('):].replace('VLMAX_E32M1', str(v // 32)) == su[su.index('void equivalent('):], 'spec unit is not spec.c'
        st['kernel_contract_equality'] = ceq
        G['kernel_contract_equality'] = True
        total_vcs = 0
        for u in unit_table:
            goal = U / u['name'] / 'qcp/unit_goal.v'
            p = run.execute([sys.executable, W / 'proof/lib/scan_goal.py', goal], 'b1-' + u['name'], 600)
            m = re.search(r'(\d+) VCs, (\d+) LHS points-to atoms examined, 0 VCs with duplicate-address LHS', p.stdout)
            assert m and int(m.group(1)) > 0 and int(m.group(2)) > 0, 'B1 scan: ' + p.stdout
            total_vcs += int(m.group(1))
        st['b1_scan'] = dict(units=len(unit_table), vcs=total_vcs, duplicate_address_vcs=0)
        G['b1_scan'] = True
        print('closure/contracts/b1 ok', flush=True)

        # ------------------------------------------------------------------ differential tests of the intrinsics (library drivers)
        import intr_difftest
        st['intrinsic_difftest'] = intr_difftest.run(run, W, lib, C, ledger['intrinsics_used'], R / 'difftest', args.jobs)
        G['intrinsic_difftest'] = True
        print('intrinsic difftest ok', flush=True)

        # ------------------------------------------------------------------ the original kernels
        kd = R / 'kernels'
        (R / 'tmp').mkdir()
        p = run.execute(['bash', W / 'target-gen/run_diff.sh', W / 'impl/f32-vmulcaddc-c4-minmax-rvv-2x.c', W / 'impl/f32-vmulcaddc-c4-minmax-sse-2x.c', kd],
                        'kernels-diff', 3600, cwd=W / 'target-gen', env=dict(env, TMPDIR=str(R / 'tmp')))
        out = p.stdout
        valid = [l for l in out.splitlines() if l.startswith('valid ')]
        assert len(valid) >= 26 and all('numerically_different=0' in l for l in valid), 'valid-mode comparison'
        nan = [l for l in out.splitlines() if l.startswith('nanbounds ')]
        assert len(nan) == 2 and all(int(re.search(r'numerically_different=(\d+)', l).group(1)) > 0 for l in nan), 'NaN-bound non-equivalence not reproduced'
        assert 'runfail=0' in out
        st['kernels'] = dict(valid_mode_lines=len(valid), valid_numerically_different=0, nanbounds=[l.strip() for l in nan],
                             original_non_equivalence='reproduced: NaN clamp bound, x86 maxps/minps vs RVV vfmax/vfmin')
        G['kernel_diff_and_original_non_equivalence'] = True
        print('kernels ok', flush=True)

        # ------------------------------------------------------------------ non-emptiness witness
        wd = R / 'witness'
        wd.mkdir()
        stmts, info = [], None
        for v in VLENS:
            s, names, info = witness_gate.statement((U / ('spec%d' % v) / 'qcp/unit_goal.v').read_text(), str(v))
            stmts.append(s)
        (wd / 'Statement.v').write_text(witness_gate.HEADER + '\n' + '\n'.join(stmts))
        wsrc = (W / 'proof/witness/NonEmpty.v').read_text()
        witness_gate.check_source(wsrc, [str(v) for v in VLENS])
        (wd / 'NonEmpty.v').write_text(wsrc)
        (wd / 'WitnessCheck.v').write_text('Require VektoWitness.Statement VektoWitness.NonEmpty.\n' + ''.join(
            'Check (VektoWitness.NonEmpty.equivalent_pre_nonempty_%d : VektoWitness.Statement.equivalent_pre_satisfiable_%d).\n'
            'Redirect "pa_witness_%d" Print Assumptions VektoWitness.NonEmpty.equivalent_pre_nonempty_%d.\n' % (v, v, v, v) for v in VLENS))
        wflags = ['-Q', wd, 'VektoWitness']
        for f in ('Statement.v', 'NonEmpty.v', 'WitnessCheck.v'):
            coqc('witness-' + f[:-2], wd / f, wflags, 1800, cwd=wd)
        wax = {}
        wl = set()
        for line in allow.read_text().splitlines():
            line = line.split('#')[0].strip()
            if line:
                wl.add(line.split()[0])
        for v in VLENS:
            txt = (wd / ('pa_witness_%d.out' % v)).read_text()
            for m in re.finditer(r'^([A-Za-z_][\w.\']*)\s*:', txt, re.M):
                if m.group(1) == 'Axioms':          # the header line of Print Assumptions
                    continue
                assert m.group(1) in wl, 'witness assumption outside the allowlist: ' + m.group(1)
                wax[m.group(1)] = wax.get(m.group(1), 0) + 1
        st['witness'] = dict(statements=['equivalent_pre_satisfiable_%d' % v for v in VLENS], axioms=wax, dropped_atoms=info,
                             atom_notes=witness_gate.ATOM_NOTES)
        G['nonemptiness_witness'] = True

        # ------------------------------------------------------------------ proofs
        st['proofs'] = {}
        for u in unit_table:
            d = U / u['name']
            run.execute([sys.executable, W / 'proof/lib/vcprove.py', d, u['ns'], u['layout'], C, W / 'proof/tactics/tactics.txt', allow,
                         '--jobs', args.jobs, '--timeout', 7200], 'prove-' + u['name'], 7200 * 2, cwd=d, memory=103079215104)
            ps = json.loads((d / 'proofs/status.json').read_text())
            assert ps['passed'] and ps['proved'] == ps['vc_count'] and not ps['assumptions_outside_allowlist']
            st['proofs'][u['name']] = dict(obligations=ps['vc_count'], strategy_fields=ps['final']['strategy_fields'], axioms=ps['assumptions'])
            print('proofs', u['name'], ps['vc_count'], flush=True)
        G['all_obligations_proved_and_assumptions'] = True

        st['passed'] = all(G.values())
        assert st['passed']
    except Exception as e:  # noqa: BLE001
        st['error'] = str(e)[-6000:]
        run.save()
        print('CHECK FAILED:', str(e)[-3000:], file=sys.stderr)
        return 1
    run.save()
    print(json.dumps(dict(passed=st['passed'], gates=G)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
