"""Shared engine of the proof/check.py of the s8/u8 rmin/rmax/rminmax packages (NEON u32-acc2  vs  RVV u8v tail-undisturbed).

  python3 <pkg>/proof/check.py --jobs 32 --run-dir <empty dir>

Everything is rebuilt in a fresh run directory.  Gates, in order:
  identity            impl/, variants/, shared contract/Coq/strategy libraries and the rule tool match ledger.json
  lowering            rvv_ptr_lower regenerates proof/lowered/{neon,rvv-orig,rvv-tu} byte for byte
  units               spec.c / bridge.c / observation.v / units are regenerated; kernel units are token-identical to the lowered kernels
  qcp_goals           QCP regenerates every goal file (bridge, NEON unit, RVV unit x VLEN 128/256/512, strategies) = proof/lowered/<ns>
  proofs              generated proof scripts equal the stored ones (proof/coq, proof/bridge, proof/witness)
  compile             every Coq module is compiled from scratch (Checked_* : VC_Correct)
  final_check         module-type instantiation of every VC_Correct
  print_assumptions   Print Assumptions of every obligation against lib/assumptions-allowlist.txt
  witness             non-emptiness of the Require of spec.c::equivalent
  difftest            the named Coq functions of the intrinsic contracts against QEMU (evidence)
  call_closure        every function reachable from spec.c::equivalent has a proved body or is an intrinsic of the reviewed library
  original_cex        the original B is NOT equivalent to A (QEMU, tail-agnostic all-ones), B_fixed is
The run passes only if all gates pass.  `--update` (development) rewrites the stored generated artifacts instead of comparing."""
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

VLENS = (128, 256, 512)


def ensure_environment(entry):
    if os.environ.get('QCP_COQ_FLAGS') and shutil.which('qcp') and shutil.which('coqc'):
        return
    if os.environ.get('VEKTO_ENV_REEXEC'):
        sys.exit('QCP environment not available after re-exec')
    candidates = [Path(os.environ['QCP_ENV_EXEC'])] if os.environ.get('QCP_ENV_EXEC') else []
    candidates += [p / '.local/qcp/env-exec.sh' for p in Path(entry).resolve().parents]
    for script in candidates:
        if script.is_file():
            os.environ['VEKTO_ENV_REEXEC'] = '1'
            os.execv(str(script), [str(script), sys.executable, *sys.argv])
    sys.exit('Cannot find .local/qcp/env-exec.sh; set QCP_ENV_EXEC')


# intrinsic (library declaration) -> prefix of a difftest summary key that covers it; None = not an instruction (see reason)
NON_INSTRUCTION = {
    'qcp_assert': 'assertion helper (a C assert; no machine instruction)',
    'qcp_p_copy_vint8m8_t': 'whole-register copy introduced by the rule tool for C struct assignment (vmv.v.v / register move); contract: all lanes equal',
    'qcp_p_copy_vuint8m8_t': 'whole-register copy introduced by the rule tool for C struct assignment (vmv.v.v / register move); contract: all lanes equal',
}
COVERED_BY = {
    'vdupq_n_s8': 'vdupq_n_s8', 'vdupq_n_u8': 'vdupq_n_u8', 'vld1q_s8': 'vld1q_s8', 'vld1q_u8': 'vld1q_u8',
    'vmaxq_s8': 'vmaxq_s8', 'vmaxq_u8': 'vmaxq_u8', 'vminq_s8': 'vminq_s8', 'vminq_u8': 'vminq_u8',
    'qcp_vget_low_s8': 'vget_low_s8', 'qcp_vget_low_u8': 'vget_low_u8', 'qcp_vget_high_s8': 'vget_high_s8',
    'qcp_vget_high_u8': 'vget_high_u8', 'vpmax_s8': 'vpmax_s8', 'vpmax_u8': 'vpmax_u8', 'vpmin_s8': 'vpmin_s8',
    'vpmin_u8': 'vpmin_u8', 'vget_lane_s8': 'vget_lane_s8', 'vget_lane_u8': 'vget_lane_u8',
    '__riscv_vsetvl_e8m8': 'vsetvl_e8m8',
    'qcp_p_vle8_v_i8m8': 'vle8_v_i8m8', 'qcp_p_vle8_v_u8m8': 'vle8_v_u8m8', 'qcp_p_vle8_v_i8m1': 'vle8_v_i8m1',
    'qcp_p_vle8_v_u8m1': 'vle8_v_u8m1',
    'qcp_p_vmax_vv_i8m8_tu': 'vmax_vv_i8m8_tu', 'qcp_p_vmin_vv_i8m8_tu': 'vmin_vv_i8m8_tu',
    'qcp_p_vmaxu_vv_u8m8_tu': 'vmaxu_vv_u8m8_tu', 'qcp_p_vminu_vv_u8m8_tu': 'vminu_vv_u8m8_tu',
    'qcp_p_vredmax': 'vredmax_vs_i8m8_i8m1', 'qcp_p_vredmin': 'vredmin_vs_i8m8_i8m1',
    'qcp_p_vredmaxu': 'vredmaxu_vs_u8m8_u8m1', 'qcp_p_vredminu': 'vredminu_vs_u8m8_u8m1',
    'qcp_p_vmv_x_s_i8m1_i8': 'vmv_x_s_i8m1_i8', 'qcp_p_vmv_x_s_u8m1_u8': 'vmv_x_s_u8m1_u8',
}


def run(entry):
    entry = Path(entry).resolve()
    ensure_environment(entry)
    pkg = entry.parent.parent
    engine = Path(__file__).resolve().parent
    sys.path.insert(0, str(engine))
    import gates
    import kdef
    import bridgegen
    import bridgebody
    import units_neon
    import units_rvv
    import rvvbody
    import neonbody
    import witness
    import difftest
    import cexgate
    from parallel import compile_modules
    if not __debug__:
        raise RuntimeError('Run without Python -O; guards use assert.')
    work = engine.parent.parent
    parser = argparse.ArgumentParser()
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--run-dir', type=Path)
    parser.add_argument('--update', action='store_true',
                        help='Development: overwrite the stored generated artifacts (proof/lowered, proof/coq, spec.c, ...) instead of comparing')
    args = parser.parse_args()
    assert args.jobs > 0
    config = json.loads(Path(os.environ['QCP_COQ_FLAGS']).read_text())
    ledger = json.loads((pkg / 'ledger.json').read_text())
    key = ledger['key']
    k = kdef.K(key)
    kk = key.replace('-', '').replace('_', '')
    ns_neon, ns_bridge = 'VekNeon' + kk, 'VekBridge' + kk
    ns_rvv = {v: 'VekRvv%d' % v for v in VLENS}
    if args.run_dir:
        run_dir = args.run_dir.resolve()
        run_dir.mkdir(parents=True, exist_ok=True)
        assert not any(run_dir.iterdir()), 'Run directory must be empty'
    else:
        (pkg / '.build').mkdir(exist_ok=True)
        run_dir = Path(tempfile.mkdtemp(prefix='run-', dir=pkg / '.build'))
    print('Run:', run_dir, flush=True)
    records = []
    status = {'passed': False, 'run_directory': str(run_dir), 'package': str(pkg), 'key': key, 'parallel_jobs': args.jobs,
              'command_line': ' '.join(map(str, [sys.executable] + sys.argv)),
              'spec_sha256': None, 'records': records, 'gates': {}}
    lock = threading.Lock()

    def execute(command, label, timeout=300, cwd=None):
        command = list(map(str, command))
        started = time.monotonic()
        log = run_dir / (label + '.log')
        if cwd is None:
            cwd = run_dir
            if command[:2] == ['qcp-env', 'coqc']:
                cwd = run_dir / 'jobs' / label
                cwd.mkdir(parents=True, exist_ok=True)
        with log.open('w') as output:
            result = subprocess.run(command, cwd=cwd, stdout=output, stderr=output, timeout=timeout)
        with lock:
            records.append({'label': label, 'command': command, 'exit_code': result.returncode,
                            'seconds': round(time.monotonic() - started, 2), 'cwd': str(cwd)})
        print(label, result.returncode, flush=True)
        if result.returncode:
            raise RuntimeError(label + ' failed:\n' + log.read_text()[-3000:])

    def store(text, path):
        """stored generated artifact: compared in a check run, rewritten with --update"""
        path = Path(path)
        if args.update:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        assert path.is_file(), 'Missing stored artifact: ' + str(path)
        assert path.read_text() == text, 'Stored artifact differs from the regenerated one: ' + str(path)

    def compare(fresh, checked, what):
        if args.update:
            checked.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(fresh, checked)
        assert checked.is_file(), 'Missing lowered file: ' + str(checked)
        assert Path(fresh).read_bytes() == checked.read_bytes(), what + ' drift: ' + str(checked)

    try:
        # ---------------------------------------------------------------- identity
        for name, info in ledger['sources'].items():
            assert gates.sha_file(pkg / info['path']) == info['sha256'], 'Source changed: ' + name
            if 'origin_path' in info:
                origin = next((p / info['origin_path'] for p in work.parents if (p / info['origin_path']).is_file()), None)
                assert origin, 'XNNPACK original not found: ' + info['origin_path']
                assert gates.sha_file(origin) == info['sha256'], 'impl differs from the XNNPACK original: ' + name
        patched = run_dir / 'variant-check.c'
        execute(['patch', '-o', patched, pkg / k.rvv_src, pkg / 'variants/b_tu.patch'], 'variant-patch')
        assert gates.sha_file(patched) == ledger['sources'][k.tu_src]['sha256'], 'variant is not impl + b_tu.patch'
        for entry in ledger['libraries']['files']:
            assert gates.sha_file(work / entry['path']) == entry['sha256'], 'Shared library file changed: ' + entry['path']
        status['gates']['identity'] = True

        # ---------------------------------------------------------------- lowering
        tool_root = work / 'tools-vendor/root'
        tool = tool_root / 'tools/rvv_ptr_lower/rvv_ptr_lower.py'
        assert gates.sha_file(tool) == ledger['tool']['rvv_ptr_lower_sha256'], 'rvv_ptr_lower is not the recorded version'
        assert gates.sha_file(tool.parent / 'config.json') == ledger['tool']['config_json_sha256'], 'rvv_ptr_lower config.json is not the recorded version'
        for entry in ledger['lowering']:
            out = run_dir / 'lowering' / entry['name']
            out.mkdir(parents=True)
            command = [sys.executable, tool, pkg / entry['input'], '--out-dir', out, '--config', tool.parent / 'config.json']
            if entry['isa'] != 'rvv':
                command += ['--isa', entry['isa']]
            execute(command, 'lower-' + entry['name'], 300, cwd=tool_root)
            produced = sorted(p.name for p in out.iterdir())
            if args.update:
                shutil.rmtree(pkg / entry['lowered_dir'], ignore_errors=True)
                (pkg / entry['lowered_dir']).mkdir(parents=True)
            for name in produced:
                compare(out / name, pkg / entry['lowered_dir'] / name, 'Lowering')
            assert produced == sorted(p.name for p in (pkg / entry['lowered_dir']).iterdir()), 'lowered file set differs: ' + entry['name']
        status['gates']['lowering'] = True

        # ---------------------------------------------------------------- units
        spec_text = bridgegen.spec_c(k)
        store(spec_text, pkg / 'spec.c')
        status['spec_sha256'] = gates.sha_file(pkg / 'spec.c')
        assert re.findall(r'(?m)^[A-Za-z_][\w \*]*\b(\w+)\s*\([^;{]*\)\s*(?:/\*@(?:(?!\*/).)*\*/)?\s*\{', spec_text, re.S) == ['equivalent'], \
            'spec.c must define exactly `equivalent`'
        bridge_text = bridgegen.bridge_c(k)
        store(bridge_text, pkg / 'proof/bridge/bridge.c')
        store(bridgegen.observation_v(k), pkg / 'spec/observation.v')
        units = {}      # (ns, stem) -> flat preprocessed text, filled by the QCP runs
        unit_jobs = []  # (ns, stem, unit .c, extra qcp args)
        lowered_neon = pkg / ('proof/lowered/neon/%s-neon-u32-acc2.normalized.c' % key)
        lowered_tu = pkg / ('proof/lowered/rvv-tu/%s-rvv-u8v.tu.lowered.c' % key)
        slp_neon = ['-slp', str(work / 'lib/strategies'), 'VekNeon']
        slp_rvv = ['-slp', str(work / 'lib/strategies'), 'VekRvv']
        ndir = run_dir / 'units' / ns_neon
        units_neon.generate(k, ndir, pkg, lowered=str(lowered_neon), impl_root=str(pkg))
        unit_jobs.append((ns_neon, 'kernel', ndir / 'kernel.c', slp_neon))
        lowered_text = lowered_tu.read_text()
        lowered_fn = lowered_text[lowered_text.index('void ' + k.rvv_fn + '('):]
        for vlen in VLENS:
            udir = run_dir / 'units' / ns_rvv[vlen]
            units_rvv.generate(k, vlen, udir, pkg, lowered=str(lowered_tu))
            unit_fn = (udir / 'kernel.c').read_text()
            unit_fn = unit_fn[unit_fn.index('void ' + k.rvv_fn + '('):]
            assert gates.tokens(unit_fn) == gates.tokens(lowered_fn), 'RVV kernel unit is not token-identical to the lowered kernel (VLEN %d)' % vlen
            unit_jobs.append((ns_rvv[vlen], 'kernel', udir / 'kernel.c', slp_rvv))
        neon_unit = (ndir / 'kernel.c').read_text()
        neon_lowered = lowered_neon.read_text()
        marker = 'void ' + k.neon_fn + '('
        assert gates.tokens(neon_unit[neon_unit.index(marker):]) == gates.tokens(neon_lowered[neon_lowered.index(marker):]), \
            'NEON kernel unit is not token-identical to the lowered kernel'
        hdr = (pkg / k.neon_hdr).read_text()
        for fn in ['xnn_set1_' + k.t, 'xnn_loadu_' + k.t] + ['xnn_%s_%s' % (o, k.t) for o in k.ops] + ['xnn_reduce_%s_%s' % (o, k.t) for o in k.ops]:
            assert gates.fn_tokens(neon_unit, fn) == gates.fn_tokens(hdr, fn), 'NEON wrapper differs from impl/%s-neon.h: %s' % (k.t, fn)
        bdir = run_dir / 'units' / ns_bridge
        bdir.mkdir(parents=True)
        equivalent = spec_text[spec_text.index('int equivalent('):]
        (bdir / 'bridge.c').write_text(bridge_text + '\n' + equivalent)
        unit_jobs.append((ns_bridge, 'bridge', bdir / 'bridge.c', []))
        bc = lambda fn: re.search(r'void ' + fn + r'\(.*?\)\s*(/\*@ With.*?\*/)', bridge_text, re.S).group(1)
        assert gates.contract(neon_unit[neon_unit.index(marker):]) == gates.contract(bc(k.neon_fn)), 'NEON contract differs from bridge.c'
        for vlen in VLENS:
            text = (run_dir / 'units' / ns_rvv[vlen] / 'kernel.c').read_text()
            assert gates.contract(text[text.index('void ' + k.rvv_fn):]) == gates.contract(bc(k.rvv_fn)), 'RVV contract differs from bridge.c'
        status['gates']['units'] = True

        # ---------------------------------------------------------------- QCP goals
        def run_qcp(job):
            ns, stem, path, extra = job
            work_dir = run_dir / 'qcp' / ns / stem
            work_dir.mkdir(parents=True)
            flat = work_dir / (stem + '.c')
            execute(['gcc', '-E', '-P', '-CC', '-nostdinc', path, '-o', flat], '%s-%s-cpp' % (ns, stem), 120)
            execute(['qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info',
                     '--input-file=' + str(flat), '--coq-output-dir=' + str(work_dir), '--coq-logic-path=' + ns, *extra],
                    '%s-%s-qcp' % (ns, stem), 3600)
            return job, flat.read_text(), work_dir / (stem + '_goal.v')

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results = list(pool.map(run_qcp, unit_jobs))
        for (ns, stem, path, extra), text, fresh in results:
            units[ns, stem] = text
            compare(fresh, pkg / 'proof/lowered' / ns / fresh.name, 'QCP goal')
        strategy = Path(shutil.which('qcp')).resolve().parent / 'StrategyCheck'
        sch_neon = 'neon_char' if k.t == 's8' else 'neon_uchar'
        sch_rvv = ['rvv_char' if k.t == 's8' else 'rvv_uchar', 'mod1']
        for ns, name in [('VekRvv', n) for n in sch_rvv] + [('VekNeon', sch_neon)]:
            sdir = run_dir / 'strategy' / ns / name
            sdir.mkdir(parents=True)
            execute([strategy, '--arch=64', '--endian=little', '--no-exec-info',
                     '--input-file=' + str(work / 'lib/strategies' / (name + '.strategies')),
                     '--coq-output-dir=' + str(sdir), '--coq-logic-path=' + ns], ns + '-' + name + '-strategy')
            compare(sdir / (name + '_strategy_goal.v'), pkg / 'proof/lowered' / ns / (name + '_strategy_goal.v'), 'Strategy goal')
        status['gates']['qcp_goals'] = True

        # ---------------------------------------------------------------- proofs and Coq modules
        modules = []
        coq = run_dir / 'coq'
        flags = config['flags'][2:]
        for ns in ['VekLib', 'VektoSpec', 'VekRvv', 'VekNeon', ns_neon, ns_bridge, *ns_rvv.values()]:
            (coq / ns).mkdir(parents=True, exist_ok=True)
            flags += ['-Q', str(coq / ns), ns]

        def add(ns, name, source=None, text=None, goal=False):
            if source is not None:
                gates.check_no_forbidden_text(source, goal)
                text = Path(source).read_text()
            elif not goal:
                (coq / ns / 'tmp.txt').write_text(text)
                gates.check_no_forbidden_text(coq / ns / 'tmp.txt')
                (coq / ns / 'tmp.txt').unlink()
            (coq / ns / name).write_text(text)
            modules.append({'namespace': ns, 'name': name, 'path': str(coq / ns / name)})

        for f in ['Vspec', 'RvvLanes', 'NeonModel', 'NeonLanes']:
            add('VekLib', f + '.v', work / 'lib/coq' / (f + '.v'))
        add('VektoSpec', 'Observation.v', pkg / 'spec/observation.v')
        for ns, name in [('VekRvv', n) for n in sch_rvv] + [('VekNeon', sch_neon)]:
            add(ns, name + '_strategy_goal.v', pkg / 'proof/lowered' / ns / (name + '_strategy_goal.v'), goal=True)
            add(ns, name + '_strategy_proof.v', work / 'lib/strategies' / (name + '_strategy_proof.v'))
        fin = []   # (namespace, stem, (checked file stem, module name))

        # bridge
        goal = (pkg / 'proof/lowered' / ns_bridge / 'bridge_goal.v').read_text()
        add(ns_bridge, 'bridge_goal.v', pkg / 'proof/lowered' / ns_bridge / 'bridge_goal.v', goal=True)
        text = bridgebody.checked(k, ns_bridge, goal)
        store(text, pkg / 'proof/bridge' / ns_bridge / 'bridge_checked.v')
        add(ns_bridge, 'bridge_checked.v', text=text)
        fin.append((ns_bridge, 'bridge', ('bridge_checked', 'CheckedBridge')))
        # NEON
        goal = (pkg / 'proof/lowered' / ns_neon / 'kernel_goal.v').read_text()
        add(ns_neon, 'kernel_goal.v', pkg / 'proof/lowered' / ns_neon / 'kernel_goal.v', goal=True)
        for fname, text in neonbody.assemble(k, ns_neon, goal).items():
            store(text, pkg / 'proof/coq' / ns_neon / fname)
            add(ns_neon, fname, text=text)
        fin.append((ns_neon, 'kernel', ('kernel_checked', 'Checked_kernel')))
        # RVV
        for vlen in VLENS:
            ns = ns_rvv[vlen]
            goal = (pkg / 'proof/lowered' / ns / 'kernel_goal.v').read_text()
            add(ns, 'Model.v', text=rvvbody.model(vlen))
            add(ns, 'kernel_goal.v', pkg / 'proof/lowered' / ns / 'kernel_goal.v', goal=True)
            body = rvvbody.body(k, vlen, k.rvv_fn, goal)
            text = rvvbody.header(k, ns, 'kernel') + body + 'End Checked_kernel.\n'
            store(text, pkg / 'proof/coq' / ns / 'kernel_checked.v')
            add(ns, 'kernel_checked.v', text=text)
            fin.append((ns, 'kernel', ('kernel_checked', 'Checked_kernel')))
        status['gates']['proofs'] = True
        compile_modules(modules, run_dir, flags, execute, args.jobs)
        status['freshly_compiled_local_modules'] = len(modules)
        status['gates']['compile'] = True

        obligations = gates.proof_obligations(run_dir, fin)
        final_check = run_dir / 'FinalCheck.v'
        final_check.write_text(gates.final_check_text(fin, obligations))
        execute(['qcp-env', 'coqc', *flags, final_check], 'FinalCheck', 7200)
        status['gates']['final_check_modules'] = True
        allow = work / 'lib/assumptions-allowlist.txt'
        status['assumptions'] = gates.check_assumptions(run_dir, obligations, allow)
        status['gates']['print_assumptions'] = True

        # ---------------------------------------------------------------- witness
        witness_text = witness.proof_text(k)
        store(witness_text, pkg / 'proof/witness/NonEmpty.v')
        wfile, statement = gates.build_witness(witness_text, run_dir, pkg / 'proof/lowered' / ns_bridge / 'bridge_goal.v')
        execute(['qcp-env', 'coqc', *flags, wfile], 'Witness', 600)
        status['witness_axioms'] = gates.check_witness_log(run_dir, allow)
        status['witness_statement'] = statement
        status['gates']['nonemptiness_witness'] = True

        # ---------------------------------------------------------------- intrinsic difftest
        tools_dir = None
        for p in work.parents:
            if (p / 'research/sol-pipeline-comparison-20261030/tools/ziglang/zig').is_file():
                tools_dir = p / 'research/sol-pipeline-comparison-20261030/tools'
        assert tools_dir, 'cross-toolchain directory not found'
        summary = difftest.run_difftest(run_dir, flags, execute, tools_dir, VLENS, work / 'lib/difftest')
        status['difftest'] = summary
        status['gates']['intrinsic_difftest'] = True

        # ---------------------------------------------------------------- call closure
        decl_texts = [(work / 'lib/contracts/neon/decls.h').read_text(), (work / 'lib/contracts/rvv/decls.h.in').read_text()]
        library = {}
        for t in decl_texts:
            for m in re.finditer(r'(?m)^[A-Za-z_][\w \t\*]*?\b([A-Za-z_]\w*)\s*\([^;{}]*\)\s*(/\*@(?:(?!\*/).)*\*/)\s*;', t, re.S):
                library[m.group(1)] = m.group(2)
        assert library, 'no intrinsic declarations found'
        for fn, contract in library.items():
            assert 'False' not in contract, 'intrinsic contract with False: ' + fn
        proved = {}
        for (ns, stem), _text in units.items():
            goal = (coq / ns / (stem + '_goal.v')).read_text()
            for fn in gates.proved_functions(goal):
                proved.setdefault(fn, set()).add((ns, stem))
        defs = {}
        for (ns, stem), text in units.items():
            for fn, (_sig, body) in gates.function_defs(text).items():
                defs.setdefault(fn, []).append((ns, stem, body))
        closure, intrinsics, missing, queue = {}, set(), [], ['equivalent']
        while queue:
            fn = queue.pop()
            if fn in closure:
                continue
            bodies = [b for b in defs.get(fn, []) if (b[0], b[1]) in proved.get(fn, set())]
            if not bodies:
                closure[fn] = None
                if fn in library:
                    intrinsics.add(fn)
                else:
                    missing.append(fn)
                continue
            closure[fn] = sorted({(ns, stem) for ns, stem, _ in bodies})
            for ns, stem, body in bodies:
                queue += sorted(gates.callees(body))
        assert not missing, 'Call closure: no proved body and not a reviewed intrinsic: ' + ', '.join(sorted(missing))
        status['call_closure'] = {fn: v for fn, v in sorted(closure.items())}
        status['intrinsics_used'] = sorted(intrinsics)
        assert (ns_neon, 'kernel') in {tuple(x) for x in (closure.get(k.neon_fn) or [])}, 'NEON kernel not proved'
        for vlen in VLENS:
            assert (ns_rvv[vlen], 'kernel') in {tuple(x) for x in (closure.get(k.rvv_fn) or [])}, 'RVV kernel not proved at VLEN %d' % vlen
        keys = list(summary['neon']) + list(summary['rvv'])
        coverage = {}
        for fn in sorted(intrinsics):
            if fn in NON_INSTRUCTION:
                coverage[fn] = 'not an instruction: ' + NON_INSTRUCTION[fn]
                continue
            prefix = COVERED_BY.get(fn)
            assert prefix, 'intrinsic without difftest mapping: ' + fn
            hit = [x for x in keys if x.startswith(prefix)]
            assert hit, 'intrinsic %s: no difftest summary key starts with %r' % (fn, prefix)
            coverage[fn] = hit
        status['intrinsic_difftest_coverage'] = coverage
        status['gates']['call_closure'] = True
        assert gates.sha_file(pkg / 'spec.c') == status['spec_sha256'], 'spec.c changed during checking'

        # ---------------------------------------------------------------- the primary result: original B is not equivalent to A
        status['original_counterexample'] = cexgate.run(k, pkg, run_dir, work, tools_dir, VLENS, execute)
        status['gates']['original_counterexample'] = True
        status.update(passed=True, reused_experiment_vo_files=False, limits=ledger['limits'])
    except BaseException as error:
        status['failure'] = str(error)[-3000:]
        raise
    finally:
        (run_dir / 'status.json').write_text(json.dumps(status, indent=2) + '\n')
        print(json.dumps({'passed': status['passed'], 'gates': status['gates'],
                          'modules': status.get('freshly_compiled_local_modules')}), flush=True)
