#!/usr/bin/env python3
"""The only final entry of the vclamp package (E3-34): XNNPACK {s8,u8}-vclamp-neon-u64 (AArch64 NEON) vs
{s8,u8}-vclamp-avx2-u128 (x86-64 AVX2).

  python3 proof/check.py --jobs 32 --run-dir <empty dir>

Everything is rebuilt in a fresh run directory (no historical .vo / log is read).  Gates, in order:
  identity            impl/, contract libraries, difftest harness, tool, spec.c, spec/observation.v match ledger.json;
                      spec.c defines exactly equivalent_s8 / equivalent_u8; XNNPACK pin; no forbidden text in hand-written Coq
  lowering            rvv_ptr_lower (vendored 1.12.1) regenerates proof/lowered/tool/* byte for byte (neon: R29 switch off, x86 default)
  units               kernel units are token-identical to the tool output; bridge unit = generated contracts + spec.c::equivalent_<S>;
                      the contract of each kernel in the bridge unit equals the contract of its kernel unit
  qcp_goals           QCP regenerates every goal / strategy file = proof/lowered/qcp/*
  compile             every Coq module compiled from scratch (4 kernels, 2 bridges, strategies, spec libraries)
  final_check         `Module Checked : VC_Correct` of each unit: every field is a proved lemma
  print_assumptions   Print Assumptions of every field (and of the main-result lemmas) against proof/assumptions-allowlist.txt
  witness             non-emptiness of the Require of spec.c::equivalent_<S> (statement read off the QCP goal)
  intrinsic_difftest  named Coq functions of the contract libraries vs the real instructions (QEMU AArch64 / host AVX2);
                      kernel-level difftest of the four original kernels
  call_closure        every function called (transitively) from equivalent_<S> has a proved body, or is an intrinsic of the
                      reviewed contract libraries with difftest evidence; x86 operation wrappers are mechanically checked
                      to be plain forwards of one intrinsic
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
from parallel import compile_modules  # noqa: E402

TYPES = ('s8', 'u8')
COQ_RLIMIT = 34359738368          # 32 GiB per coqc (user limit 11-07)
QCP_RLIMIT = 103079215104         # 96 GiB per whole-kernel QCP run
NEON_FN = lambda s: 'xnn_%s_vclamp_ukernel__neon_u64' % s
AVX_FN = lambda s: 'xnn_%s_vclamp_ukernel__avx2_u128' % s
NS_NEON, NS_AVX = 'VclampNeon', 'VclampAvx'
NS_BRIDGE = {'s8': 'VclampBridgeS8', 'u8': 'VclampBridgeU8'}
KSTEM_NEON = {'s8': 'kernel', 'u8': 'kernel_u8'}
KSTEM_AVX = {'s8': 'kernel_s8', 'u8': 'kernel_u8'}
MAIN_LEMMAS = ['a_ne_b8s', 'a_ne_b8u', 'a_ne_b8s_full', 'a_ne_b8u_full', 'a_out_eq_b8s', 'a_out_eq_b8u']
NORM = lambda t: re.sub(r'\s+', ' ', t)


def repo_root():
    for p in PKG.parents:
        if (p / 'benchmark/XNNPACK').is_dir() and (p / 'tools/rvv_ptr_lower').is_dir():
            return p
    sys.exit('Cannot find the repository root (benchmark/XNNPACK, tools/rvv_ptr_lower) above the package')


def function_header(text, name):
    """Signature + With/Require/Ensure comment of function `name` (declaration or definition) in preprocessed C."""
    m = re.search(r'(?m)^[A-Za-z_][\w \t\*]*?\b' + re.escape(name) + r'\s*\([^;{}]*\)\s*(/\*@(?:(?!\*/).)*\*/)', text, re.S)
    assert m, 'No contract found for ' + name
    return NORM(m.group(0))


def check_forwarding(header_text, names):
    """Mechanical check of the x86 operation wrappers of the tool output (qcp_x86_ptr_ops.h): each used wrapper macro is
    `#define NAME(r, a0, ...) (PRELUDE, *(r) = _mm_INTRIN(*(a0), (a1), ...))` or without the result `(PRELUDE, _mm_INTRIN(...))`:
    exactly one intrinsic call whose arguments are the parameters in their original order, each once, with no constant,
    cast or swap (an argument is `a` or `*(a)`/`(a)`)."""
    done = {}
    for name in names:
        if name.startswith('qcp_copy___m'):
            m = re.search(r'#define ' + name + r'\((\w+), (\w+)\) \(QCP_XC_DISTINCT\([^\n]*\), \*\(\1\) = \*\(\2\)\)', header_text)
            assert m, 'copy wrapper of unexpected shape: ' + name
            done[name] = 'struct copy'
            continue
        m = re.search(r'(?m)^#define ' + re.escape(name) + r'\(([^)]*)\) \((.*)\)$', header_text)
        assert m, 'wrapper macro not found: ' + name
        params = [p.strip() for p in m.group(1).split(',')]
        body = m.group(2)
        body, n = re.subn(r'^(?:\(\(void\)0\)|QCP_XC_DISTINCT\("' + re.escape(name) + r'"(?:, \(\w+\))+\)), ', '', body)
        assert n == 1, 'wrapper %s has an unexpected prelude: %s' % (name, body)
        m2 = re.match(r'^(?:\*\((\w+)\) = )?(_mm\w*)\((.*)\)$', body)
        assert m2, 'wrapper %s is not a plain forward of one intrinsic: %s' % (name, body)
        result, intrin, args = m2.groups()
        want = [p for p in params if p != result]
        got = [re.sub(r'^\*?\((\w+)\)$', r'\1', a.strip()) for a in re.split(r',\s*(?![^()]*\))', args)]
        assert got == want, 'wrapper %s does not forward its parameters in order: %s vs %s' % (name, got, want)
        assert (result is None) or params[0] == result, name
        assert intrin == name[len('qcpo_'):], 'wrapper %s forwards to a different intrinsic: %s' % (name, intrin)
        done[name] = intrin
    return done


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
    repo = repo_root()
    records = []
    status = {'passed': False, 'command_line': [sys.executable] + sys.argv, 'run_directory': str(run), 'package': str(PKG), 'parallel_jobs': args.jobs,
              'spec_sha256': gates.sha_file(PKG / 'spec.c'), 'records': records, 'gates': {}}
    lock = threading.Lock()

    def execute(command, label, timeout=300, cwd=None, env=None, rlimit=None):
        command = list(map(str, command))
        if command[:2] == ['qcp-env', 'coqc']:
            rlimit = COQ_RLIMIT
            if cwd is None:
                cwd = run / 'jobs' / label
                cwd.mkdir(parents=True, exist_ok=True)
        if rlimit:
            command = ['prlimit', '--as=%d' % rlimit] + command
        if cwd is None:
            cwd = run
        started = time.monotonic()
        log = run / (label + '.log')
        with log.open('w') as output:
            result = subprocess.run(command, cwd=cwd, stdout=output, stderr=output, timeout=timeout, env=env)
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
        # ------------------------------------------------------------------ identity
        gates.check_identity(PKG, ledger)
        spec_text = (PKG / 'spec.c').read_text()
        defined = re.findall(r'(?m)^[A-Za-z_][\w \*]*\b(\w+)\s*\([^;{]*\)\s*(?:/\*@(?:(?!\*/).)*\*/)?\s*\{', spec_text, re.S)
        assert defined == ['equivalent_s8', 'equivalent_u8'], 'spec.c must define exactly equivalent_s8 and equivalent_u8'
        xnn = repo / 'benchmark/XNNPACK'
        head = subprocess.run(['git', '-C', str(xnn), 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
        assert head.startswith(ledger['xnnpack']['commit']), 'XNNPACK is not at the pinned commit'
        assert gates.sha_file(xnn / 'src/xnnpack/unaligned.h') == gates.sha_file(PKG / 'impl/unaligned.h'), 'impl/unaligned.h is not the XNNPACK header'
        approvals = {a['id']: a for a in ledger['approvals']}
        hsz = approvals['Hsz']
        assert hsz['approved_by'] == 'user' and hsz['date'] == '2026-11-09' and hsz['axiom'] == 'Axiom Hsz : sizeof("__m256i") = 32.'
        assert gates.sha_file(repo / hsz['consistency_proof']['path']) == hsz['consistency_proof']['sha256'], 'Hsz consistency proof (Consistency.v) changed or missing'
        status['approvals'] = ledger['approvals']
        status['gates']['identity'] = True

        # ------------------------------------------------------------------ lowering
        tool = PKG / 'tools-vendor/rvv_ptr_lower/rvv_ptr_lower.py'
        assert gates.sha_file(tool) == ledger['tool']['sha256'], 'vendored rule tool differs from the sha256 pinned in the ledger'
        assert gates.sha_file(tool.parent / 'config.json') == ledger['tool']['config_sha256'], 'vendored rule-tool config differs from the pinned sha256'
        for entry in ledger['lowering']:
            if entry.get('config'):
                assert gates.sha_file(PKG / entry['config']) == entry['config_sha256'], 'lowering config changed: ' + entry['config']
        env = dict(os.environ, RVV_PTR_LOWER_REPO=str(repo))
        for entry in ledger['lowering']:
            out = run / 'lowering' / entry['name']
            out.mkdir(parents=True)
            command = [sys.executable, '-I', tool, PKG / entry['input'], '--out-dir', out, '--isa', entry['isa']]
            if entry.get('config'):
                command += ['--config', PKG / entry['config']]
            execute(command, 'lower-' + entry['name'], 600, env=env)
            produced = sorted(p.name for p in out.iterdir())
            for name in produced:
                compare(out / name, PKG / entry['lowered_dir'] / name, 'Lowering')
            assert produced == sorted(p.name for p in (PKG / entry['lowered_dir']).iterdir()), 'lowered file set differs: ' + entry['name']
            info = json.loads((out / (Path(entry['input']).stem + '.normalization.json')).read_text())
            assert info['tool'] == ledger['tool']['version'], 'unexpected tool version ' + info['tool']
        status['tool'] = ledger['tool']
        status['gates']['lowering'] = True

        # ------------------------------------------------------------------ units
        low = lambda name, stem: (run / 'lowering' / name / (stem + '.normalized.c'))
        unit_jobs = []     # dict(key, ns, unit, stem, slp)
        for s in TYPES:
            for isa, ns, gen, kfn, stem in (('neon', NS_NEON, 'neon_unit.py', NEON_FN(s), KSTEM_NEON[s]),
                                            ('avx', NS_AVX, 'avx_unit.py', AVX_FN(s), KSTEM_AVX[s])):
                lowered_name = ('neon-' if isa == 'neon' else 'x86-') + s
                lowered_stem = '%s-vclamp-%s' % (s, 'neon-u64' if isa == 'neon' else 'avx2-u128')
                lowered = low(lowered_name, lowered_stem).read_text()
                udir = run / 'units' / ('%s-%s' % (isa, s))
                udir.mkdir(parents=True)
                unit = udir / (stem + '.c')
                execute([sys.executable, PROOF / 'gen' / gen, s, low(lowered_name, lowered_stem), unit], 'unit-%s-%s' % (isa, s), 60)
                marker = 'void ' + kfn + '('
                assert gates.tokens(unit.read_text()[unit.read_text().index(marker):]) == gates.tokens(lowered[lowered.index(marker):]), \
                    'kernel unit is not token-identical to the lowered kernel: ' + kfn
                assert gates.tokens(lowered[lowered.index(marker):]) , kfn
                unit_jobs.append({'key': '%s-%s' % (isa, s), 'ns': ns, 'unit': unit, 'stem': stem, 'slp': PKG / 'contracts' / isa, 's': s, 'isa': isa, 'fn': kfn})
        for s in TYPES:
            bdir = run / 'units' / ('bridge-' + s)
            bdir.mkdir(parents=True)
            execute([sys.executable, PROOF / 'gen' / 'gen_bridge.py', s, bdir, PKG / 'spec.c'], 'unit-bridge-' + s, 60)
            unit_jobs.append({'key': 'bridge-' + s, 'ns': NS_BRIDGE[s], 'unit': bdir / ('bridge_%s.c' % s), 'stem': 'bridge_' + s, 'slp': bdir, 's': s, 'isa': 'bridge', 'fn': None})
        # spec.c's equivalent_<S> is copied verbatim into the bridge unit
        for s in TYPES:
            text = (run / 'units' / ('bridge-' + s) / ('bridge_%s.c' % s)).read_text()
            eq = spec_text[spec_text.index('int equivalent_%s(' % s):]
            if s == 's8':
                eq = eq[:eq.index('int equivalent_u8(')]
            assert NORM(eq) in NORM(text), 'bridge unit does not contain spec.c::equivalent_' + s
            for line in re.findall(r'(?m)^typedef[^\n]*;$', spec_text):
                assert NORM(line) in NORM(text) or NORM(line) in NORM((run / 'units' / ('bridge-' + s) / ('bridge_model_%s.h' % s)).read_text()), 'spec.c typedef missing in bridge: ' + line
        status['gates']['units'] = True

        # ------------------------------------------------------------------ QCP
        def run_qcp(job):
            key, ns, unit, stem, slp = job['key'], job['ns'], job['unit'], job['stem'], job['slp']
            work = run / 'qcp' / key
            (work / 'gen').mkdir(parents=True)
            flat = work / (stem + '.c')
            execute(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I', slp, unit, '-o', flat], key + '-cpp', 120)
            execute(['qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info', '--input-file=' + str(flat),
                     '--coq-output-dir=' + str(work / 'gen'), '--coq-logic-path=' + ns, '-slp', str(slp), ns],
                    key + '-qcp', 7200, rlimit=QCP_RLIMIT)
            return job, flat.read_text(), work / 'gen' / (stem + '_goal.v')

        strategy_tool = Path(shutil.which('qcp')).resolve().parent / 'StrategyCheck'
        strategy_jobs = []
        for s in TYPES:
            strategy_jobs.append(('neon-' + s, NS_NEON, PKG / ('contracts/neon/bytes_%s.strategies' % s), s))
            strategy_jobs.append(('avx-' + s, NS_AVX, PKG / ('contracts/avx/bytes_%s.strategies' % s), s))
            strategy_jobs.append(('bridge-' + s, NS_BRIDGE[s], run / 'units' / ('bridge-' + s) / ('bytes_%s.strategies' % s), s))

        def run_strategy(job):
            key, ns, path, s = job
            sdir = run / 'strategy' / key
            sdir.mkdir(parents=True)
            execute([strategy_tool, '--arch=64', '--endian=little', '--no-exec-info', '--input-file=' + str(path),
                     '--coq-output-dir=' + str(sdir), '--coq-logic-path=' + ns], key + '-strategy', 1800)
            return sdir / ('bytes_%s_strategy_goal.v' % s)

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            qcp_futures = [pool.submit(run_qcp, j) for j in unit_jobs]
            strategy_futures = [pool.submit(run_strategy, j) for j in strategy_jobs]
            qcp_results = [f.result() for f in qcp_futures]
            strategy_results = [f.result() for f in strategy_futures]
        flat_text, goal_path = {}, {}
        for job, text, fresh in qcp_results:
            flat_text[job['key']] = text
            goal_path[job['key']] = fresh
            compare(fresh, PKG / 'proof/lowered/qcp' / job['ns'] / fresh.name, 'QCP goal')
        strategy_path = {}
        for (key, ns, path, s), fresh in zip(strategy_jobs, strategy_results):
            strategy_path[key] = fresh
            compare(fresh, PKG / 'proof/lowered/qcp' / ns / fresh.name, 'Strategy goal')
        status['gates']['qcp_goals_match_lowered'] = True

        # kernel contract identity: the contract the bridge assumes for a kernel is the one proved for it
        for s in TYPES:
            for isa, fn in (('neon', NEON_FN(s)), ('avx', AVX_FN(s))):
                assert function_header(flat_text['%s-%s' % (isa, s)], fn) == function_header(flat_text['bridge-' + s], fn), \
                    'contract of %s in the bridge differs from its kernel unit' % fn
        status['gates']['kernel_contracts_equal_bridge_contracts'] = True

        # ------------------------------------------------------------------ Coq staging
        coq = run / 'coq'
        flags = config['flags'][2:]
        namespaces = ['VclampSpec', 'VektoSpec', NS_NEON, NS_AVX, *NS_BRIDGE.values()]
        for ns in namespaces:
            (coq / ns).mkdir(parents=True, exist_ok=True)
            flags += ['-R', str(coq / ns), ns]
        modules = []

        def add(ns, name, source=None, text=None, goal=False):
            if source is not None:
                gates.check_no_forbidden_text(source, goal)
                text = Path(source).read_text()
            target = coq / ns / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text)
            modules.append({'namespace': ns, 'name': name, 'path': str(target)})

        add('VclampSpec', 'VclampSpec.v', PKG / 'proof/bridge/VclampSpec/VclampSpec.v')
        add('VclampSpec', 'BridgeSpec.v', PKG / 'proof/bridge/VclampSpec/BridgeSpec.v')
        add('VektoSpec', 'Observation.v', PKG / 'spec/observation.v')
        add(NS_NEON, 'NeonModel.v', PKG / 'contracts/neon/NeonModel.v')
        add(NS_AVX, 'AvxModel.v', PKG / 'contracts/avx/AvxModel.v')
        for ns, base in ((NS_NEON, PKG / 'proof/coq/VclampNeon'), (NS_AVX, PKG / 'proof/coq/VclampAvx')):
            for path in sorted(base.rglob('*.v')):
                add(ns, path.relative_to(base).as_posix(), path)
        for s in TYPES:
            for path in sorted((PKG / 'proof/bridge' / NS_BRIDGE[s]).rglob('*.v')):
                add(NS_BRIDGE[s], path.relative_to(PKG / 'proof/bridge' / NS_BRIDGE[s]).as_posix(), path)
        goal_files = {}
        for s in TYPES:
            add(NS_NEON, KSTEM_NEON[s] + '_goal.v', goal_path['neon-' + s], goal=True)
            add(NS_AVX, 'kernel_goal_%s.v' % s, goal_path['avx-' + s], goal=True)
            add(NS_BRIDGE[s], 'bridge_%s_goal.v' % s, goal_path['bridge-' + s], goal=True)
            for key, ns in (('neon-' + s, NS_NEON), ('avx-' + s, NS_AVX), ('bridge-' + s, NS_BRIDGE[s])):
                add(ns, 'bytes_%s_strategy_goal.v' % s, strategy_path[key], goal=True)
        main_text = ('Require Import VclampSpec.VclampSpec VclampSpec.BridgeSpec VektoSpec.Observation.\n' +
                     ''.join('Print Assumptions %s.\n' % n for n in MAIN_LEMMAS))
        add('VclampSpec', 'MainResults.v', text=main_text)
        compile_modules(modules, run, flags, execute, args.jobs)
        status['freshly_compiled_local_modules'] = len(modules)
        status['gates']['compile'] = True

        # ------------------------------------------------------------------ final check + Print Assumptions
        allowlist = gates.read_allowlist(PROOF / 'assumptions-allowlist.txt')
        finals = []
        for s in TYPES:
            finals.append((NS_NEON, 'Final_%s.v' % s, goal_path['neon-' + s], strategy_path['neon-' + s]))
            finals.append((NS_AVX, 'Final_%s.v' % s, goal_path['avx-' + s], strategy_path['avx-' + s]))
            finals.append((NS_BRIDGE[s], 'BridgeFinal_%s.v' % s, goal_path['bridge-' + s], strategy_path['bridge-' + s]))
        status['final_checks'] = {}
        total_fields = 0
        for ns, name, goal, strategy in finals:
            final_src = (coq / ns / name).read_text()
            texts = [goal.read_text(), strategy.read_text()]
            fields = gates.vc_fields(texts, texts[0])
            assert len(fields) == len(set(fields))
            printed = re.findall(r'(?m)^Print Assumptions Checked\.(\w+)\.$', final_src)
            assert sorted(printed) == sorted(fields), '%s: Print Assumptions lines differ from the VC_Correct fields (%d vs %d)' % (name, len(printed), len(fields))
            assert re.search(r'(?m)^Module Checked : VC_Correct\.$', final_src) and 'End Checked.' in final_src
            log = (run / ('%s-%s.log' % (ns, name[:-2]))).read_text()
            blocks = len(re.findall(r'(?m)^(?:Closed under the global context|Axioms:)', log))
            assert blocks == len(fields), '%s: %d assumption blocks for %d fields' % (name, blocks, len(fields))
            assert 'addr_of_arrow_field_inv' not in log, '%s: forbidden (inconsistent) axiom addr_of_arrow_field_inv' % name
            names = gates.axiom_names(log)
            bad = sorted(n for n in names if not gates.allowed(n, allowlist))
            assert not bad, '%s: axioms outside the allowlist: %s' % (name, bad)
            status['final_checks'][ns + '/' + name] = {'fields': len(fields), 'axioms': sorted(names)}
            total_fields += len(fields)
        log = (run / 'VclampSpec-MainResults.log').read_text()
        main_blocks = len(re.findall(r'(?m)^(?:Closed under the global context|Axioms:)', log))
        assert main_blocks == len(MAIN_LEMMAS), 'MainResults: %d blocks for %d lemmas' % (main_blocks, len(MAIN_LEMMAS))
        assert 'addr_of_arrow_field_inv' not in log, 'MainResults: forbidden axiom addr_of_arrow_field_inv'
        names = gates.axiom_names(log)
        assert not [n for n in names if not gates.allowed(n, allowlist)], 'MainResults axioms outside the allowlist'
        status['main_results'] = {'lemmas': MAIN_LEMMAS, 'axioms': sorted(names)}
        status['obligations'] = total_fields
        status['gates']['final_check_modules'] = True
        status['gates']['print_assumptions'] = True

        # ------------------------------------------------------------------ non-emptiness witness
        witness_dir = PROOF / 'witness'
        hdr = (witness_dir / 'hdr.v').read_text()
        lib = (witness_dir / 'lib.v').read_text()
        status['witness_statement'] = {}
        for s in TYPES:
            goal_text = (coq / NS_BRIDGE[s] / ('bridge_%s_goal.v' % s)).read_text()
            statement, variables = gates.witness_statement(goal_text, 'equivalent_' + s, None)
            body = (witness_dir / ('body_%s.v' % s)).read_text()
            gates.check_no_forbidden_text(witness_dir / ('body_%s.v' % s))
            text = hdr + statement + lib + body + '\nPrint Assumptions equivalent_pre_nonempty.\n'
            path = run / ('Witness_%s.v' % s)
            path.write_text(text)
            execute(['qcp-env', 'coqc', *flags, path], 'Witness_' + s, 900)
            log = (run / ('Witness_%s.log' % s)).read_text()
            names = gates.axiom_names(log)
            assert not [n for n in names if not gates.allowed(n, allowlist)], 'witness axioms outside the allowlist'
            status['witness_statement'][s] = {'statement': statement, 'axioms': sorted(names)}
        status['gates']['nonemptiness_witness'] = True

        # ------------------------------------------------------------------ differential tests
        tools = repo / 'research/sol-pipeline-comparison-20261030/tools'
        dt = {}
        for isa, extra in (('neon', ['VclampSpec=%s' % (coq / 'VclampSpec'), 'VclampNeon=%s' % (coq / NS_NEON)]),
                           ('avx', ['VclampAvx=%s' % (coq / NS_AVX), 'VclampSpec=%s' % (coq / 'VclampSpec')])):
            out = run / 'difftest' / isa
            command = [sys.executable, PKG / 'contracts/difftest' / isa / 'run.py', out] + ([tools] if isa == 'neon' else []) + extra
            execute(command, 'difftest-' + isa, 3600)
            dt[isa] = json.loads((out / 'result.json').read_text())
            assert dt[isa]['ok'] and all(v['mismatches'] == 0 and v['cases'] > 0 for v in dt[isa]['functions'].values()), 'intrinsic difftest mismatch: ' + isa
        # helpers with C bodies used as contracts (unaligned_store_*): the difftest must execute the ORIGINAL body from the pinned header
        hw_text = (PKG / 'contracts/difftest/avx/hw.c').read_text()
        assert re.search(r'(?m)^#include UNALIGNED_H$', hw_text), 'hw.c does not include the original unaligned.h'
        assert not re.search(r'(?m)^\s*(?:XNN_INLINE\s+)?(?:static\s+)?(?:inline\s+)?(?:void|uint\d+_t)\s+unaligned_\w+\s*\(', hw_text), 'hw.c redefines an unaligned_* helper'
        assert dt['avx']['unaligned_h_sha256'] == gates.sha_file(repo / 'benchmark/XNNPACK/src/xnnpack/unaligned.h') == gates.sha_file(PKG / 'impl/unaligned.h'), 'difftest did not use the pinned unaligned.h'
        original_body = {}
        for s in TYPES:
            for fn, entry in ledger['intrinsic_table'][s].items():
                if entry.get('original_body'):
                    ob = entry['original_body']
                    assert ob['header'] == 'impl/unaligned.h' and re.search(r'\b%s\(buf \+ off' % re.escape(fn), hw_text), 'hw.c does not call the original %s' % fn
                    for k in entry['keys']:
                        r = dt['avx']['functions'][k]
                        assert r['cases'] > 0 and r['mismatches'] == 0, 'original-body difftest %s' % k
                        original_body[k] = r
        assert len(original_body) == 4, sorted(original_body)
        status['original_body_difftest'] = original_body
        kdir = run / 'difftest' / 'kernels'
        kdir.mkdir(parents=True)
        execute([sys.executable, PKG / 'difftest/run.py', '--out', kdir / 'result.json'], 'difftest-kernels', 3600,
                env=dict(os.environ, VEKTO_REPO=str(repo), VEKTO_DT_BUILD=str(kdir / 'build')))
        kres = json.loads((kdir / 'result.json').read_text())
        for s in TYPES:
            r = kres[s]
            assert r['neon_model_mismatch'] == 0 and r['avx2_model_mismatch'] == 0 and r['guard_fail'] == 0 and r['a_ne_b_with_lo_le_hi'] == 0, 'kernel difftest ' + s
            assert r['a_ne_b'] > 0, 'kernel difftest found no lo>hi disagreement for ' + s
        status['difftest'] = {'neon': {'total_cases': dt['neon']['total_cases'], 'compiler': dt['neon']['compiler']},
                              'avx': {'total_cases': dt['avx']['total_cases'], 'compiler': dt['avx']['gcc']},
                              'kernels': {s: {k: v for k, v in kres[s].items() if k != 'ne_examples'} for s in TYPES}}
        status['gates']['intrinsic_difftest'] = True

        # ------------------------------------------------------------------ call closure
        proved_by_unit = {}
        defs_by_unit = {}
        decl_by_unit = {}
        for job in unit_jobs:
            key = job['key']
            goal_text = (goal_path[key]).read_text()
            proved_by_unit[key] = gates.proved_functions(goal_text)
            defs_by_unit[key] = gates.function_defs(flat_text[key])
            decl_by_unit[key] = gates.declared_functions(flat_text[key])
        table = ledger['intrinsic_table']
        wrapper_header = {}
        for s in TYPES:
            wrapper_header[s] = (run / 'lowering' / ('x86-' + s) / 'qcp_x86_ptr_ops.h').read_text()
        closure = {}
        used_x86 = {s: set() for s in TYPES}
        for s in TYPES:
            queue = ['equivalent_' + s]
            seen = {}
            while queue:
                fn = queue.pop()
                if fn in seen:
                    continue
                places = [(job['key'], defs_by_unit[job['key']][fn][1]) for job in unit_jobs
                          if fn in defs_by_unit[job['key']] and fn in proved_by_unit[job['key']]]
                if fn == 'equivalent_' + s or fn == 'compare_outputs_' + s:
                    places = [p for p in places if p[0] == 'bridge-' + s]
                assert len(places) >= 1 or fn in table[s], 'call closure: no proved body and not a reviewed intrinsic: ' + fn
                if places:
                    seen[fn] = {'proved_in': [p[0] for p in places]}
                    for key, body in places:
                        queue += sorted(gates.callees(body))
                else:
                    seen[fn] = {'intrinsic': table[s][fn]}
            closure[s] = seen
            for k in (NEON_FN(s), AVX_FN(s)):
                assert any(p.endswith(s) for p in seen[k]['proved_in']), k
            # every intrinsic called in a kernel unit has a contract in the reviewed library of its ISA, and difftest evidence
            for job in unit_jobs:
                if job['s'] != s or job['isa'] not in ('neon', 'avx'):
                    continue
                for fn, info in seen.items():
                    if 'intrinsic' not in info:
                        continue
                for fn in sorted(gates.callees(defs_by_unit[job['key']][job['fn']][1])):
                    assert fn in decl_by_unit[job['key']], 'callee without a contract in the library: ' + fn
                    entry = table[s][fn]
                    assert entry['isa'] in (job['isa'], 'both'), fn
                    if entry['evidence'] == 'difftest':
                        for k in entry['keys']:
                            r = dt[job['isa']]['functions'].get(k)
                            assert r and r['cases'] > 0 and r['mismatches'] == 0, 'no difftest evidence for %s (%s)' % (fn, k)
                        contract = function_header(flat_text[job['key']], fn) if re.search(r'\b' + fn + r'\s*\(', flat_text[job['key']]) else ''
                        for named in entry['named']:
                            assert named in contract, 'contract of %s does not use the named function %s' % (fn, named)
                    if job['isa'] == 'avx' and fn.startswith(('qcpo_', 'qcp_copy_')):
                        used_x86[s].add(fn)
        status['call_closure'] = closure
        status['x86_wrapper_forwarding'] = {s: check_forwarding(wrapper_header[s], sorted(used_x86[s])) for s in TYPES}
        status['gates']['call_closure'] = True
        assert gates.sha_file(PKG / 'spec.c') == status['spec_sha256'], 'spec.c changed during checking'
        status.update(passed=True, reused_experiment_vo_files=False, limits=ledger['limits'])
    except BaseException as error:
        status['failure'] = str(error)[-3000:]
        raise
    finally:
        (run / 'status.json').write_text(json.dumps(status, indent=2, default=str) + '\n')
        print(json.dumps({'passed': status['passed'], 'gates': status['gates'],
                          'modules': status.get('freshly_compiled_local_modules')}), flush=True)


if __name__ == '__main__':
    main()
