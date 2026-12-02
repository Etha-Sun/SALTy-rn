"""Gates qcp / coq / final_check / print_assumptions / call_closure of proof/check.py."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import os
import re
import shutil
import sys

from common import (PKG, PROOF, GateError, callees_of, function_decls, function_defs, repo_root, require, run, sha_file)
from gates_a import UNITS, KERNEL_X86, KERNEL_HVX, X86_FLAGS, HVX_FLAGS, gen_env

PRLIMIT = ['prlimit', '--as=34359738368']      # 32 GiB per coqc
COQ_TIMEOUT = 7200
QCP_TIMEOUT = 7200
STRATS = ('ptr_array', 'uint_array')


def coq_flags():
    data = json.loads(Path(os.environ['QCP_COQ_FLAGS']).read_text())
    flags = data['flags']
    assert flags[:2] == ['qcp-env', 'coqc'], flags[:2]
    return flags[2:]


def logical_paths(run_dir):
    paths = [('coq/lib/rvv', 'VektoRvv'), ('coq/lib/x86', 'X86Lib'), ('coq/lib/hvx', 'HvxLib'), ('coq/UnpoolSpec', 'UnpoolSpec'),
             ('coq/VektoSpec', 'VektoSpec'), ('coq/strat', 'UnStrat'), ('coq/models/UnX86Model', 'UnX86Model')]
    paths += [('qcp/' + k, u['logic']) for k, u in UNITS.items()]
    out = []
    for d, logic in paths:
        out += ['-Q', str(run_dir / d), logic]
    return out


def compile_files(context, files, label):
    """coqc every file (in parallel; the caller guarantees that the files of one call do not depend on each other)."""
    run_dir = context['run_dir']
    flags = ['coqc'] + coq_flags() + logical_paths(run_dir)
    log_dir = run_dir / 'logs' / 'coq'

    def job(f):
        f = Path(f)
        cmd = PRLIMIT + ['timeout', str(COQ_TIMEOUT)] + flags + [str(f)]
        rc, out = run(cmd, cwd=f.parent, log=log_dir / (f.parent.name + '_' + f.name + '.log'), check=False, record=context['commands'])
        return f, rc, out

    with ThreadPoolExecutor(max_workers=context['jobs']) as ex:
        results = list(ex.map(job, files))
    for f, rc, out in results:
        require(rc == 0, 'coqc failed (%s): %s\n%s' % (label, f, out[-3000:]))
    return len(results)


# ------------------------------------------------------------------------------------------------ qcp

def _strategies(context):
    run_dir = context['run_dir']
    slp = run_dir / 'slp'
    slp.mkdir(parents=True, exist_ok=True)
    for p in (PROOF / 'strategies').iterdir():
        if p.suffix in ('.strategies', '.h'):
            shutil.copy(p, slp / p.name)
    out = run_dir / 'coq/strat'
    out.mkdir(parents=True, exist_ok=True)
    for name in STRATS:
        cmd = ['StrategyCheck', '--arch=64', '--endian=little', '--no-exec-info', '--input-file=%s.strategies' % name,
               '--coq-output-dir=' + str(out), '--coq-logic-path=UnStrat']
        run(cmd, cwd=slp, log=run_dir / 'logs' / ('strategy_%s.log' % name), timeout=900, record=context['commands'])
        require((out / ('%s_strategy_goal.v' % name)).is_file(), 'no strategy goal for ' + name)
        shutil.copy(PROOF / 'strategies' / ('%s_strategy_proof.v' % name), out / ('%s_strategy_proof.v' % name))


def _qcp(context, key):
    run_dir = context['run_dir']
    u = UNITS[key]
    unit_dir = run_dir / 'units' / key
    out = run_dir / 'qcp' / key
    out.mkdir(parents=True, exist_ok=True)
    src = 'equiv.c' if u['kind'] == 'equiv' else 'kernel.c'
    cmd = ['qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info', '--input-file=' + src,
           '--coq-output-dir=' + str(out), '--coq-logic-path=' + u['logic'], '-slp', str(run_dir / 'slp'), 'UnStrat']
    rc, text = run(cmd, cwd=unit_dir, log=run_dir / 'logs' / ('qcp_%s.log' % key), check=False, timeout=QCP_TIMEOUT, record=context['commands'])
    require(rc == 0 and 'Successfully finished symbolic execution' in text, 'QCP failed on %s (rc=%d): %s' % (key, rc, text[-1500:]))
    for kind in ('auto', 'manual'):
        f = out / ('%s_proof_%s.v' % (u['stem'], kind))
        require(f.is_file(), 'QCP did not write ' + f.name)
        shutil.copy(f, out / ('%s_proof_%s.stub.v' % (u['stem'], kind)))
    return key


def gate_qcp(context):
    run_dir = context['run_dir']
    _strategies(context)
    with ThreadPoolExecutor(max_workers=min(context['jobs'], len(UNITS))) as ex:
        list(ex.map(lambda k: _qcp(context, k), list(UNITS)))
    goals = [str(run_dir / 'qcp' / k / (UNITS[k]['stem'] + '_goal.v')) for k in UNITS]
    cmd = [sys.executable, PROOF / 'lib/scan_goal.py'] + goals
    rc, text = run(cmd, log=run_dir / 'logs' / 'scan_goal.log', check=False, record=context['commands'])
    require(rc == 0 and re.search(r'TOTAL: \d+ VCs, \d+ LHS atoms examined, 0 VCs with duplicate-address LHS in %d files' % len(goals), text), 'B1 scan: ' + text[-800:])
    counts = {k: len(re.findall(r'(?m)^Axiom proof_of_', (run_dir / 'qcp' / k / (UNITS[k]['stem'] + '_goal.v')).read_text())) for k in UNITS}
    return {'b1_scan': text.strip().splitlines()[-1], 'vcs': counts, 'scan_command': ' '.join(map(str, cmd))}


# ------------------------------------------------------------------------------------------------ coq

def _copy_libs(run_dir):
    pairs = [('contracts/lib/rvv/RvvModel.v', 'coq/lib/rvv/RvvModel.v')]
    pairs += [('contracts/lib/x86/%s.v' % n, 'coq/lib/x86/%s.v' % n) for n in ('X86Base', 'X86Lib', 'X86Range')]
    pairs += [('contracts/lib/hvx/coq/%s.v' % n, 'coq/lib/hvx/%s.v' % n) for n in ('HvxModel', 'HvxViews', 'HvxMem', 'HvxStructModel', 'HvxExt')]
    pairs += [('proof/coq/UnpoolSpec/%s.v' % n, 'coq/UnpoolSpec/%s.v' % n) for n in ('UnpoolSpec', 'UnTac', 'UnpoolLemmas', 'UnpoolX86Lemmas', 'UnpoolHvxLemmas')]
    pairs += [('proof/coq/VektoSpec/Observation.v', 'coq/VektoSpec/Observation.v')]
    pairs += [('proof/coq/models/UnX86Model/Model.v', 'coq/models/UnX86Model/Model.v')]
    for src, dst in pairs:
        (run_dir / dst).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(PKG / src, run_dir / dst)


def _generate_proofs(context):
    run_dir = context['run_dir']
    gen = PROOF / 'gen'
    env = gen_env(run_dir)
    for key, u in UNITS.items():
        out = run_dir / 'qcp' / key
        if u['kind'] == 'equiv':
            run([sys.executable, gen / 'equiv_proofs.py', out], env=env, log=run_dir / 'logs' / ('genproof_%s.log' % key), record=context['commands'])
            continue
        pre = 'x86' if key == 'x86' else 'hvx'
        cmds = [[sys.executable, gen / (pre + '_auto.py'), out], [sys.executable, gen / (pre + '_manual.py'), out]]
        for cmd in cmds:
            run(cmd, env=env, log=run_dir / 'logs' / ('genproof_%s_%s.log' % (key, Path(str(cmd[1])).stem)), record=context['commands'])
        for kind in ('auto', 'manual'):
            shutil.copy(out / ('kernel_proof_%s_gen.v' % kind), out / ('kernel_proof_%s.v' % kind))


def gate_coq(context):
    run_dir = context['run_dir']
    _copy_libs(run_dir)
    d = run_dir / 'coq'
    n = 0
    n += compile_files(context, [d / 'lib/x86/X86Base.v', d / 'lib/rvv/RvvModel.v', d / 'UnpoolSpec/UnpoolSpec.v', d / 'VektoSpec/Observation.v',
                                 d / 'models/UnX86Model/Model.v', d / 'lib/hvx/HvxModel.v', d / 'lib/hvx/HvxStructModel.v'], 'libraries 1')
    n += compile_files(context, [d / 'lib/x86/X86Lib.v', d / 'UnpoolSpec/UnTac.v', d / 'UnpoolSpec/UnpoolLemmas.v', d / 'lib/hvx/HvxViews.v', d / 'lib/hvx/HvxMem.v'], 'libraries 2')
    n += compile_files(context, [d / 'lib/x86/X86Range.v', d / 'UnpoolSpec/UnpoolX86Lemmas.v', d / 'lib/hvx/HvxExt.v'], 'libraries 3')
    n += compile_files(context, [d / 'UnpoolSpec/UnpoolHvxLemmas.v'], 'libraries 4')
    n += compile_files(context, [d / 'strat' / ('%s_strategy_goal.v' % s) for s in STRATS], 'strategy goals')
    n += compile_files(context, [d / 'strat' / ('%s_strategy_proof.v' % s) for s in STRATS], 'strategy proofs')
    _generate_proofs(context)
    q = run_dir / 'qcp'
    n += compile_files(context, [q / k / (u['stem'] + '_goal.v') for k, u in UNITS.items()], 'unit goals')
    n += compile_files(context, [q / k / ('%s_proof_%s.v' % (u['stem'], kind)) for k, u in UNITS.items() for kind in ('auto', 'manual')], 'proofs')
    for k, u in UNITS.items():       # generated proofs contain no Admitted / admit / Axiom
        for kind in ('auto', 'manual'):
            text = (q / k / ('%s_proof_%s.v' % (u['stem'], kind))).read_text()
            require(not re.search(r'\b(?:Admitted|admit|Axiom|Parameter)\b', text), 'unfinished proof in %s %s' % (k, kind))
    return {'files_compiled': n, 'jobs': context['jobs']}


# ------------------------------------------------------------------------------------------------ final check + assumptions

def read_allowlist(path):
    names = {}
    for line in Path(path).read_text().splitlines():
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        name, _, why = line.partition('#')
        names[name.split()[0]] = why.strip()
    return names


def axiom_names(output):
    if 'Closed under the global context' in output:
        return set()
    header = re.search(r'(?m)^Axioms:', output)
    require(header is not None, 'unrecognised Print Assumptions output: ' + output[:300])
    names = set(re.findall(r'(?m)^(\S+)\s*:', output[header.end():]))
    require(names, 'Axioms block without names: ' + output[:300])
    require('Section Variables' not in output and 'Opaque' not in output, 'unexpected assumption kind in Print Assumptions output')
    return names


FORBIDDEN_AXIOMS = ('addr_of_arrow_field_inv',)


def obligations(run_dir, key):
    u = UNITS[key]
    names = re.findall(r'(?m)^Axiom (proof_of_\w+) :', (run_dir / 'qcp' / key / (u['stem'] + '_goal.v')).read_text())
    if u['kind'] == 'kernel':
        for s in STRATS:
            names += re.findall(r'(?m)^\s*Axiom (\w+_correctness) :', (run_dir / 'coq/strat' / ('%s_strategy_goal.v' % s)).read_text())
    require(names, 'no obligations in ' + key)
    return names


def gate_final_check(context):
    """Module VC_Correctness : VC_Correct (every unit; the strategy proofs are included for the kernel units) compiles."""
    run_dir = context['run_dir']
    files = [run_dir / 'qcp' / k / (u['stem'] + '_goal_check.v') for k, u in UNITS.items()]
    for f in files:
        require(f.is_file(), 'missing ' + f.name)
        text = f.read_text()
        require('Module VC_Correctness : VC_Correct' in text, 'goal check without VC_Correct module: ' + f.name)
        require(('strategy_proof' in text) == (f.parent.name in ('x86', 'hvx')), 'strategy proofs missing / unexpected in ' + f.name)
    compile_files(context, files, 'final module-type check')
    context['obligations'] = {k: obligations(run_dir, k) for k in UNITS}
    return {'units': len(files), 'obligations': {k: len(v) for k, v in context['obligations'].items()}}


def gate_print_assumptions(context):
    run_dir = context['run_dir']
    allowed = read_allowlist(PROOF / 'assumptions-allowlist.txt')
    final = run_dir / 'final'
    final.mkdir(exist_ok=True)
    files = []
    for k, u in UNITS.items():
        lines = ['From %s Require Import %s_goal_check.' % (u['logic'], u['stem'])]
        for i, name in enumerate(context['obligations'][k]):
            lines.append('Redirect "pa_%s_%d" Print Assumptions VC_Correctness.%s.' % (k, i, name))
        f = final / ('PA_%s.v' % k)
        f.write_text('\n'.join(lines) + '\n')
        files.append(f)
    compile_files(context, files, 'Print Assumptions')
    seen = {}
    total = 0
    for k in UNITS:
        for i, name in enumerate(context['obligations'][k]):
            path = final / ('pa_%s_%d.out' % (k, i))
            require(path.is_file(), 'missing Print Assumptions output for %s.%s' % (k, name))
            total += 1
            for ax in axiom_names(path.read_text()):
                require(not any(bad in ax for bad in FORBIDDEN_AXIOMS), 'FORBIDDEN axiom %s in %s.%s' % (ax, k, name))
                seen.setdefault(ax, []).append(k + '.' + name)
    unknown = sorted(set(seen) - set(allowed))
    require(not unknown, 'axioms outside the allowlist: ' + ', '.join(unknown))
    return {'obligations': total, 'axioms_used': {a: len(v) for a, v in sorted(seen.items())}}


# ------------------------------------------------------------------------------------------------ call closure

def gate_call_closure(context):
    """Every function reachable from a kernel entry is either defined in its unit with verification conditions (a proved body) or
    declared in the unit with a contract text-identical to the one of the pinned shared contract library."""
    run_dir = context['run_dir']
    out = {}
    lib_text = {}
    for key, rel, flags in (('x86', 'x86/x86_contracts.h', X86_FLAGS), ('hvx', 'hvx/hvx_contracts.h', HVX_FLAGS)):
        cmd = ['gcc', '-E', '-P', '-CC', '-nostdinc'] + ['-D' + f for f in flags] + [PKG / 'contracts/lib' / rel]
        rc, text = run(cmd, check=True, record=context['commands'])
        lib_text[key] = text
        require((run_dir / 'units' / key / Path(rel).name).read_text() == text, 'unit header differs from the preprocessed library header: ' + key)
    for key, u in UNITS.items():
        if u['kind'] != 'kernel':
            continue
        unit_text = (run_dir / 'units' / key / 'kernel.c').read_text()
        header = lib_text[key]
        defs, lib_decls = function_defs(unit_text), function_decls(header)
        lib_defs = function_defs(header)
        goal = (run_dir / 'qcp' / key / 'kernel_goal.v').read_text()
        proved = set(re.findall(r'(?m)^Definition (\w+?)_(?:safety|return|entail|partial_solve)_wit_\d+', goal))
        todo, seen, intrinsics = [u['entry']], set(), set()
        while todo:
            name = todo.pop()
            if name in seen:
                continue
            seen.add(name)
            require(name in defs, 'called function without body in the unit: %s (%s)' % (name, key))
            require(name in proved, 'function body without verification conditions: %s (%s)' % (name, key))
            for callee in callees_of(defs[name][1]):
                if callee in defs:
                    todo.append(callee)
                else:
                    require(callee in lib_decls or callee in lib_defs, 'callee neither defined in the unit nor in the contract library: %s (%s)' % (callee, key))
                    intrinsics.add(callee)
        out[key] = {'proved_functions': sorted(seen), 'library_callees': sorted(intrinsics)}
    for key, u in UNITS.items():
        if u['kind'] == 'equiv':
            text = (run_dir / 'units' / key / 'equiv.c').read_text()
            require(set(function_defs(text)) == {'equivalent'}, 'equivalence unit defines other functions')
            require(callees_of(function_defs(text)['equivalent'][1]) == {KERNEL_X86, KERNEL_HVX}, 'equivalent calls other functions')
            out[key] = {'callees': [KERNEL_X86, KERNEL_HVX], 'bodies': 'proved in the kernel units of this package (contracts identical)'}
    return out
