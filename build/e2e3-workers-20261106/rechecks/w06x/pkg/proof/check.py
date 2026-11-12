#!/usr/bin/env python3
"""The only final entry of the x8-lut v2 package.

  python3 proof/check.py --jobs 32 --run-dir <empty directory>

Everything is rebuilt in the run directory (no .vo from elsewhere). Gates, in order:
identity of impl/ and the contract library; deterministic lowering (rvv_ptr_lower) regenerated and compared
byte-for-byte with proof/lowered/; kernel units assembled from the lowered text by inserting proof comments
only (C token streams compared); QCP regenerates every goal and it must equal proof/lowered/; Coq compiles
every module; Print Assumptions of every proof obligation is checked against proof/assumptions-allowlist.txt.
"""
from pathlib import Path
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
import re
import resource
import shutil
import subprocess
import sys
import threading
import time

PROOF = Path(__file__).resolve().parent
PKG = PROOF.parent
VLENS = (128, 256, 512)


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

LEXER = re.compile(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_]\w*|[0-9][A-Za-z0-9_.]*|>>=|<<=|\.\.\.|->|\+\+|--|<<|>>|<=|>=|==|!=|&&|\|\||\+=|-=|\*=|/=|%=|&=|\|=|\^=|[^\s]', re.S)
FORBIDDEN = re.compile(r'\b(?:Admitted|admit)\b|(?:^|\.)[ \t\r\n]*(?:Local[ \t]+|Global[ \t]+)?(?:Axioms?|Parameters?|Conjecture|Hypothesis|Hypotheses|Variables?)\b')


def sha_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def c_tokens(text):
    return [m.group() for m in LEXER.finditer(text) if not m.group().startswith(('/*', '//'))]


def unlimited_stack():
    resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))


class Run:
    def __init__(self, run, jobs):
        self.run, self.jobs = run, jobs
        self.config = json.loads(Path(os.environ['QCP_COQ_FLAGS']).read_text())
        self.records = []
        self.lock = threading.Lock()
        self.status = {'passed': False, 'run_directory': str(run), 'package': str(PKG), 'parallel_jobs': jobs,
                       'gates': {}, 'records': self.records}

    def save(self):
        with self.lock:
            (self.run / 'status.json').write_text(json.dumps(self.status, indent=2) + '\n')

    def execute(self, command, label, timeout=900, cwd=None, env=None, stack_unlimited=False):
        command = [str(c) for c in command]
        started = time.monotonic()
        log = self.run / 'logs' / (label + '.log')
        log.parent.mkdir(parents=True, exist_ok=True)
        with log.open('w') as out:
            result = subprocess.run(command, cwd=cwd or self.run, stdout=out, stderr=out, timeout=timeout, env=env,
                                    preexec_fn=unlimited_stack if stack_unlimited else None)
        self.records.append({'label': label, 'command': command, 'exit_code': result.returncode,
                             'seconds': round(time.monotonic() - started, 1), 'log_sha256': sha_file(log)})
        self.save()
        print(label, result.returncode, flush=True)
        if result.returncode:
            raise RuntimeError(label + ' failed:\n' + log.read_text()[-3000:])
        return log

    def coqc(self, files, label, dirs, timeout=1800):
        flags = list(self.config['flags'][2:])
        for ns, d in dirs.items():
            flags += ['-Q', str(d), ns]
        for f in files:
            job = self.run / 'jobs' / (label + '-' + Path(f).stem)
            job.mkdir(parents=True, exist_ok=True)
            self.execute(['coqc', *flags, f], label + '-' + Path(f).stem, timeout, cwd=job)

    def coqc_parallel(self, files, label, dirs, timeout=7200, memory=32 << 30):
        """Independent coqc jobs (no dependencies among them), --jobs at a time, unlimited stack and an address-space cap each."""
        flags = list(self.config['flags'][2:])
        for ns, d in dirs.items():
            flags += ['-Q', str(d), ns]

        def one(f):
            job = self.run / 'jobs' / (label + '-' + Path(f).stem)
            job.mkdir(parents=True, exist_ok=True)
            self.execute(['prlimit', '--as=%d' % memory, 'coqc', *flags, f], label + '-' + Path(f).stem, timeout, cwd=job,
                         stack_unlimited=True)
        with cf.ThreadPoolExecutor(max_workers=max(1, self.jobs)) as pool:
            for fut in [pool.submit(one, f) for f in files]:
                fut.result()


def tool_dir():
    for p in PKG.parents:
        if (p / 'tools/rvv_ptr_lower/rvv_ptr_lower.py').is_file():
            return p / 'tools/rvv_ptr_lower'
    sys.exit('rvv_ptr_lower not found')


def check_identity(ledger):
    for name, info in ledger['sources'].items():
        assert sha_file(PKG / info['path']) == info['sha256'], 'Original source changed: ' + name
    for name, info in ledger['contract_libraries'].items():
        assert sha_file(PKG / info['path']) == info['sha256'], 'Contract library changed: ' + name
    for group in ('proof_files', 'lowered_files', 'difftest_files'):
        for rel, digest in ledger.get(group, {}).items():
            assert sha_file(PKG / rel) == digest, 'File changed since ledger: ' + rel
    for path in (PKG / 'proof').rglob('*.v'):
        assert not path.read_bytes().startswith(b'\xef\xbb\xbf'), str(path)


def check_forbidden(paths):
    for path in paths:
        text = re.sub(r'\(\*.*?\*\)', '', Path(path).read_text(), flags=re.S)
        assert not FORBIDDEN.search(text), 'Forbidden declaration in ' + str(path)
        assert 'Declare Module' not in text and 'Unset Universe Checking' not in text, str(path)


def lower_rvv(r, ledger):
    out = r.run / 'lowered' / 'rvv'
    out.mkdir(parents=True)
    r.execute([sys.executable, '-I', tool_dir() / 'rvv_ptr_lower.py', PKG / 'impl/x8-lut-rvv-u8v.c',
               '--out-dir', out, '--isa', 'rvv'], 'lower-rvv', 300, cwd=tool_dir().parent.parent)
    meta = json.loads((out / 'x8-lut-rvv-u8v.lowering.json').read_text())
    assert meta['tool'] == ledger['rule_tool']['version'], 'rule tool version changed: ' + meta['tool']
    assert not meta['rejections'], meta['rejections']
    for f in ('x8-lut-rvv-u8v.lowered.c', 'x8-lut-rvv-u8v.lowering.json', 'qcp_rvv_ptr_ops.h'):
        checked = PKG / 'proof/lowered/rvv' / f
        assert (out / f).read_bytes() == checked.read_bytes(), 'Lowered output drift: ' + f
    r.status['gates']['lowering_regenerated'] = True


AVX_FILES = ('x8-lut-avx2-u128.normalized.c', 'x8-lut-avx2-u128.lowering.json', 'x8-lut-avx2-u128.normalization.json',
             'qcp_x86_ptr_ops.h')


def lower_avx(r, ledger):
    out = r.run / 'lowered' / 'avx2'
    out.mkdir(parents=True)
    r.execute([sys.executable, '-I', tool_dir() / 'rvv_ptr_lower.py', PKG / 'impl/x8-lut-avx2-u128.c',
               '--out-dir', out, '--isa', 'x86'], 'lower-avx2', 300, cwd=tool_dir().parent.parent)
    meta = json.loads((out / 'x8-lut-avx2-u128.lowering.json').read_text())
    assert meta['tool'] == ledger['rule_tool']['version'], 'rule tool version changed: ' + meta['tool']
    assert not meta['rejections'], meta['rejections']
    assert sha_file(tool_dir() / 'rvv_ptr_lower.py') == ledger['rule_tool']['sha256'], 'rule tool file changed'
    for f in AVX_FILES:
        checked = PKG / 'proof/lowered/avx2' / f
        assert (out / f).read_bytes() == checked.read_bytes(), 'Lowered output drift: ' + f
    r.status['gates']['avx2_lowering_regenerated'] = True


def public_contract(bridge_text, name):
    m = re.search(r'void\s+' + name + r'\s*\([^)]*\)\s*(/\*@.*?\*/)\s*;', bridge_text, re.S)
    assert m, 'public contract of ' + name
    return m.group(1)


def assemble_rvv(vlen, bridge_text=None):
    """Lowered kernel text + proof comments only. Returns the unit text; asserts C tokens are unchanged."""
    lowered = (PKG / 'proof/lowered/rvv/x8-lut-rvv-u8v.lowered.c').read_text()
    name = 'xnn_x8_lut_ukernel__rvv_u8v'
    at = lowered.index('void ' + name)
    prefix, body = lowered[:at], lowered[at:]
    for line in re.sub(r'/\*.*?\*/|//[^\n]*', '', prefix, flags=re.S).splitlines():
        assert not line.strip() or line.strip().startswith('#include'), 'Dropped prefix has code: ' + line
    public = public_contract(bridge_text if bridge_text is not None else (PKG / 'proof/bridge/bridge.c').read_text(), name)
    annotated = body
    for patch in json.loads((PKG / 'proof/rvv_annotations.json').read_text()):
        text = public if patch['text'] is None else patch['text']
        assert re.fullmatch(r'/\*@(?:(?!\*/).)*\*/', text, re.S), 'only proof comments may be inserted'
        if patch['text'] is not None:
            assert re.fullmatch(r'/\*@ Inv\b(?:(?!\*/).)*\*/', text, re.S), 'only Inv comments in annotations'
        if 'after' in patch:
            assert annotated.count(patch['after']) == 1, patch['after']
            i = annotated.index(patch['after']) + len(patch['after'])
            annotated = annotated[:i] + '\n' + text + '\n' + annotated[i:]
        else:
            assert annotated.count(patch['before']) == 1, patch['before']
            annotated = annotated.replace(patch['before'], text + '\n' + patch['before'], 1)
    assert c_tokens(annotated) == c_tokens(body), 'C tokens changed by annotation'
    frontend = (PKG / 'contracts/rvv.h').read_text().replace('@VLENB@', str(vlen))
    return frontend + '\n' + annotated


def assemble_avx(bridge_text=None):
    """Normalized AVX2 kernel + proof comments (Inv/Assert) only; the C token stream must be unchanged."""
    lowered = (PKG / 'proof/lowered/avx2/x8-lut-avx2-u128.normalized.c').read_text()
    name = 'xnn_x8_lut_ukernel__avx2_u128'
    at = lowered.index('void ' + name)
    prefix, body = lowered[:at], lowered[at:]
    for line in re.sub(r'/\*.*?\*/|//[^\n]*', '', prefix, flags=re.S).splitlines():
        assert not line.strip() or line.strip().startswith('#include'), 'Dropped prefix has code: ' + line
    public = public_contract(bridge_text if bridge_text is not None else (PKG / 'proof/bridge/bridge.c').read_text(), name)
    annotated = body
    for patch in json.loads((PKG / 'proof/avx_annotations.json').read_text()):
        text = public if patch['text'] is None else patch['text']
        assert re.fullmatch(r'/\*@(?:(?!\*/).)*\*/', text, re.S), 'only proof comments may be inserted'
        if patch['text'] is not None:
            assert re.fullmatch(r'/\*@ (?:Inv|Assert)\b(?:(?!\*/).)*\*/', text, re.S), 'only Inv/Assert comments in annotations'
        if 'after' in patch:
            assert annotated.count(patch['after']) == 1, patch['after']
            i = annotated.index(patch['after']) + len(patch['after'])
            annotated = annotated[:i] + '\n' + text + '\n' + annotated[i:]
        else:
            assert annotated.count(patch['before']) == 1, patch['before']
            annotated = annotated.replace(patch['before'], text + '\n' + patch['before'], 1)
    assert c_tokens(annotated) == c_tokens(body), 'C tokens changed by annotation'
    return ((PKG / 'contracts/avx.h').read_text() + '\n' + (PKG / 'proof/bridge/avx_prelude.h').read_text() + '\n' + annotated)


def call_closure_avx(expanded):
    """Every function called by the preprocessed AVX2 kernel must be declared with a contract in contracts/avx.h."""
    library = (PKG / 'contracts/avx.h').read_text()
    declared = set(re.findall(r'\b(\w+)\s*\([^;{]*\)\s*/\*@', library)) - {'qcp_assert'}
    at = expanded.index('void xnn_x8_lut_ukernel__avx2_u128')
    body = re.sub(r'/\*.*?\*/', '', expanded[at:], flags=re.S)
    body = body[body.index('{'):]
    called = set(re.findall(r'\b([A-Za-z_]\w*)\s*\(', body)) - {'while', 'if', 'for', 'sizeof', 'assert', 'qcp_assert'}
    assert called, 'no calls found: call-closure parsing broke'
    missing = sorted(c for c in called if c not in declared)
    assert not missing, 'callee without contract in contracts/avx.h: %s (library has %s)' % (missing, sorted(declared))
    return sorted(called)


def obligations(goal_texts, root_goal):
    """Axiom names of the root VC_Correct, expanding included Module Types from goal_texts."""
    table = {}
    for text in goal_texts:
        for m in re.finditer(r'Module Type (\w+)\.(.*?)End \1\.', text, re.S):
            table[m.group(1)] = (re.findall(r'(?m)^\s*Axiom\s+(\w+)\s*:', m.group(2)),
                                 re.findall(r'(?m)^\s*Include\s+(\w+)\s*\.', m.group(2)))

    def fields(name):
        axioms, includes = table[name]
        out = list(axioms)
        for inc in includes:
            out += fields(inc)
        return out
    return fields('VC_Correct') if root_goal is None else fields(root_goal)


def read_allowlist(path):
    names = {}
    for line in Path(path).read_text().splitlines():
        line = line.strip()
        if line and not line.startswith('#'):
            name, _, why = line.partition('#')
            names[name.split()[0]] = why.strip()
    return names


def axiom_names(output):
    if 'Closed under the global context' in output:
        return set()
    header = re.search(r'(?m)^Axioms:', output)
    assert header, 'Unrecognised Print Assumptions output: ' + output[:300]
    names = set(re.findall(r'(?m)^(\S+)\s*:', output[header.end():]))
    assert names and 'Section Variables' not in output and 'Opaque' not in output, output[:300]
    return names


def call_closure_rvv(unit, vlen):
    """Every function called by the kernel must be an intrinsic with a contract in the shared contract library."""
    library = (PKG / 'contracts/rvv.h').read_text()
    declared = set(re.findall(r'\b(\w+)\s*\([^;{]*\)\s*/\*@', library)) - {'qcp_assert'}
    at = unit.index('void xnn_x8_lut_ukernel__rvv_u8v')
    body = re.sub(r'/\*.*?\*/', '', unit[at:], flags=re.S)
    body = body[body.index('{'):]
    called = set(re.findall(r'\b([A-Za-z_]\w*)\s*\(', body)) - {'while', 'if', 'for', 'sizeof', 'assert', 'qcp_assert'}
    assert called, 'no calls found: call-closure parsing broke'
    missing = sorted(c for c in called if c not in declared)
    assert not missing, 'callee without contract in contracts/rvv.h: %s (library has %s)' % (missing, sorted(declared))


def build_rvv(r, vlen, shared_goal_text):
    d = r.run / ('rvv%d' % vlen)
    d.mkdir()
    unit = assemble_rvv(vlen)
    call_closure_rvv(unit, vlen)
    (d / 'rvv_kernel.c').write_text(unit)
    r.execute(['gcc', '-E', '-P', '-CC', '-nostdinc', d / 'rvv_kernel.c', '-o', d / 'rvv_kernel_exp.c'], 'rvv%d-cpp' % vlen)
    gen = d / 'generated'
    gen.mkdir()
    r.execute(['qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info',
               '--input-file=' + str(d / 'rvv_kernel_exp.c'), '--coq-output-dir=' + str(gen),
               '--coq-logic-path=LutRvv%d' % vlen, '-slp', str(PKG / 'proof/c/LutStrat'), 'LutStrat'],
              'rvv%d-qcp' % vlen, 900, cwd=d)
    goal = gen / 'rvv_kernel_exp_goal.v'
    checked = PKG / 'proof/lowered/rvv' / ('vlen%d' % vlen) / goal.name
    assert goal.read_bytes() == checked.read_bytes(), 'QCP goal drift: ' + str(goal)
    cd = r.run / 'coq' / ('LutRvv%d' % vlen)
    cd.mkdir(parents=True)
    shutil.copyfile(goal, cd / goal.name)
    (cd / 'Model.v').write_text((PKG / 'contracts/rvv_model.v.in').read_text().replace('@VLENB@', str(vlen)))
    (cd / 'kernel_proof.v').write_text((PKG / 'proof/coq/rvv/kernel_proof.v.in').read_text().replace('@VLENB@', str(vlen)))
    obl = obligations([shared_goal_text, goal.read_text()], None)
    assert obl, 'no obligations'
    (cd / 'FinalCheck.v').write_text(
        'From LutRvv%d Require Import kernel_proof.\n' % vlen +
        ''.join('Redirect "pa_%d" Print Assumptions kernel_proof.Checked.%s.\n' % (i, a) for i, a in enumerate(obl)))
    dirs = {'LutSpec': r.run / 'coq/LutSpec', 'LutStrat': r.run / 'coq/LutStrat', 'LutRvv%d' % vlen: cd}
    r.coqc([cd / 'Model.v', cd / goal.name, cd / 'kernel_proof.v'], 'rvv%d-coq' % vlen, dirs)
    r.coqc([cd / 'FinalCheck.v'], 'rvv%d-final' % vlen, dirs)
    allowed = read_allowlist(PROOF / 'assumptions-allowlist.txt')
    used = {}
    for i, a in enumerate(obl):
        out = r.run / 'jobs' / ('rvv%d-final-FinalCheck' % vlen) / ('pa_%d.out' % i)
        text = out.read_text() if out.is_file() else None
        assert text is not None, 'missing Print Assumptions output for ' + a
        for n in axiom_names(text):
            used.setdefault(n, []).append(a)
    unknown = sorted(n for n in used if not any(n == a or a.endswith('.' + n) for a in allowed))
    assert not unknown, 'axioms outside the allowlist: ' + ', '.join(unknown)
    return {'obligations': len(obl), 'axioms_used': {k: len(v) for k, v in sorted(used.items())}}


WITNESS_HEADER = """Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem CommonAssertion ConAssertion SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.
"""


def _binders(body):
    position = body.index('forall') + len('forall')
    out = []
    while True:
        while body[position].isspace():
            position += 1
        if body[position] != '(':
            break
        depth, begin = 0, position
        while True:
            depth += (body[position] == '(') - (body[position] == ')')
            position += 1
            if depth == 0:
                break
        out.append(body[begin + 1:position - 1])
    return out, position


def build_witness(goal_path, out_path):
    """Witness.v. The statement is generated from the QCP goal `equivalent_partial_solve_wit_1_pure` (its first
    disjunct: hypotheses = the pure Require of spec.c::equivalent; spatial = the heap atoms of the Require, the cells of
    the function's own parameters dropped), followed by proof/witness/NonEmpty.v (a concrete instance)."""
    goal = Path(goal_path).read_text()
    start = goal.index('Definition equivalent_partial_solve_wit_1_pure')
    body = goal[start:goal.index('|--', start)]
    binders, position = _binders(body)
    variables = [b.split(':', 1) for b in binders if not b.startswith('PreH')]
    pure = [b.split(':', 1)[1].strip() for b in binders if b.startswith('PreH')]
    lines = [l.strip().lstrip('*').strip() for l in body[position:].splitlines()]
    spatial = [l for l in lines if l.startswith('(') and not l.startswith('((( &(')]
    assert pure and spatial, 'witness: empty hypotheses'
    names = ' '.join('(%s: %s)' % (n.strip(), t.strip()) for n, t in variables)
    statement = ('Definition equivalent_pre_satisfiable : Prop :=\n  exists %s (s : model),\n    %s /\\\n    (%s) s.\n'
                 % (names, ' /\\ '.join(pure), ' **\n     '.join(spatial)))
    proof = (PKG / 'proof/witness/NonEmpty.v').read_text()
    text = (WITNESS_HEADER + statement + '\n' + proof +
            '\nDefinition witness_check : equivalent_pre_satisfiable := equivalent_pre_nonempty.\n'
            'Print Assumptions witness_check.\n')
    Path(out_path).write_text(text)
    return statement


def allowed_axiom(name, allowed):
    return any(name == a or a.endswith('.' + name) for a in allowed)


def build_witness_gate(r, goal_path):
    path = r.run / 'witness' / 'Witness.v'
    path.parent.mkdir(parents=True)
    statement = build_witness(goal_path, path)
    code = re.sub(r'\(\*.*?\*\)', '', (PKG / 'proof/witness/NonEmpty.v').read_text(), flags=re.S)
    assert not FORBIDDEN.search(code) and 'Declare Module' not in code, 'Forbidden declaration in witness proof'
    r.coqc([path], 'witness', {})
    text = (r.run / 'logs' / 'witness-Witness.log').read_text()
    names = axiom_names(text[text.index('Axioms:'):] if 'Axioms:' in text else text)
    allowed = read_allowlist(PROOF / 'assumptions-allowlist.txt')
    unknown = sorted(n for n in names if not allowed_axiom(n, allowed))
    assert not unknown, 'Witness uses axioms outside the allowlist: ' + ', '.join(unknown)
    (r.run / 'witness' / 'statement.v').write_text(statement)
    return sorted(names)


def build_avx_strategies(r):
    """AVX2 array-split strategies (+ mod1): regenerate goals, compare with proof/lowered/AvxStrat, compile."""
    lowered = PKG / 'proof/lowered'
    sg = r.run / 'coq/AvxStrat'
    sg.mkdir(parents=True)
    sc = Path(shutil.which('qcp')).resolve().parent / 'StrategyCheck'
    stems = sorted(s.stem for s in (PKG / 'proof/c/AvxStrat').glob('*.strategies'))
    goals = []
    for stem in stems:
        g = r.run / ('strategy-avx-' + stem)
        g.mkdir()
        r.execute([sc, '--arch=64', '--endian=little', '--no-exec-info',
                   '--input-file=' + str(PKG / 'proof/c/AvxStrat' / (stem + '.strategies')),
                   '--coq-output-dir=' + str(g), '--coq-logic-path=AvxStrat'], 'avx-' + stem + '-strategy')
        fresh = g / (stem + '_strategy_goal.v')
        checked = lowered / 'AvxStrat' / fresh.name
        assert fresh.read_bytes() == checked.read_bytes(), 'Strategy goal drift: ' + str(fresh)
        shutil.copyfile(fresh, sg / fresh.name)
        shutil.copyfile(PKG / 'proof/coq/AvxStrat' / (stem + '_strategy_proof.v'), sg / (stem + '_strategy_proof.v'))
        goals.append(fresh.read_text())
    r.status['gates']['avx_strategy_goals_match_lowered'] = True
    r.coqc([sg / (s + '_strategy_goal.v') for s in stems] + [sg / (s + '_strategy_proof.v') for s in stems],
           'avx-strategy', {'LutSpec': r.run / 'coq/LutSpec', 'AvxStrat': sg})
    return goals


def build_equivalent(r, goals):
    """spec.c::equivalent: QCP regenerates the goals from the bridge contracts; they must equal proof/lowered/equivalent;
    the Coq proof (callee contracts assumed as the specification) is compiled; Print Assumptions; witness."""
    eq = r.run / 'equivalent'
    eq.mkdir()
    lowered = PKG / 'proof/lowered'
    sg = r.run / 'coq/AvxStrat'
    # the unit: spec.c preprocessed
    shutil.copyfile(PKG / 'spec.c', eq / 'spec_src.c')
    r.execute(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I', PKG, PKG / 'spec.c', '-o', eq / 'unit_exp.c'], 'equivalent-cpp')
    gen = eq / 'generated'
    gen.mkdir()
    r.execute(['qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info',
               '--input-file=' + str(eq / 'unit_exp.c'), '--coq-output-dir=' + str(gen), '--coq-logic-path=Eq',
               '-slp', str(PKG / 'proof/c/AvxStrat'), 'AvxStrat'], 'equivalent-qcp', 900, cwd=eq)
    goal = gen / 'unit_exp_goal.v'
    checked = lowered / 'equivalent' / goal.name
    assert goal.read_bytes() == checked.read_bytes(), 'QCP goal drift: equivalent'
    r.status['gates']['equivalent_goal_matches_lowered'] = True
    cd = r.run / 'coq/Eq'
    cd.mkdir()
    shutil.copyfile(goal, cd / goal.name)
    shutil.copyfile(PKG / 'proof/coq/equivalent/equivalent_proof.v', cd / 'equivalent_proof.v')
    (r.run / 'coq/Spec').mkdir()
    shutil.copyfile(PKG / 'spec/observation.v', r.run / 'coq/Spec/Observation.v')
    obl = obligations(goals + [goal.read_text()], 'VC_Correct')
    assert obl, 'no obligations'
    (cd / 'FinalCheck.v').write_text(
        'From Eq Require Import equivalent_proof.\n' +
        ''.join('Redirect "pa_%d" Print Assumptions equivalent_proof.Checked.%s.\n' % (i, a) for i, a in enumerate(obl)))
    dirs = {'LutSpec': r.run / 'coq/LutSpec', 'AvxStrat': sg, 'Eq': cd, 'Spec': r.run / 'coq/Spec'}
    r.coqc([r.run / 'coq/Spec/Observation.v'], 'spec-observation', dirs)
    r.coqc([cd / goal.name, cd / 'equivalent_proof.v'], 'equivalent-coq', dirs)
    r.coqc([cd / 'FinalCheck.v'], 'equivalent-final', dirs)
    allowed = read_allowlist(PROOF / 'assumptions-allowlist.txt')
    used = {}
    for i, a in enumerate(obl):
        out = r.run / 'jobs' / 'equivalent-final-FinalCheck' / ('pa_%d.out' % i)
        assert out.is_file(), 'missing Print Assumptions output for ' + a
        for n in axiom_names(out.read_text()):
            used.setdefault(n, []).append(a)
    unknown = sorted(n for n in used if not allowed_axiom(n, allowed))
    assert not unknown, 'axioms outside the allowlist: ' + ', '.join(unknown)
    r.status['gates']['equivalent_print_assumptions'] = True
    witness_axioms = build_witness_gate(r, goal)
    r.status['gates']['nonemptiness_witness'] = True
    return {'obligations': len(obl), 'axioms_used': {k: len(v) for k, v in sorted(used.items())},
            'witness_axioms': witness_axioms}


AVX_LIB = ('AvxModel.v', 'AvxLists.v', 'AvxStructModel.v')
AVX_BRIDGE = ('Avx2LutCore.v', 'LutAvx.v', 'AvxChain.v', 'AvxVec.v', 'AvxRange.v', 'AvxMatch.v', 'AvxLane.v')


def avx2_qcp(r):
    """AVX2 source kernel, independent of every Coq step: lowered (tool output) + proof comments -> preprocess ->
    call closure -> QCP -> goal == proof/lowered/avx2. Started at the beginning of the run (it is the longest serial step)."""
    d = r.run / 'avx2'
    d.mkdir()
    unit = assemble_avx()
    (d / 'avx_kernel.c').write_text(unit)
    r.execute(['gcc', '-E', '-P', '-CC', '-nostdinc', d / 'avx_kernel.c', '-o', d / 'avx_kernel_exp.c'], 'avx2-cpp')
    expanded = (d / 'avx_kernel_exp.c').read_text()
    called = call_closure_avx(expanded)
    gen = d / 'generated'
    gen.mkdir()
    r.execute(['qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info',
               '--input-file=' + str(d / 'avx_kernel_exp.c'), '--coq-output-dir=' + str(gen),
               '--coq-logic-path=AvxU', '-slp', str(PKG / 'proof/c/AvxStrat'), 'AvxStrat'],
              'avx2-qcp', 7200, cwd=d, stack_unlimited=True)
    goal = gen / 'avx_kernel_exp_goal.v'
    checked = PKG / 'proof/lowered/avx2' / goal.name
    assert goal.read_bytes() == checked.read_bytes(), 'QCP goal drift: ' + str(goal)
    r.status['gates']['avx2_goal_matches_lowered'] = True
    return {'goal': goal, 'called': called}


FINAL_CHUNKS = 32


def build_avx2(r, avx_goals, pre):
    """AVX2 source kernel: Coq proofs (sharded) of the QCP goal produced by avx2_qcp."""
    goal, called = pre['goal'], pre['called']
    cd = r.run / 'coq/AvxU'
    cd.mkdir(parents=True)
    shutil.copyfile(goal, cd / goal.name)
    shards = sorted((PKG / 'proof/coq/avx2').glob('shard_*.v'))
    assert shards, 'no proof shards'
    for f in shards + [PKG / 'proof/coq/avx2/kernel_proof.v']:
        shutil.copyfile(f, cd / f.name)
    for ns, files in (('AvxL', [PKG / 'contracts' / n for n in AVX_LIB]),
                      ('AvxP', [PKG / 'proof/bridge/avx' / n for n in AVX_BRIDGE])):
        (r.run / 'coq' / ns).mkdir(parents=True, exist_ok=True)
        for f in files:
            shutil.copyfile(f, r.run / 'coq' / ns / f.name)
    obl = obligations(avx_goals + [goal.read_text()], 'VC_Correct')
    assert obl, 'no obligations'
    nchunk = min(FINAL_CHUNKS, len(obl))
    finals = []
    for k in range(nchunk):
        f = cd / ('FinalCheck_%02d.v' % k)
        f.write_text('From AvxU Require Import kernel_proof.\n' +
                     ''.join('Redirect "pa_%d" Print Assumptions kernel_proof.Checked.%s.\n' % (i, obl[i])
                             for i in range(k, len(obl), nchunk)))
        finals.append(f)
    dirs = {'LutSpec': r.run / 'coq/LutSpec', 'AvxL': r.run / 'coq/AvxL', 'AvxP': r.run / 'coq/AvxP',
            'AvxStrat': r.run / 'coq/AvxStrat', 'AvxU': cd}
    r.coqc([r.run / 'coq/AvxL' / n for n in AVX_LIB], 'avx2-lib', dirs)
    r.coqc([r.run / 'coq/AvxP' / n for n in AVX_BRIDGE], 'avx2-bridge', dirs, 3600)
    r.coqc([cd / goal.name], 'avx2-goal', dirs, 7200)
    r.coqc_parallel([cd / f.name for f in shards], 'avx2-shard', dirs, 7200)
    r.coqc([cd / 'kernel_proof.v'], 'avx2-coq', dirs, 7200)
    r.coqc_parallel(finals, 'avx2-final', dirs, 7200)
    allowed = read_allowlist(PROOF / 'assumptions-allowlist.txt')
    used = {}
    for i, a in enumerate(obl):
        out = r.run / 'jobs' / ('avx2-final-FinalCheck_%02d' % (i % nchunk)) / ('pa_%d.out' % i)
        assert out.is_file(), 'missing Print Assumptions output for ' + a
        for n in axiom_names(out.read_text()):
            used.setdefault(n, []).append(a)
    unknown = sorted(n for n in used if not allowed_axiom(n, allowed))
    assert not unknown, 'axioms outside the allowlist: ' + ', '.join(unknown)
    r.status['gates']['avx2_print_assumptions'] = True
    r.status['gates']['avx2_call_closure'] = True
    return {'obligations': len(obl), 'axioms_used': {k: len(v) for k, v in sorted(used.items())}, 'callees': called}


HVX_FILES = ('x8-lut-hvx-vlut32-u128.lowered.c', 'x8-lut-hvx-vlut32-u128.lowering.json', 'qcp_hvx_ptr_ops.h')


def lower_hvx(r, ledger):
    out = r.run / 'lowered' / 'hvx'
    out.mkdir(parents=True)
    r.execute([sys.executable, '-I', tool_dir() / 'rvv_ptr_lower.py', PKG / 'impl/x8-lut-hvx-vlut32-u128.c',
               '--out-dir', out, '--isa', 'hvx'], 'lower-hvx', 300, cwd=tool_dir().parent.parent)
    meta = json.loads((out / 'x8-lut-hvx-vlut32-u128.lowering.json').read_text())
    assert meta['tool'] == ledger['rule_tool']['version'], 'rule tool version changed: ' + meta['tool']
    assert not meta['rejections'], meta['rejections']
    for f in HVX_FILES:
        checked = PKG / 'proof/lowered/hvx' / f
        assert (out / f).read_bytes() == checked.read_bytes(), 'Lowered output drift: ' + f
    r.status['gates']['hvx_lowering_regenerated'] = True


def assemble_hvx(bridge_text=None):
    """Lowered HVX kernel + proof comments (Inv/Assert) only; the C token stream must be unchanged."""
    lowered = (PKG / 'proof/lowered/hvx/x8-lut-hvx-vlut32-u128.lowered.c').read_text()
    name = 'xnn_x8_lut_ukernel__hvx_vlut32_u128'
    at = lowered.index('void ' + name)
    prefix, body = lowered[:at], lowered[at:]
    for line in re.sub(r'/\*.*?\*/|//[^\n]*', '', prefix, flags=re.S).splitlines():
        assert not line.strip() or line.strip().startswith('#include'), 'Dropped prefix has code: ' + line
    public = public_contract(bridge_text if bridge_text is not None else (PKG / 'proof/bridge/bridge.c').read_text(), name)
    annotated = body
    for patch in json.loads((PKG / 'proof/hvx_annotations.json').read_text()):
        text = public if patch['text'] is None else patch['text']
        assert re.fullmatch(r'/\*@(?:(?!\*/).)*\*/', text, re.S), 'only proof comments may be inserted'
        if patch['text'] is not None:
            assert re.fullmatch(r'/\*@ (?:Inv|Assert)\b(?:(?!\*/).)*\*/', text, re.S), 'only Inv/Assert comments in annotations'
        if 'after' in patch:
            assert annotated.count(patch['after']) == 1, patch['after']
            i = annotated.index(patch['after']) + len(patch['after'])
            annotated = annotated[:i] + '\n' + text + '\n' + annotated[i:]
        else:
            assert annotated.count(patch['before']) == 1, patch['before']
            annotated = annotated.replace(patch['before'], text + '\n' + patch['before'], 1)
    assert c_tokens(annotated) == c_tokens(body), 'C tokens changed by annotation'
    return (PKG / 'contracts/hvx.h').read_text() + '\n' + annotated


def call_closure_hvx(unit):
    """Every function called by the HVX kernel must be a pointer-form intrinsic with a contract in contracts/hvx.h."""
    library = (PKG / 'contracts/hvx.h').read_text()
    declared = set(re.findall(r'\b(\w+)\s*\([^;{]*\)\s*/\*@', library)) - {'qcp_assert'}
    at = unit.index('void xnn_x8_lut_ukernel__hvx_vlut32_u128')
    body = re.sub(r'/\*.*?\*/', '', unit[at:], flags=re.S)
    body = body[body.index('{'):]
    called = set(re.findall(r'\b([A-Za-z_]\w*)\s*\(', body)) - {'while', 'if', 'for', 'sizeof', 'assert', 'qcp_assert',
                                                                 '__attribute__', 'aligned', 'XNN_UNLIKELY'}
    assert called, 'no calls found: call-closure parsing broke'
    missing = sorted(c for c in called if c not in declared)
    assert not missing, 'callee without contract in contracts/hvx.h: %s (library has %s)' % (missing, sorted(declared))
    return sorted(called)


def build_hvx_strategies(r):
    """HVX array strategies (+ mod1): regenerate goals, compare with proof/lowered/HvxStrat, compile."""
    lowered = PKG / 'proof/lowered'
    sg = r.run / 'coq/HvxStrat'
    sg.mkdir(parents=True)
    sc = Path(shutil.which('qcp')).resolve().parent / 'StrategyCheck'
    stems = sorted(s.stem for s in (PKG / 'proof/c/HvxStrat').glob('*.strategies'))
    goals = []
    for stem in stems:
        g = r.run / ('strategy-hvx-' + stem)
        g.mkdir()
        r.execute([sc, '--arch=64', '--endian=little', '--no-exec-info',
                   '--input-file=' + str(PKG / 'proof/c/HvxStrat' / (stem + '.strategies')),
                   '--coq-output-dir=' + str(g), '--coq-logic-path=HvxStrat'], 'hvx-' + stem + '-strategy')
        fresh = g / (stem + '_strategy_goal.v')
        checked = lowered / 'HvxStrat' / fresh.name
        assert fresh.read_bytes() == checked.read_bytes(), 'Strategy goal drift: ' + str(fresh)
        shutil.copyfile(fresh, sg / fresh.name)
        shutil.copyfile(PKG / 'proof/coq/HvxStrat' / (stem + '_strategy_proof.v'), sg / (stem + '_strategy_proof.v'))
        goals.append(fresh.read_text())
    r.status['gates']['hvx_strategy_goals_match_lowered'] = True
    r.coqc([sg / (s + '_strategy_goal.v') for s in stems] + [sg / (s + '_strategy_proof.v') for s in stems],
           'hvx-strategy', {'LutSpec': r.run / 'coq/LutSpec', 'HvxStrat': sg})
    return goals


def build_hvx(r, hvx_goals):
    """HVX target kernel: lowered (tool output) + proof comments -> QCP -> goal == proof/lowered/hvx -> Coq proofs."""
    d = r.run / 'hvx'
    d.mkdir()
    unit = assemble_hvx()
    (d / 'hvx_kernel.c').write_text(unit)
    r.execute(['gcc', '-E', '-P', '-CC', '-nostdinc', d / 'hvx_kernel.c', '-o', d / 'hvx_kernel_exp.c'], 'hvx-cpp')
    called = call_closure_hvx((d / 'hvx_kernel_exp.c').read_text())
    gen = d / 'generated'
    gen.mkdir()
    r.execute(['qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info',
               '--input-file=' + str(d / 'hvx_kernel_exp.c'), '--coq-output-dir=' + str(gen),
               '--coq-logic-path=HvxU', '-slp', str(PKG / 'proof/c/HvxStrat'), 'HvxStrat'],
              'hvx-qcp', 7200, cwd=d, stack_unlimited=True)
    goal = gen / 'hvx_kernel_exp_goal.v'
    checked = PKG / 'proof/lowered/hvx' / goal.name
    assert goal.read_bytes() == checked.read_bytes(), 'QCP goal drift: ' + str(goal)
    r.status['gates']['hvx_goal_matches_lowered'] = True
    cd = r.run / 'coq/HvxU'
    cd.mkdir(parents=True)
    shutil.copyfile(goal, cd / goal.name)
    shutil.copyfile(PKG / 'proof/coq/hvx/kernel_proof.v', cd / 'kernel_proof.v')
    for ns, files in (('HvxL', [PKG / 'contracts/HvxModel.v', PKG / 'contracts/HvxStructModel.v']),
                      ('HvxP', [PKG / 'proof/bridge/hvx' / n for n in ('HvxLutCore.v', 'HvxLoop.v')])):
        (r.run / 'coq' / ns).mkdir(parents=True, exist_ok=True)
        for f in files:
            shutil.copyfile(f, r.run / 'coq' / ns / f.name)
    obl = obligations(hvx_goals + [goal.read_text()], 'VC_Correct')
    assert obl, 'no obligations'
    (cd / 'FinalCheck.v').write_text(
        'From HvxU Require Import kernel_proof.\n' +
        ''.join('Redirect "pa_%d" Print Assumptions kernel_proof.Checked.%s.\n' % (i, a) for i, a in enumerate(obl)))
    dirs = {'LutSpec': r.run / 'coq/LutSpec', 'HvxL': r.run / 'coq/HvxL', 'HvxP': r.run / 'coq/HvxP',
            'HvxStrat': r.run / 'coq/HvxStrat', 'HvxU': cd}
    r.coqc([r.run / 'coq/HvxL' / n for n in ('HvxModel.v', 'HvxStructModel.v')], 'hvx-lib', dirs)
    r.coqc([r.run / 'coq/HvxP' / n for n in ('HvxLutCore.v', 'HvxLoop.v')], 'hvx-bridge', dirs, 3600)
    r.coqc([cd / goal.name, cd / 'kernel_proof.v'], 'hvx-coq', dirs, 7200)
    r.coqc([cd / 'FinalCheck.v'], 'hvx-final', dirs)
    allowed = read_allowlist(PROOF / 'assumptions-allowlist.txt')
    used = {}
    for i, a in enumerate(obl):
        out = r.run / 'jobs' / 'hvx-final-FinalCheck' / ('pa_%d.out' % i)
        assert out.is_file(), 'missing Print Assumptions output for ' + a
        for n in axiom_names(out.read_text()):
            used.setdefault(n, []).append(a)
    unknown = sorted(n for n in used if not allowed_axiom(n, allowed))
    assert not unknown, 'axioms outside the allowlist: ' + ', '.join(unknown)
    r.status['gates']['hvx_print_assumptions'] = True
    r.status['gates']['hvx_call_closure'] = True
    return {'obligations': len(obl), 'axioms_used': {k: len(v) for k, v in sorted(used.items())}, 'callees': called}


KERNELS = {'avx2': 'xnn_x8_lut_ukernel__avx2_u128', 'rvv': 'xnn_x8_lut_ukernel__rvv_u8v',
           'hvx': 'xnn_x8_lut_ukernel__hvx_vlut32_u128'}
IMPLS = {'avx2': 'impl/x8-lut-avx2-u128.c', 'rvv': 'impl/x8-lut-rvv-u8v.c', 'hvx': 'impl/x8-lut-hvx-vlut32-u128.c'}


# ---------------------------------------------------------------------------------------------------------------
# rule-tool pin (every lowering, not only one)
# ---------------------------------------------------------------------------------------------------------------
def check_tool_pin(ledger):
    tool = ledger['rule_tool']
    assert sha_file(tool_dir() / 'rvv_ptr_lower.py') == tool['sha256'], 'rule tool file changed (pinned sha256 in ledger.json)'
    assert sha_file(tool_dir() / 'config.json') == tool['config_sha256'], 'rule tool config.json changed (pinned sha256 in ledger.json)'


# ---------------------------------------------------------------------------------------------------------------
# gate: the contract proved on a kernel is, character for character (whitespace aside), the contract spec.c assumes
# ---------------------------------------------------------------------------------------------------------------
def norm_ws(text):
    return ' '.join(text.split())


def norm_signature(params):
    # `restrict` is erased by the QCP frontend macro (contracts/{avx,hvx}.h: #define restrict) in the kernel units but
    # stays in the bridge text; it is the only non-whitespace normalisation, and it applies to the signature only.
    return re.sub(r' ?([*,]) ?', r'\1', norm_ws(re.sub(r'\brestrict\b', '', params)))


def extract_contract(text, name):
    """The (name, normalised signature, normalised contract comment) of the declaration/definition of `name`."""
    ms = list(re.finditer(r'void\s+' + name + r'\s*\(([^)]*)\)\s*(/\*@.*?\*/)\s*([;{])', text, re.S))
    assert len(ms) == 1, 'expected exactly one contract for %s, found %d' % (name, len(ms))
    return {'name': name, 'signature': norm_signature(ms[0].group(1)), 'contract': norm_ws(ms[0].group(2))}


def fingerprint(entry):
    return hashlib.sha256('\n'.join((entry['name'], entry['signature'], entry['contract'])).encode()).hexdigest()


def check_contract_identity(bridge_text, units, pinned):
    """units: list of (label, kernel_name, text). Each must carry exactly the bridge contract (name, signature, comment,
    whitespace-normalised), and the bridge contract must equal the fingerprint pinned in ledger.json."""
    compared = []
    for kernel_name in KERNELS.values():
        ref = extract_contract(bridge_text, kernel_name)
        assert pinned.get(kernel_name) == fingerprint(ref), 'bridge contract of %s differs from the pinned fingerprint' % kernel_name
        for label, name, text in units:
            if name != kernel_name:
                continue
            got = extract_contract(text, kernel_name)
            for field in ('name', 'signature', 'contract'):
                assert got[field] == ref[field], 'contract mismatch (%s) between bridge and %s for %s' % (field, label, kernel_name)
            compared.append(label + ':' + kernel_name)
    return compared


def preprocess(text, path_hint, workdir):
    src = Path(workdir) / path_hint
    src.write_text(text)
    out = subprocess.run(['gcc', '-E', '-P', '-CC', '-nostdinc', str(src)], capture_output=True, text=True, check=True)
    return out.stdout


def mutate_once(bridge_text, kernel_name):
    m = re.search(r'void\s+' + kernel_name + r'\s*\([^)]*\)\s*/\*@.*?\*/', bridge_text, re.S)
    seg = m.group(0)
    i = seg.index('0 < batch')
    mutated = seg[:i] + '1' + seg[i + 1:]
    return bridge_text[:m.start()] + mutated + bridge_text[m.end():]


def contract_gates(r, ledger):
    """Compare the contract inside the units given to QCP (kernels, spec) with the bridge; then mutation checks that
    run the real injection code (assemble_*) and gcc -E on a mutated bridge: the gate must reject every mutant."""
    pinned = ledger['contract_fingerprints']
    bridge = (PKG / 'proof/bridge/bridge.c').read_text()
    units = []
    for label, path, name in [('rvv%d' % v, r.run / ('rvv%d' % v) / 'rvv_kernel_exp.c', KERNELS['rvv']) for v in VLENS] + \
                             [('avx2', r.run / 'avx2/avx_kernel_exp.c', KERNELS['avx2']),
                              ('hvx', r.run / 'hvx/hvx_kernel_exp.c', KERNELS['hvx'])]:
        assert path.is_file(), 'unit missing: ' + str(path)
        units.append((label, name, path.read_text()))
    spec_unit = (r.run / 'equivalent/unit_exp.c').read_text()
    units += [('spec.c', n, spec_unit) for n in KERNELS.values()]
    compared = check_contract_identity(bridge, units, pinned)
    r.status['contract_identity'] = {'compared': compared, 'fingerprints': pinned,
                                     'normalisation': 'whitespace; plus removal of the token `restrict` in the signature only'}
    r.status['gates']['contract_identity'] = True
    # mutation checks
    mut = r.run / 'mutation'
    mut.mkdir()
    results = {}

    def must_reject(label, bridge_text, unit_list):
        try:
            check_contract_identity(bridge_text, unit_list, pinned)
        except AssertionError as err:
            results[label] = 'rejected: ' + str(err)[:160]
            return
        raise AssertionError('mutation NOT detected: ' + label)

    for k, name in KERNELS.items():
        bm = mutate_once(bridge, name)
        assert bm != bridge
        (mut / k / 'proof/bridge').mkdir(parents=True)
        (mut / k / 'proof/bridge/bridge.c').write_text(bm)
        shutil.copyfile(PKG / 'spec.c', mut / k / 'spec.c')
        shutil.copyfile(PKG / 'spec.c', mut / k / 'spec.c')
        spec_m = subprocess.run(['gcc', '-E', '-P', '-CC', '-nostdinc', str(mut / k / 'spec.c')], capture_output=True, text=True,
                                check=True).stdout
        if k == 'rvv':
            unit_m = preprocess(assemble_rvv(VLENS[0], bm), 'k.c', mut / k)
            label = 'rvv%d' % VLENS[0]
        elif k == 'avx2':
            unit_m = preprocess(assemble_avx(bm), 'k.c', mut / k)
            label = 'avx2'
        else:
            unit_m = preprocess(assemble_hvx(bm), 'k.c', mut / k)
            label = 'hvx'
        # 1. everything regenerated from the mutated bridge (the real scenario: one character changed in bridge.c)
        must_reject(k + ': bridge+kernel unit+spec unit all mutated', bm, [(label, name, unit_m), ('spec.c', name, spec_m)])
        # 2. only the bridge mutated, units as in the run
        must_reject(k + ': bridge only', bm, [u for u in units if u[1] == name])
        # 3. only the kernel unit mutated (what the Coq proof is about drifts from the bridge)
        must_reject(k + ': kernel unit only', bridge, [(label, name, unit_m)])
        # 4. only the spec unit mutated (the assumption in spec.c drifts from the proved contract)
        must_reject(k + ': spec unit only', bridge, [('spec.c', name, spec_m)])
    r.status['contract_identity_mutation'] = results
    r.status['gates']['contract_identity_mutation'] = True


# ---------------------------------------------------------------------------------------------------------------
# gate: no helper with a C body in the kernels (everything called is an intrinsic of the reviewed contract library)
# ---------------------------------------------------------------------------------------------------------------
def top_level_functions(text):
    text = re.sub(r'/\*.*?\*/|//[^\n]*', '', text, flags=re.S)
    text = '\n'.join(l for l in text.splitlines() if not l.lstrip().startswith('#'))
    depth, start, names = 0, 0, []
    for i, ch in enumerate(text):
        if ch == '{':
            if depth == 0:
                m = re.search(r'(\w+)\s*\((?:[^()]|\([^()]*\))*\)\s*(?:__attribute__\s*\(\(.*?\)\)\s*)?$', text[start:i], re.S)
                names.append(m.group(1) if m else '<unparsed>')
            depth += 1
        elif ch == '}':
            depth -= 1
            if depth == 0:
                start = i + 1
        elif ch == ';' and depth == 0:
            start = i + 1
    return names


def check_no_helper_bodies():
    found = {}
    for k, rel in IMPLS.items():
        names = top_level_functions((PKG / rel).read_text())
        assert names == [KERNELS[k]], 'helper function with a C body in %s: %s' % (rel, names)
        found[k] = names
    return found


# ---------------------------------------------------------------------------------------------------------------
# difftests: re-run in the gate, Coq data files regenerated by the drivers
# ---------------------------------------------------------------------------------------------------------------
def sol_tools():
    for p in PKG.parents:
        t = p / 'research/sol-pipeline-comparison-20261030/tools'
        if (t / 'qemu-riscv64-static').is_file() and (t / 'qemu-hexagon-static').is_file():
            return t
    sys.exit('emulator tools not found')


def xnnpack_root():
    for p in PKG.parents:
        if (p / 'benchmark/XNNPACK/src/xnnpack/common.h').is_file():
            return p / 'benchmark/XNNPACK'
    sys.exit('XNNPACK checkout not found')


def run_instruction_difftests(r):
    """Instruction-level drivers (each regenerates its Coq data files and compiles them): AVX (host intrinsics), RVV (QEMU,
    VLEN 128/256/512), HVX (qemu-hexagon v67). Returns parsed results per ISA."""
    base = r.run / 'difftest'
    for sub in ('avx', 'rvv', 'hvx'):
        (base / sub).mkdir(parents=True, exist_ok=True)
    dd = PKG / 'contracts/difftest'
    out = {}
    with cf.ThreadPoolExecutor(max_workers=3) as pool:
        fa = pool.submit(r.execute, ['bash', dd / 'avx/run.sh', base / 'avx', base / 'avx/results.txt'], 'difftest-avx', 3000,
                         stack_unlimited=True)
        fr = pool.submit(r.execute, [sys.executable, '-I', dd / 'rvv/run_rvv_dt.py', base / 'rvv'], 'difftest-rvv', 3000,
                         stack_unlimited=True)
        fh = pool.submit(r.execute, ['bash', dd / 'run_hvx.sh', base / 'hvx'], 'difftest-hvx', 3000, stack_unlimited=True)
        for f in (fa, fr, fh):
            f.result()
    # AVX: "<group> cases=N mismatches=M OK"
    avx = {}
    for line in (base / 'avx/results.txt').read_text().splitlines():
        m = re.fullmatch(r'(\w+)\s+cases=(\d+)\s+mismatches=(\d+)\s+OK', line.strip())
        if m:
            avx[m.group(1)] = (int(m.group(2)), int(m.group(3)))
    assert 'TOTAL' in (base / 'avx/results.txt').read_text() and 'ALL OK' in (base / 'avx/results.txt').read_text()
    # RVV: "VLEN v: vsetvl_rel N, vluxei8 vs lut_list N, vle8 vs sublist N, vse8 vs sublist N (...): all OK"
    rvv = {}
    for line in (base / 'rvv/results.txt').read_text().splitlines():
        m = re.fullmatch(r'VLEN (\d+): vsetvl_rel (\d+), vluxei8 vs lut_list (\d+), vle8 vs sublist (\d+), vse8 vs sublist (\d+) '
                         r'\(tail bytes untouched\): all OK', line.strip())
        assert m, 'unrecognised RVV difftest line: ' + line
        v = int(m.group(1))
        for g, n in zip(('vsetvl_rel', 'vluxei8', 'vle8', 'vse8'), m.groups()[1:]):
            rvv[(v, g)] = (int(n), 0)
    assert {v for v, _ in rvv} == set(VLENS), 'RVV difftest must cover VLEN 128/256/512'
    # HVX: "RESULT name cases=N mismatches=M qemu_rc=0 coqc_rc=0"
    hvx = {}
    neg = {}
    for line in (base / 'hvx/results.txt').read_text().splitlines():
        m = re.fullmatch(r'RESULT (\w+) cases=(\d+) mismatches=(\d+) qemu_rc=0 coqc_rc=0', line.strip())
        if m:
            hvx[m.group(1)] = (int(m.group(2)), int(m.group(3)))
        m = re.fullmatch(r'NEGATIVE (\w+) mismatches=(\d+) coqc_rc=0', line.strip())
        if m:
            neg[m.group(1)] = int(m.group(2))
    assert all(n > 0 for n in neg.values()) and len(neg) >= 3, 'HVX negative controls did not detect the wrong models'
    assert (base / 'hvx/results.txt').read_text().rstrip().endswith('done fail=0')
    return {'avx': avx, 'rvv': rvv, 'hvx': hvx, 'hvx_negative_controls': neg}


def extern_functions(header_text):
    """Coq functions declared in the first `Extern Coq` block (assertion-valued predicates and generic list helpers dropped)."""
    block = re.search(r'/\*@ Extern Coq \((.*?)\*/', header_text, re.S).group(1)
    entries = re.findall(r'([A-Za-z_][\w:]*)\s*:\s*([^()]*?)\s*(?=\)|$)', '(' + block)
    return {n for n, ty in entries if not ty.strip().endswith('Assertion') and n not in ('Znth', 'replace_Znth', 'repeat_Z')} | {'sublist'}


def contract_texts(header_text):
    """name -> contract comment, for every declaration `name(...) /*@ ... Ensure ... */` (found by matching parentheses)."""
    out = {}
    for m in re.finditer(r'\)\s*(/\*@(?:(?!\*/).)*?\bEnsure\b.*?\*/)', header_text, re.S):
        i, depth = m.start(), 0
        while True:
            depth += (header_text[i] == ')') - (header_text[i] == '(')
            if depth == 0:
                break
            i -= 1
        name = re.search(r'(\w+)\s*$', header_text[:i]).group(1)
        if name != 'qcp_assert':
            out[name] = m.group(1)
    return out


def check_difftest_coverage(results):
    """Every contract of each library is covered: the Coq functions in its Ensure map to difftest groups that ran with
    cases > 0 and 0 mismatches (or the contract is a struct copy, i.e. no instruction)."""
    cov = json.loads((PKG / 'contracts/difftest/coverage.json').read_text())
    report = {}
    for isa, header in (('avx', 'avx.h'), ('rvv', 'rvv.h'), ('hvx', 'hvx.h')):
        text = (PKG / 'contracts' / header).read_text()
        spec = cov[isa]
        contracts = contract_texts(text)
        assert set(contracts) == set(spec['contracts']), '%s: contracts without coverage entry: %s / stale entries: %s' % (
            isa, sorted(set(contracts) - set(spec['contracts'])), sorted(set(spec['contracts']) - set(contracts)))
        funcs = extern_functions(text)
        res = results[isa]
        isa_res = {g: v for g, v in res.items()} if isa != 'rvv' else {}
        if isa == 'rvv':
            for (vlen, g), v in res.items():
                isa_res.setdefault(g, []).append(v)
        report[isa] = {}
        for name, entry in sorted(spec['contracts'].items()):
            ensure = contracts[name].split('Ensure', 1)[1]
            used = {f for f in funcs if re.search(r'(?<![\w.])' + re.escape(f) + r'(?![\w])', ensure)}
            groups = set(entry.get('extra_groups', []))
            for f in used:
                assert f in spec['function_groups'], '%s: function %s used by %s has no difftest mapping' % (isa, f, name)
                groups |= set(spec['function_groups'][f])
            if not groups:
                assert entry.get('no_instruction'), '%s: contract %s covers no instruction and gives no reason' % (isa, name)
                report[isa][name] = 'no instruction: ' + entry['no_instruction']
                continue
            for g in groups:
                assert g in isa_res, '%s: difftest group %s (contract %s) missing from results' % (isa, g, name)
                vals = isa_res[g] if isa == 'rvv' else [isa_res[g]]
                assert all(c > 0 and m == 0 for c, m in vals), '%s: group %s has no cases or mismatches' % (isa, g)
            report[isa][name] = sorted(groups)
        for g in spec.get('required_groups', []):
            assert g in isa_res, '%s: required group %s missing' % (isa, g)
        assert all(m == 0 and c > 0 for g, v in isa_res.items() for c, m in (v if isa == 'rvv' else [v])), \
            '%s: some difftest group failed' % isa
    return report


def run_kernel_difftests(r):
    """The XNNPACK ukernels themselves (verbatim impl/ files) on difftest/lut_dt.c: scalar reference, AVX2 (host), RVV
    (QEMU, VLEN 128/256/512), HVX (qemu-hexagon v67). Every output must equal table[input[i]] (BAD 0) and the per-case
    output hashes must be identical across all runs."""
    x, t = xnnpack_root(), sol_tools()
    base = r.run / 'difftest/kernels'
    base.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(base / 'zig-g'), ZIG_LOCAL_CACHE_DIR=str(base / 'zig-l'))
    dt = PKG / 'difftest/lut_dt.c'
    assert 'avx2' in Path('/proc/cpuinfo').read_text(), 'host CPU has no AVX2'
    r.execute(['gcc', '-O2', '-I', x, '-DKERNEL=xnn_x8_lut_ukernel__scalar_u4', dt, PKG / 'impl/x8-lut-scalar-u4.c', '-o', base / 'scalar'],
              'kdt-build-scalar', 600)
    r.execute(['gcc', '-O2', '-mavx2', '-I', x, '-DKERNEL=' + KERNELS['avx2'], dt, PKG / IMPLS['avx2'], '-o', base / 'avx2'],
              'kdt-build-avx2', 600)
    r.execute([t / 'ziglang/zig', 'cc', '-target', 'riscv64-linux-musl', '-mcpu=baseline_rv64+v', '-O2', '-static', '-I', x,
               '-DKERNEL=' + KERNELS['rvv'], dt, PKG / IMPLS['rvv'], '-o', base / 'rvv'], 'kdt-build-rvv', 900, env=env)
    r.execute([t / 'ziglang/zig', 'cc', '-target', 'hexagon-linux-musl', '-mcpu=hexagonv67+hvxv66+hvx_length128b', '-O2', '-static',
               '-I', x, '-DKERNEL=' + KERNELS['hvx'], dt, PKG / IMPLS['hvx'], '-o', base / 'hvx'], 'kdt-build-hvx', 900, env=env)
    runs = {'scalar-host': [base / 'scalar'], 'avx2-host': [base / 'avx2'],
            'hvx-qemu-v67': [t / 'qemu-hexagon-static', '-cpu', 'v67', base / 'hvx']}
    for v in VLENS:
        runs['rvv-qemu-vlen%d' % v] = [t / 'qemu-riscv64-static', '-cpu', 'rv64,v=true,vlen=%d,vext_spec=v1.0' % v, base / 'rvv']
    logs = {}
    with cf.ThreadPoolExecutor(max_workers=len(runs)) as pool:
        futs = {k: pool.submit(r.execute, cmd, 'kdt-run-' + k, 1800) for k, cmd in runs.items()}
        for k, f in futs.items():
            logs[k] = f.result().read_text()
    ref = logs['scalar-host']
    summary = {}
    for k, text in logs.items():
        last = text.strip().splitlines()[-1]
        m = re.fullmatch(r'TOTAL (\d+) BAD 0', last)
        assert m, '%s: %s' % (k, last)
        assert ' BAD' not in text.replace('TOTAL', '').replace(' BAD 0', ''), k + ': BAD case'
        assert text == ref, '%s: outputs differ from the scalar reference' % k
        summary[k] = {'cases': int(m.group(1)), 'output_sha256': hashlib.sha256(text.encode()).hexdigest()}
    return summary


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--run-dir', type=Path, required=True)
    parser.add_argument('--only', default='', help='development only: comma list of rvv,equivalent,avx2,hvx,difftest (a run with --only never reports passed and exits 3)')
    args = parser.parse_args()
    run = args.run_dir.resolve()
    run.mkdir(parents=True, exist_ok=True)
    assert not any(run.iterdir()), 'Run directory must be empty'
    ledger = json.loads((PKG / 'ledger.json').read_text())
    r = Run(run, args.jobs)
    r.status['command_line'] = [sys.executable] + sys.argv
    r.status['update_switch'] = 'none: check.py has no --update* option and never writes into the package'
    r.status['inequivalence'] = {
        'result': 'not applicable: no inequivalence',
        'explanation': 'On the domain of spec.c::equivalent the AVX2, RVV and HVX kernels are proved to agree bytewise. The only '
                       'conditions added (C1-C3 in ledger.json) are XNNPACK API preconditions (XNN_EXTRA_BYTES over-read '
                       'allowance, 16-byte aligned table) that exclude undefined behaviour, not value differences; without '
                       'them the original kernels are undefined (out-of-bounds read / misaligned aligned-load), which is '
                       'not an A != B result. The kernel-level difftest (kernel_difftests) shows value agreement on the verbatim originals.'}
    only = set(filter(None, args.only.split(',')))
    want = lambda k: not only or k in only
    pool = cf.ThreadPoolExecutor(max_workers=16)
    try:
        check_identity(ledger)
        r.status['gates']['identity'] = True
        check_tool_pin(ledger)
        r.status['gates']['rule_tool_pinned'] = True
        hand = [p for p in (PKG / 'proof').rglob('*.v') if 'lowered' not in p.parts] + \
               [PKG / 'proof/coq/rvv/kernel_proof.v.in', PKG / 'contracts/rvv_model.v.in',
                                             PKG / 'contracts/AvxModel.v', PKG / 'contracts/AvxLists.v', PKG / 'contracts/AvxStructModel.v']
        check_forbidden(hand)
        r.status['gates']['no_forbidden_text'] = True
        lower_rvv(r, ledger)
        lower_hvx(r, ledger)
        lower_avx(r, ledger)
        r.status['no_c_bodied_helpers'] = check_no_helper_bodies()
        r.status['gates']['no_c_bodied_helpers'] = True

        # independent long steps start now: AVX2 QCP (longest serial step) and the difftests
        pre_f = pool.submit(avx2_qcp, r) if want('avx2') else None
        dt_i = pool.submit(run_instruction_difftests, r) if want('difftest') else None
        dt_k = pool.submit(run_kernel_difftests, r) if want('difftest') else None

        # shared modules: LutSpec and the strategy library
        (run / 'coq/LutSpec').mkdir(parents=True)
        (run / 'coq/LutStrat').mkdir(parents=True)
        shutil.copyfile(PKG / 'proof/bridge/LutSpec.v', run / 'coq/LutSpec/LutSpec.v')
        sc = Path(shutil.which('qcp')).resolve().parent / 'StrategyCheck'
        goals = []
        for s in sorted((PKG / 'proof/c/LutStrat').glob('*.strategies')):
            g = run / ('strategy-' + s.stem)
            g.mkdir()
            r.execute([sc, '--arch=64', '--endian=little', '--no-exec-info', '--input-file=' + str(s),
                       '--coq-output-dir=' + str(g), '--coq-logic-path=LutStrat'], s.stem + '-strategy')
            fresh = g / (s.stem + '_strategy_goal.v')
            checked = PKG / 'proof/lowered/LutStrat' / fresh.name
            assert fresh.read_bytes() == checked.read_bytes(), 'Strategy goal drift: ' + str(fresh)
            shutil.copyfile(fresh, run / 'coq/LutStrat' / fresh.name)
            shutil.copyfile(PKG / 'proof/coq/LutStrat' / (s.stem + '_strategy_proof.v'), run / 'coq/LutStrat' / (s.stem + '_strategy_proof.v'))
            goals.append(fresh.read_text())
        r.status['gates']['strategy_goals_match_lowered'] = True
        dirs = {'LutSpec': run / 'coq/LutSpec', 'LutStrat': run / 'coq/LutStrat'}
        r.coqc([run / 'coq/LutSpec/LutSpec.v'], 'shared-lutspec', dirs)
        r.coqc([run / 'coq/LutStrat' / f for s in sorted((PKG / 'proof/c/LutStrat').glob('*.strategies'))
                for f in (s.stem + '_strategy_goal.v', s.stem + '_strategy_proof.v')], 'shared-strategy', dirs)

        shared = '\n'.join(goals)
        avx_goals = build_avx_strategies(r)
        hvx_goals = build_hvx_strategies(r)
        results = {}
        futs = {v: pool.submit(build_rvv, r, v, shared) for v in VLENS if want('rvv')}
        if want('equivalent'):
            futs['equivalent'] = pool.submit(build_equivalent, r, avx_goals)
        if want('avx2'):
            futs['avx2'] = pool.submit(lambda: build_avx2(r, avx_goals, pre_f.result()))
        if want('hvx'):
            futs['hvx'] = pool.submit(build_hvx, r, hvx_goals)
        for v, f in futs.items():
            results[v] = f.result()
        r.status['assumptions'] = {('rvv%d' % v if isinstance(v, int) else v): x for v, x in results.items()}
        if want('rvv'):
            r.status['gates']['rvv_call_closure'] = True
            r.status['gates']['rvv_vlen_128_256_512'] = True
            r.status['gates']['print_assumptions'] = True
        if not only:
            contract_gates(r, ledger)
        if want('difftest'):
            instr = dt_i.result()
            r.status['difftest_instruction'] = {isa: {(g if isa != 'rvv' else '%s@VLEN%d' % (g[1], g[0])): (list(v) if isinstance(v, tuple) else v)
                                                      for g, v in res.items()} if isinstance(res, dict) else res
                                                for isa, res in instr.items()}
            for isa in ('avx', 'rvv', 'hvx'):
                r.status['gates']['difftest_' + isa] = True
            r.status['difftest_coverage'] = check_difftest_coverage(instr)
            r.status['gates']['difftest_coverage'] = True
            r.status['difftest_kernels'] = dt_k.result()
            r.status['gates']['difftest_kernels'] = True
        required = ('identity', 'rule_tool_pinned', 'no_forbidden_text', 'lowering_regenerated', 'hvx_lowering_regenerated',
                    'avx2_lowering_regenerated', 'no_c_bodied_helpers',
                    'rvv_vlen_128_256_512', 'rvv_call_closure', 'print_assumptions', 'equivalent_print_assumptions',
                    'nonemptiness_witness', 'avx2_goal_matches_lowered', 'avx2_print_assumptions', 'avx2_call_closure',
                    'hvx_goal_matches_lowered', 'hvx_print_assumptions', 'hvx_call_closure',
                    'contract_identity', 'contract_identity_mutation', 'difftest_avx', 'difftest_rvv', 'difftest_hvx',
                    'difftest_coverage', 'difftest_kernels')
        missing = [g for g in required if not r.status['gates'].get(g)]
        r.status['passed'] = not only and not missing
        r.status['missing_gates'] = missing
    finally:
        pool.shutdown(wait=True)
        r.save()
    print(json.dumps({'passed': r.status['passed'], 'gates': r.status['gates']}), flush=True)
    sys.exit(0 if r.status['passed'] else 3)


if __name__ == '__main__':
    main()
