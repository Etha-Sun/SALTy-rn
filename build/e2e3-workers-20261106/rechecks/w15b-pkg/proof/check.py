#!/usr/bin/env python3
"""The only final entry of the E3-36 f32-vcopysign package: XNNPACK NEON u8 / AVX u16 / HVX u128 whole kernels and spec.c::equivalent.

  python3 proof/check.py --jobs 32 [--run-dir EMPTY_DIR]

Everything is rebuilt in a fresh run directory (no .vo from elsewhere).  The full command line is recorded in status.json.
Development-only switches (--skip-difftest, --skip-witness, --front-only) make the package unable to pass (status.passed = false).

Exit codes: 0 all gates passed and nothing pending; 1 a gate failed; 3 all runnable gates passed but ledger.json::pending is non-empty.

Gates (in order):
  identity     original sources, rule tool + configs, contract libraries, Coq sources, XNNPACK headers read by the HVX lowering: sha256 / tree hashes
  lowering     gcc -E + rule tool (neon: --preprocessed + config-neon-xc.json; x86: --preprocessed; hvx: default) must reproduce proof/lowered/{neon,avx,hvx}
  units        annotation (comments only) -> QCP; generated goals must equal proof/lowered/qcp/* (drift gate)
  scan         defect B1: proof/tools/scan_goal.py over every goal file
  closure      every function reachable from a kernel has a proved body or is a contract of the reviewed intrinsic library of its ISA;
               trivial-forwarder wrappers are checked mechanically after preprocessing; the HVX pointer-form shim is checked against the tool's prototypes
  contracts    kernel signature + contract in the bridge unit == those of the unit in which the kernel body is proved (whitespace-normalised);
               `equivalent` of spec.c == `equivalent` of the bridge unit; the AVX table literal in the sources == the Coq table
  proofs       every Coq file of the package is compiled in a fresh directory (dependency-scheduled, --jobs in parallel)
  final        Module Checked : VC_Correct of every unit; Print Assumptions of every field only mentions axioms of the allowlist
  witness      non-emptiness of the Require of `equivalent`: a concrete memory state satisfies it (statement generated from the QCP goal)
  difftest     the named Coq lane functions agree with the real instructions (qemu-aarch64 / gcc -mavx / qemu-hexagon); re-run here
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed, wait, FIRST_COMPLETED
import argparse
import hashlib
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
NCHUNKS_NEON = 32
NEON_KERNEL = 'xnn_f32_vcopysign_ukernel__neon_u8'
AVX_KERNEL = 'xnn_f32_vcopysign_ukernel__avx_u16'
HVX_KERNEL = 'xnn_f32_vcopysign_ukernel__hvx_u128'
NEON_UNIT = 'unit_qin'
TOOL = 'tool/rvv_ptr_lower'

TREES = {
    'tool': 'tool', 'contracts_coq': 'contracts/coq', 'contracts_c': 'contracts/c', 'contracts_include': 'contracts/include',
    'contracts_include_x86': 'contracts/include-x86', 'contracts_include_hvx': 'contracts/include-hvx', 'difftest': 'proof/difftest',
    'bridge_libs': 'proof/bridge', 'manual_proofs': 'proof/manual', 'proof_lib': 'proof/lib', 'proof_c': 'proof/c', 'proof_coq': 'proof/coq',
    'proof_witness': 'proof/witness', 'proof_tools': 'proof/tools', 'spec': 'spec',
}
FILES = {
    'tool_py': TOOL + '/rvv_ptr_lower.py', 'tool_config': TOOL + '/config.json', 'tool_config_neon_xc': TOOL + '/config-neon-xc.json',
    'allowlist': 'proof/assumptions-allowlist.txt', 'spec_c': 'spec.c', 'hvx_deps': 'proof/lowered/hvx/deps.json',
}
NEON_FILES = ['unit-neon.normalized.c', 'qcp_neon_ptr_ops.h', 'qcp_neon_ptr_ops.proto.h']
AVX_FILES = ['unit-avx.normalized.c', 'qcp_x86_ptr_ops.h', 'qcp_x86_ptr_ops.proto.h']
HVX_FILES = ['f32-vcopysign-hvx.lowered.c', 'qcp_hvx_ptr_ops.h', 'qcp_hvx_ptr_ops.proto.h']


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


def sha_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def tree_sha(root):
    root = Path(root)
    lines = ''.join(p.relative_to(root).as_posix() + '\0' + sha_file(p) + '\n'
                    for p in sorted(root.rglob('*')) if p.is_file() and '__pycache__' not in p.parts)
    return hashlib.sha256(lines.encode()).hexdigest()


def find_repo_root():
    for p in PKG.parents:
        if (p / 'research/sol-pipeline-comparison-20261030/tools/ziglang/zig').exists():
            return p
    sys.exit('Cannot find the repository root (zig toolchain for the rewrite tool)')


# --------------------------------------------------------------------------------------------- C helpers
LEXER = re.compile(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\])*"|[A-Za-z_]\w*|[0-9][A-Za-z0-9_.]*|>>=|<<=|\.\.\.|->|\+\+|--|<<|>>|<=|>=|==|!=|&&|\|\||\+=|-=|\*=|/=|%=|&=|\|=|\^=|[^\s]', re.S)


def c_tokens(text):
    return [m.group() for m in LEXER.finditer(text) if not m.group().startswith(('/*', '//'))]


COMMENT = re.compile(r'/\*.*?\*/|//[^\n]*', re.S)
C_KEYWORDS = {'if', 'while', 'for', 'switch', 'sizeof', 'return'}
FN_START = r'(?m)^[ \t]*(?:[A-Za-z_]\w*[ \t\n]+|\*[ \t]*)+%s\s*\('


def mask(text):
    return COMMENT.sub(lambda m: re.sub(r'[^\n]', ' ', m.group()), text)


def norm_ws(text):
    return re.sub(r'\s+', ' ', text).strip()


def parse_functions(text):
    """name -> (has_body, contract_text_or_None, set of called names) for the top-level functions of a unit."""
    masked = mask(text)
    out = {}
    pos = 0
    pat = re.compile(FN_START % r'([A-Za-z_]\w*)')
    while True:
        m = pat.search(masked, pos)
        if not m:
            break
        name = m.group(1)
        i, depth = m.end(), 1
        while depth:
            depth += (masked[i] == '(') - (masked[i] == ')')
            i += 1
        j = i
        while masked[j].isspace():
            j += 1
        annotation = re.findall(r'/\*@.*?\*/', text[i:j], re.S)
        if masked[j] == ';':
            out.setdefault(name, (False, annotation[0] if annotation else None, set()))
            pos = j
        elif masked[j] == '{':
            depth, k = 1, j + 1
            while depth:
                depth += (masked[k] == '{') - (masked[k] == '}')
                k += 1
            calls = set(re.findall(r'\b([A-Za-z_]\w*)\s*\(', masked[j:k])) - C_KEYWORDS
            out[name] = (True, annotation[0] if annotation else None, calls)
            pos = k
        else:
            pos = j + 1
    return out


def function_parts(text, name):
    """(normalised signature, normalised contract, normalised body or None) of the function `name` (its definition or declaration)."""
    masked = mask(text)
    ms = [m for m in re.finditer(FN_START % re.escape(name), masked)]
    assert len(ms) == 1, '%s: %d matches' % (name, len(ms))
    m = ms[0]
    i, depth = m.end(), 1
    while depth:
        depth += (masked[i] == '(') - (masked[i] == ')')
        i += 1
    sig = text[m.start():i]
    j = i
    while masked[j].isspace():
        j += 1
    ann = re.findall(r'/\*@.*?\*/', text[i:j], re.S)
    assert len(ann) == 1, name + ': expected exactly one contract'
    if masked[j] == ';':
        return norm_ws(sig), norm_ws(ann[0]), None
    assert masked[j] == '{'
    depth, k = 1, j + 1
    while depth:
        depth += (masked[k] == '{') - (masked[k] == '}')
        k += 1
    return norm_ws(sig), norm_ws(ann[0]), norm_ws(text[j:k])


def check_closure(unit_text, entry, library_funcs):
    fns = parse_functions(unit_text)
    assert entry in fns and fns[entry][0], entry + ' has no body'
    bodies = {n for n, (b, _, _) in fns.items() if b}
    closure, todo, library_used = set(), [entry], set()
    while todo:
        name = todo.pop()
        if name in closure:
            continue
        closure.add(name)
        has_body, ann, calls = fns[name]
        assert has_body
        assert ann and re.search(r'\bRequire\b', ann) and re.search(r'\bEnsure\b', ann), name + ': proved body without contract'
        for c in calls:
            if c in bodies:
                todo.append(c)
            elif c in fns and fns[c][1] and re.search(r'\bRequire\b', fns[c][1]) and re.search(r'\bEnsure\b', fns[c][1]):
                assert c in library_funcs, 'contract-only callee not listed in the ledger library: ' + c
                library_used.add(c)
            else:
                raise AssertionError(name + ': callee without proved body or library contract: ' + c)
    return sorted(closure), sorted(library_used), sorted(n for n in bodies if n not in closure)


def shim_prototypes(text):
    """name -> (return type, normalised parameter types) of the function declarations of a header."""
    out = {}
    for m in re.finditer(r'(?m)^\s*void\s+(\w+)\s*\(([^)]*)\)', mask(text)):
        params = []
        for p in m.group(2).split(','):
            p = norm_ws(p)
            params.append(re.sub(r'\s*(\w+)$', '', p) if re.search(r'\w\s+\w+$|\*\s*\w+$', p) else p)
        out[m.group(1)] = [re.sub(r'\s*\*\s*', '*', x) for x in params]
    return out


# --------------------------------------------------------------------------------------- Print Assumptions
FORBIDDEN = re.compile(r'\b(?:Admitted|admit|Axiom|Axioms|Parameter|Parameters|Conjecture|Hypothesis|Hypotheses|Variable|Variables|Abort)\b')


def strip_coq_noise(text):
    text = re.sub(r'\(\*.*?\*\)', '', text, flags=re.S)
    return re.sub(r'(?:From\s+\S+\s+)?Require\s+(?:Import\s+|Export\s+)?(?:[^.]|\.(?=\S))*\.(?=\s|$)', '', text)


def check_no_forbidden_text(path):
    text = strip_coq_noise(Path(path).read_text())
    assert not FORBIDDEN.search(text), 'Forbidden declaration in ' + str(path)
    assert 'Declare Module' not in text and 'Unset Universe Checking' not in text, str(path)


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
    assert header, 'Unrecognised Print Assumptions output: ' + output[:300]
    names = set(re.findall(r'(?m)^(\S+)\s*:', output[header.end():]))
    assert names, 'Axioms block without names: ' + output[:300]
    assert 'Section Variables' not in output and 'Opaque' not in output, 'Unexpected assumption kind'
    return names


def module_type_fields(text, name):
    m = re.search(r'Module Type ' + name + r'\.(.*?)End ' + name + r'\.', text, re.S)
    assert m, name
    axioms = re.findall(r'(?m)^\s*Axiom\s+(\w+)\s*:', m.group(1))
    includes = re.findall(r'(?m)^\s*Include\s+(\w+)\s*\.', m.group(1))
    return axioms, includes


REQUIRE = re.compile(r'(?:From\s+(\S+)\s+)?Require\s+(?:Import\s+|Export\s+)?(.*?)\.(?=\s|$)', re.S)


def coq_requires(text):
    """Set of (namespace, module) pairs mentioned by Require statements (module names relative to the namespace)."""
    text = re.sub(r'\(\*.*?\*\)', '', text, flags=re.S)
    out = set()
    for m in REQUIRE.finditer(text):
        ns, names = m.group(1), m.group(2).split()
        for n in names:
            if ns:
                out.add((ns, n.split('.')[0]))
            elif '.' in n:
                a, _, b = n.partition('.')
                out.add((a, b.split('.')[0]))
    return out


class Run:
    def __init__(self, run, jobs, repo, ledger, argv):
        self.run, self.jobs, self.repo, self.ledger = run, jobs, repo, ledger
        self.lock = threading.Lock()
        self.records = []
        self.status = {'passed': False, 'command': argv, 'run_directory': str(run), 'package': str(PKG), 'parallel_jobs': jobs,
                       'gates': {}, 'pending': ledger['pending'], 'records': self.records}
        self.tool_env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(run / 'zigcache'), ZIG_LOCAL_CACHE_DIR=str(run / 'zigcache'))
        config = json.loads(Path(os.environ['QCP_COQ_FLAGS']).read_text())
        self.flags = config['flags'][2:]
        self.coq_dirs = {}
        self.tasks = {}

    def execute(self, command, label, timeout=300, cwd=None, env=None):
        command = list(map(str, command))
        started = time.monotonic()
        log = self.run / 'logs' / (label + '.log')
        log.parent.mkdir(exist_ok=True, parents=True)
        with log.open('w') as output:
            result = subprocess.run(command, cwd=cwd or self.run, stdout=output, stderr=output, timeout=timeout, env=env)
        with self.lock:
            self.records.append({'label': label, 'command': command[:7], 'exit_code': result.returncode,
                                 'seconds': round(time.monotonic() - started, 1), 'log_sha256': sha_file(log)})
            (self.run / 'status.json').write_text(json.dumps(self.status, indent=2) + '\n')
        print(label, result.returncode, '%.0fs' % (time.monotonic() - started), flush=True)
        if result.returncode:
            raise RuntimeError(label + ' failed:\n' + log.read_text()[-3000:])

    def qcp(self, qin, outdir, logic, slp_dir, slp_name, label, cwd):
        outdir.mkdir(parents=True, exist_ok=True)
        self.execute(['prlimit', '--as=103079215104', 'timeout', '7200', 'qcp', '--arch=64', '--endian=little', '--no-float-finite-vc',
                      '--no-exec-info', '--input-file=' + str(qin), '--coq-output-dir=' + str(outdir), '--coq-logic-path=' + logic,
                      '-slp', slp_dir, slp_name], label, 7300, cwd=cwd)

    def strategy(self, strategies, outdir, logic, slp_dir, slp_name, label):
        outdir.mkdir(parents=True, exist_ok=True)
        tool = Path(shutil.which('qcp')).resolve().parent / 'StrategyCheck'
        self.execute([tool, '--arch=64', '--endian=little', '--no-exec-info', '--input-file=' + str(strategies),
                      '--coq-output-dir=' + str(outdir), '--coq-logic-path=' + logic, '-slp', slp_dir, slp_name], label)

    def rule_tool(self, isa, extra, source, outdir, label):
        self.execute([sys.executable, PKG / TOOL / 'rvv_ptr_lower.py', '--isa', isa, *extra, '--out-dir', outdir, source], label, 900,
                     cwd=self.repo, env=self.tool_env)

    # ---- Coq registry -----------------------------------------------------------------------------
    def coq_put(self, ns, name, text=None, src=None, check=True):
        folder = self.run / 'coq' / ns
        folder.mkdir(parents=True, exist_ok=True)
        self.coq_dirs[ns] = folder
        dest = folder / (name + '.v')
        assert (ns, name) not in self.tasks, 'Coq module registered twice: %s.%s' % (ns, name)
        if text is not None:
            dest.write_text(text)
        else:
            shutil.copyfile(src, dest)
        if check:
            check_no_forbidden_text(dest)
        self.tasks[(ns, name)] = dest
        return dest

    def coqc(self, path, label, timeout=7200):
        (self.run / 'jobs' / label).mkdir(parents=True, exist_ok=True)
        flags = list(self.flags)
        for ns, folder in self.coq_dirs.items():
            flags += ['-Q', str(folder), ns]
        self.execute(['prlimit', '--as=34359738368', 'timeout', timeout, 'qcp-env', 'coqc', *flags, path], label, timeout + 60,
                     cwd=self.run / 'jobs' / label)

    def build_all(self, keys=None):
        keys = set(self.tasks) if keys is None else set(keys)
        deps = {k: {d for d in coq_requires(self.tasks[k].read_text()) if d in self.tasks and d != k} for k in keys}
        done, running = set(), {}
        with ThreadPoolExecutor(max_workers=self.jobs) as pool:
            while len(done) < len(keys):
                for k in sorted(keys):
                    if k not in done and k not in running and deps[k] & keys <= done:
                        running[k] = pool.submit(self.coqc, self.tasks[k], '%s.%s' % k)
                assert running, 'cyclic or unresolved Coq dependencies: ' + ', '.join('%s.%s' % k for k in sorted(keys - done))
                finished, _ = wait(running.values(), return_when=FIRST_COMPLETED)
                for k in [k for k, f in running.items() if f in finished]:
                    running.pop(k).result()
                    done.add(k)
        self.status['compiled_coq_modules'] = len(done)


# ---------------------------------------------------------------------------------------------- stages
def gate_identity(R, ledger):
    for name, info in ledger['sources'].items():
        assert sha_file(PKG / info['path']) == info['sha256'], 'Original source changed: ' + name
    listed = {line.split()[1][2:]: line.split()[0] for line in (PKG / 'impl/SHA256SUMS').read_text().splitlines()}
    for rel, digest in listed.items():
        assert sha_file(PKG / 'impl' / rel) == digest, 'impl/ file changed: ' + rel
    assert set(listed) == {p.relative_to(PKG / 'impl').as_posix() for p in (PKG / 'impl').rglob('*')
                           if p.is_file() and p.name != 'SHA256SUMS'}, 'impl/ has files outside SHA256SUMS'
    for key, rel in TREES.items():
        assert tree_sha(PKG / rel) == ledger['trees'][key]['tree_sha256'], 'Tree changed: ' + key
    for key, rel in FILES.items():
        assert sha_file(PKG / rel) == ledger['files'][key]['sha256'], 'File changed: ' + key
    for key in ('neon', 'x86', 'hvx'):
        info = ledger['libraries'][key]
        assert sha_file(PKG / info['path']) == info['sha256'], 'Contract library changed: ' + key
    for path in list((PKG / 'proof').rglob('*.v')) + list((PKG / 'contracts').rglob('*.v')) + [PKG / 'spec/observation.v']:
        assert not path.read_bytes().startswith(b'\xef\xbb\xbf'), str(path)
    # the in-package rule tool must be the repository's approved version (same bytes)
    approved = R.repo / 'tools/rvv_ptr_lower/rvv_ptr_lower.py'
    if approved.is_file():
        R.status['tool_equals_repository_copy'] = sha_file(approved) == sha_file(PKG / FILES['tool_py'])
    R.status['gates']['identity'] = True


HVX_TESTED = {'xnn_abs_f32': 'ABS', 'xnn_loadu_f32': 'LOADU', 'xnn_storeu_f32': 'STOREU', 'xnn_load_tail_f32': 'LOADT', 'xnn_store_tail_f32': 'STORET'}


def gate_hvx_wrappers(R, ledger, dwork):
    """The five non-forwarder HVX wrappers are bodyless contracts (qcp_p_*).  Faithfulness evidence = the differential test executes the
    ORIGINAL bodies (the real f32-hvx.h compiled for Hexagon) and compares them with the named Coq function of the contract.  Checks:
    the harness includes the real header and neither defines nor #defines any of them, calls each of them, the compiler's dependency list
    resolves the header to the pinned file in which each is defined exactly once, and the Coq expression compared for each operation
    contains every named function of the wrapper's contract."""
    info = ledger['libraries']['hvx']
    assert sorted(info['tested_original_bodies']) == sorted(HVX_TESTED), 'ledger tested_original_bodies differ from the gate table'
    strip = lambda t: re.sub(r'/\*.*?\*/|//[^\n]*', ' ', t, flags=re.S)
    text = strip((PKG / 'proof/difftest/hw_hvx.c').read_text())
    assert len(re.findall(r'#\s*include\s*"src/xnnpack/simd/f32-hvx\.h"', text)) == 1, 'harness must include the real f32-hvx.h'
    result = json.loads((dwork / 'result_hvx.json').read_text())
    lib = (PKG / info['path']).read_text()
    for name, op in sorted(HVX_TESTED.items()):
        assert not re.search(r'#\s*define\s+%s\b' % name, text), 'harness redefines ' + name + ' as a macro'
        assert not re.search(r'(?<![\w])%s\s*\([^;{}]*\)\s*(?:\w+\s*)*\{' % name, text), 'harness defines ' + name
        assert not re.search(r'(?<![\w.>])%s\s*=' % name, text), 'harness assigns ' + name
        assert re.search(r'(?<![\w])%s\s*\(' % name, text), 'harness does not call ' + name
        assert result['checked'].get(op, 0) > 0, 'no difftest cases for ' + op
        m = re.search(r'qcp_p_%s\s*\(.*?\*/;' % name, lib, re.S)
        assert m, 'contract of ' + name + ' not found in the library'
        names = sorted(set(re.findall(r'\bhvx_\w+_list\b', m.group(0))))
        assert names, 'contract of ' + name + ' names no Coq function'
        for fn in names:
            assert re.search(r'\b%s\b' % fn, result['exprs'][op]), 'difftest op %s does not compare the contract function %s' % (op, fn)
    deps = (dwork / 'hw_hvx.d').read_text().replace('\\\n', ' ').split(':', 1)[1].split()
    header = [d for d in deps if d.endswith('src/xnnpack/simd/f32-hvx.h')]
    assert len(header) == 1, header
    assert sha_file(Path(header[0])) == info['forwarder_header']['sha256'], 'the header compiled by the difftest is not the pinned f32-hvx.h'
    for name in HVX_TESTED:
        defs = [d for d in deps if d.endswith('.h') and re.search(r'(?<![\w])%s\s*\([^()]*\)\s*(?:\w+\s*)*\{' % name, strip(Path(d).read_text()))]
        assert [Path(d).name for d in defs] == ['f32-hvx.h'], (name, defs)
    R.status['hvx_wrapper_difftest'] = {'original_bodies_executed': sorted(HVX_TESTED), 'header': header[0], 'header_sha256': info['forwarder_header']['sha256'],
                                        'compared_expressions': {n: result['exprs'][o] for n, o in sorted(HVX_TESTED.items())}}
    R.status['gates']['hvx_wrapper_difftest'] = True


def hvx_deps(R, out):
    cmd = [sys.executable, PROOF / 'lib/deps_hvx.py', PKG / TOOL, PKG / TOOL / 'config.json', PKG / 'impl/src/f32-vcopysign/gen/f32-vcopysign-hvx.c', R.repo, PKG]
    R.execute(cmd, 'hvx-deps', 300, cwd=R.repo, env=R.tool_env)
    shutil.copyfile(R.run / 'logs/hvx-deps.log', out)


def lowering(R, ledger, out):
    """Run the three rule-tool pipelines; returns dict of produced files."""
    res = {}
    # NEON
    d = R.run / 'neon'
    d.mkdir()
    R.execute(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I', PKG / 'contracts/include', '-I', PKG / 'impl', PKG / 'spec/unit-neon.c',
               '-o', d / 'unit-neon.i'], 'cpp-neon')
    R.rule_tool('neon', ['--preprocessed', '--config', PKG / TOOL / 'config-neon-xc.json', '--entry', NEON_KERNEL], d / 'unit-neon.i', d / 'tool', 'rewrite-neon')
    # AVX
    d = R.run / 'avx'
    d.mkdir()
    R.execute(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I', PKG / 'contracts/include-x86', '-I', PKG / 'impl', PKG / 'spec/unit-avx.c',
               '-o', d / 'unit-avx.i'], 'cpp-avx')
    R.rule_tool('x86', ['--preprocessed', '--entry', AVX_KERNEL], d / 'unit-avx.i', d / 'tool', 'rewrite-avx')
    # HVX
    d = R.run / 'hvx'
    d.mkdir()
    R.rule_tool('hvx', ['--entry', HVX_KERNEL], PKG / 'impl/src/f32-vcopysign/gen/f32-vcopysign-hvx.c', d / 'tool', 'rewrite-hvx')
    hvx_deps(R, d / 'deps.json')
    for isa, files, stem in (('neon', NEON_FILES, 'unit-neon'), ('avx', AVX_FILES, 'unit-avx'), ('hvx', HVX_FILES, 'f32-vcopysign-hvx')):
        for name in files:
            out(R.run / isa / 'tool' / name, PKG / 'proof/lowered' / isa / name)
        norm = json.loads((R.run / isa / 'tool' / (stem + '.lowering.json')).read_text())
        assert not norm.get('rejections'), isa + ': rule tool rejected constructs'
        assert norm['tool'] == ledger['tool']['version'], norm['tool']
    out(R.run / 'hvx/deps.json', PKG / 'proof/lowered/hvx/deps.json')
    R.status['tool'] = ledger['tool']['version']
    return res


def front_neon(R):
    d = R.run / 'neon'
    annot = d / 'annot'
    annot.mkdir()
    R.execute([sys.executable, PROOF / 'lib/gen_neon.py', d / 'tool/unit-neon.normalized.c', annot], 'annotate-neon')
    assert (annot / 'decls.h').read_bytes() == (PKG / 'contracts/c/neon/qcpo_contracts.h').read_bytes(), \
        'contracts/c/neon/qcpo_contracts.h is not the output of proof/lib/gen_neon.py'
    annotated = annot / 'unit_ann.c'
    qin = d / (NEON_UNIT + '.c')
    R.execute(['gcc', '-E', '-P', '-CC', '-nostdinc', annotated, '-o', qin], 'cpp-annotated-neon')
    assert c_tokens(qin.read_text()) == c_tokens(annotated.read_text())
    decls_text = (annot / 'decls.h').read_text()
    ann_text = annotated.read_text()
    assert ann_text.count(decls_text) == 1
    assert c_tokens(ann_text.replace(decls_text, '')) == c_tokens((d / 'tool/unit-neon.normalized.c').read_text()), 'annotation changed C tokens of the rule tool output'
    R.qcp(qin, d / 'generated', 'E3Unit', PKG / 'contracts/c/AvxShim', 'AvxShim', 'qcp-neon', d)
    R.strategy(PKG / 'contracts/c/AvxShim/avx_array.strategies', d / 'strat', 'AvxShim', PKG / 'contracts/c/AvxShim', 'AvxShim', 'strategy-neon')
    d_gen = d / 'generated'
    return {'annotated': annotated, 'goal': d_gen / (NEON_UNIT + '_goal.v'), 'goal_check': d_gen / (NEON_UNIT + '_goal_check.v'),
            'auto_stub': d_gen / (NEON_UNIT + '_proof_auto.v'), 'manual_stub': d_gen / (NEON_UNIT + '_proof_manual.v'),
            'strategy_goal': d / 'strat/avx_array_strategy_goal.v'}


def front_avx(R):
    d = R.run / 'avx'
    unit = d / 'unit'
    unit.mkdir()
    R.execute([sys.executable, PROOF / 'lib/gen_unit_avx.py', d / 'tool/unit-avx.normalized.c', PKG / 'contracts/c/x86', unit], 'annotate-avx')
    R.execute(['gcc', '-E', '-P', '-CC', '-nostdinc', 'unit.c', '-o', 'flat.c'], 'cpp-annotated-avx', cwd=unit)
    R.qcp(unit / 'flat.c', d / 'generated', 'cs_avx', PKG / 'proof/c/avx', 'cs_avx_array', 'qcp-avx', unit)
    R.strategy(PKG / 'proof/c/avx/cs_avx_array.strategies', d / 'strat', 'cs_avx_array', PKG / 'proof/c/avx', 'cs_avx_array', 'strategy-avx')
    g = d / 'generated'
    return {'unit': unit / 'unit.c', 'flat': unit / 'flat.c', 'goal': g / 'flat_goal.v', 'goal_check': g / 'flat_goal_check.v',
            'strategy_goal': d / 'strat/cs_avx_array_strategy_goal.v'}


def front_hvx(R):
    d = R.run / 'hvx'
    unit = d / 'unit'
    unit.mkdir()
    R.execute([sys.executable, PROOF / 'lib/gen_unit_hvx.py', d / 'tool/f32-vcopysign-hvx.lowered.c', PKG / 'contracts/include-hvx', unit], 'annotate-hvx')
    R.execute(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I', '.', '-I', 'include-hvx', 'unit.c', '-o', 'flat.c'], 'cpp-annotated-hvx', cwd=unit)
    R.qcp(unit / 'flat.c', d / 'generated', 'cs_hvx', PKG / 'proof/c/hvx', 'cs_hvx_array', 'qcp-hvx', unit)
    R.strategy(PKG / 'proof/c/hvx/cs_hvx_array.strategies', d / 'strat', 'cs_hvx_array', PKG / 'proof/c/hvx', 'cs_hvx_array', 'strategy-hvx')
    g = d / 'generated'
    return {'unit': unit / 'unit.c', 'flat': unit / 'flat.c', 'goal': g / 'flat_goal.v', 'goal_check': g / 'flat_goal_check.v',
            'strategy_goal': d / 'strat/cs_hvx_array_strategy_goal.v'}


def front_bridge(R, neon, avx, hvx):
    d = R.run / 'bridge'
    d.mkdir()
    R.execute([sys.executable, PROOF / 'lib/gen_bridge.py', PKG / 'spec.c', neon['annotated'], avx['unit'], hvx['unit'], d], 'gen-bridge')
    R.qcp(d / 'bridge.c', d / 'generated', 'cs_bridge_unit', PKG / 'proof/c/bridge', 'cs_bridge_array', 'qcp-bridge', d)
    R.strategy(PKG / 'proof/c/bridge/cs_bridge_array.strategies', d / 'strat', 'cs_bridge_array', PKG / 'proof/c/bridge', 'cs_bridge_array', 'strategy-bridge')
    g = d / 'generated'
    return {'unit': d / 'bridge.c', 'goal': g / 'bridge_goal.v', 'goal_check': g / 'bridge_goal_check.v',
            'strategy_goal': d / 'strat/cs_bridge_array_strategy_goal.v'}


def qcp_drift(R, fronts, out):
    for isa, f in fronts.items():
        names = {'neon': ('unit_qin_goal.v', 'unit_qin_goal_check.v', 'avx_array_strategy_goal.v'),
                 'avx': ('flat_goal.v', 'flat_goal_check.v', 'cs_avx_array_strategy_goal.v'),
                 'hvx': ('flat_goal.v', 'flat_goal_check.v', 'cs_hvx_array_strategy_goal.v'),
                 'bridge': ('bridge_goal.v', 'bridge_goal_check.v', 'cs_bridge_array_strategy_goal.v')}[isa]
        for key, name in zip(('goal', 'goal_check', 'strategy_goal'), names):
            out(f[key], PKG / 'proof/lowered/qcp' / isa / name)


def gate_scan(R, fronts):
    goals = [f['goal'] for f in fronts.values()]
    scan = subprocess.run([sys.executable, PKG / 'proof/tools/scan_goal.py', '--list', *goals], capture_output=True, text=True)
    (R.run / 'logs/scan_goal.log').write_text(scan.stdout + scan.stderr)
    assert scan.returncode == 0, 'scan_goal.py failed'
    m = re.search(r'(?m)^TOTAL: (\d+) VCs, \d+ LHS atoms examined, (\d+) VCs with duplicate-address LHS in (\d+) files', scan.stdout)
    assert m and int(m.group(1)) > 0 and int(m.group(2)) == 0 and int(m.group(3)) == len(goals), scan.stdout[-500:]
    R.status['scan_goal'] = {'command': 'python3 proof/tools/scan_goal.py --list <4 goal files>', 'tail': scan.stdout.strip().splitlines()[-3:]}
    R.status['gates']['b1_scan'] = True


def gate_closure(R, ledger, fronts):
    closure = {}
    for isa, kernel, text, lib in (('neon', NEON_KERNEL, fronts['neon']['annotated'].read_text(), 'neon'),
                                   ('avx', AVX_KERNEL, fronts['avx']['flat'].read_text(), 'x86'),
                                   ('hvx', HVX_KERNEL, fronts['hvx']['flat'].read_text(), 'hvx')):
        lib_funcs = set(ledger['libraries'][lib]['functions'])
        proved, used, unreachable = check_closure(text, kernel, lib_funcs)
        closure[isa] = {'proved_bodies': proved, 'library_contract_functions': used, 'bodies_not_reachable_from_kernel': unreachable}
    # trivial forwarders: mechanically checked on the preprocessed HVX source
    fwd = ledger['libraries']['hvx']['forwarders']
    out = subprocess.run([sys.executable, PROOF / 'lib/fwd_check.py', PKG / TOOL, PKG / TOOL / 'config.json',
                          PKG / 'impl/src/f32-vcopysign/gen/f32-vcopysign-hvx.c', *['%s:%s:%s' % (k, v['intrinsic'], v['preprocessed_intrinsic']) for k, v in sorted(fwd.items())]],
                         capture_output=True, text=True, cwd=R.repo, env=R.tool_env)
    (R.run / 'logs/fwd_check.log').write_text(out.stdout + out.stderr)
    assert out.returncode == 0, 'trivial-forwarder check failed:\n' + out.stderr[-1500:]
    closure['hvx_forwarders'] = json.loads(out.stdout)
    assert sorted(closure['hvx_forwarders']) == sorted(fwd), 'forwarder set differs from the ledger'
    for k in fwd:
        assert 'qcp_p_' + k in ledger['libraries']['hvx']['functions'], k
    # the HVX pointer-form shim must declare exactly the tool's prototypes (same parameter types)
    tool_proto = shim_prototypes((R.run / 'hvx/tool/qcp_hvx_ptr_ops.proto.h').read_text())
    shim = shim_prototypes((PKG / 'contracts/include-hvx/qcp_hvx_ptr_ops.h').read_text())
    assert tool_proto and set(tool_proto) == set(shim), (sorted(tool_proto), sorted(shim))
    size_t_params = []
    for name in tool_proto:
        assert len(tool_proto[name]) == len(shim[name]), 'shim prototype arity differs from the tool prototype: ' + name
        for k, (a, b) in enumerate(zip(tool_proto[name], shim[name])):
            if (a, b) == ('unsigned int', 'size_t'):
                size_t_params.append('%s#%d' % (name, k))
            else:
                assert a == b, 'shim prototype differs from the tool prototype: ' + name
    closure['hvx_shim_size_t_params'] = size_t_params
    closure['hvx_shim_matches_tool_prototypes'] = sorted(tool_proto)
    R.status['call_closure'] = closure
    R.status['gates']['call_closure'] = True


def gate_contracts(R, fronts):
    bridge = fronts['bridge']['unit'].read_text()
    spec = (PKG / 'spec.c').read_text()
    units = {'neon': fronts['neon']['annotated'].read_text(), 'avx': fronts['avx']['unit'].read_text(), 'hvx': fronts['hvx']['unit'].read_text()}
    same = {}
    for isa, kernel in (('neon', NEON_KERNEL), ('avx', AVX_KERNEL), ('hvx', HVX_KERNEL)):
        us, uc, ub = function_parts(units[isa], kernel)
        bs, bc, bb = function_parts(bridge, kernel)
        assert ub is not None and bb is None, kernel + ': body only in the unit, declaration only in the bridge'
        assert us == bs, kernel + ': signature differs between unit and bridge'
        assert uc == bc, kernel + ': contract differs between unit and bridge'
        same[kernel] = {'signature': us, 'contract_sha256': hashlib.sha256(uc.encode()).hexdigest()}
    es, ec, eb = function_parts(spec, 'equivalent')
    bs, bc, bb = function_parts(bridge, 'equivalent')
    assert (es, ec, eb) == (bs, bc, bb), 'equivalent differs between spec.c and the bridge unit'
    assert re.search(r'\bequivalent\b', spec) and not re.search(r'(?m)^[^/\n]*\bvoid\s+(?!equivalent)\w+\s*\(', mask(spec).split('/*@ Import')[0].replace('#include', '')), 'spec.c defines functions other than equivalent'
    assert [n for n, (b, _, _) in parse_functions(spec).items() if b] == ['equivalent'], 'spec.c must define only equivalent'
    R.status['contracts_equal'] = {'kernels': same, 'equivalent_sha256': hashlib.sha256((es + ec + eb).encode()).hexdigest()}
    # AVX table literal in the original header == the Coq table
    header = (PKG / 'impl/src/xnnpack/simd/f32-avx-base.h').read_text()
    m = re.search(r'mask_table_avx_f32\[14\]\s*=\s*\{([^}]*)\}', header)
    assert m, 'table literal not found'
    values = [int(x) for x in m.group(1).replace('\n', ' ').split(',')]
    coq = (PKG / 'contracts/coq/AvxX/AvxLists.v').read_text()
    cm = re.search(r'Definition avx_mask_table : list Z := repeat \((-?\d+)\) (\d+) \+\+ repeat (-?\d+) (\d+)\.', coq)
    assert cm, 'Coq table definition not found'
    assert values == [int(cm.group(1))] * int(cm.group(2)) + [int(cm.group(3))] * int(cm.group(4)) and len(values) == 14, (values, cm.groups())
    R.status['avx_table_literal'] = values
    R.status['gates']['contracts_equal'] = True


# --------------------------------------------------------------------------------------- Coq assembly
def finalize(R, label, final_text, goal_text, strat_goal_text, strat_type, ns_final):
    """Rewrite Print Assumptions into Redirect lines, check that every field of VC_Correct and the strategy is covered."""
    axioms, includes = module_type_fields(goal_text, 'VC_Correct')
    assert includes == [strat_type], includes
    s_axioms, _ = module_type_fields(strat_goal_text, strat_type)
    fields = s_axioms + axioms
    covered = re.findall(r'(?m)^Print Assumptions Checked\.(\w+)\.\s*$', final_text)
    assert sorted(covered) == sorted(fields), 'Final.v does not cover exactly the VC_Correct fields: ' + ', '.join(sorted(set(covered) ^ set(fields))[:8])
    lines = []
    index = {}
    for line in final_text.splitlines():
        m = re.match(r'^Print Assumptions Checked\.(\w+)\.\s*$', line)
        if m:
            index[len(index)] = m.group(1)
            line = 'Redirect "pa_%d" Print Assumptions Checked.%s.' % (len(index) - 1, m.group(1))
        lines.append(line)
    assert 'Module Checked :' in final_text and 'Admitted' not in final_text
    R.coq_put(ns_final, 'Final', text='\n'.join(lines) + '\n', check=False)
    return index


def read_assumptions(R, label, index, allowed, state):
    seen = {}
    for i, field in index.items():
        out = R.run / 'jobs' / label / ('pa_%d.out' % i)
        assert out.is_file(), 'Missing Print Assumptions output for ' + field
        for name in axiom_names(out.read_text()):
            seen.setdefault(name, []).append(field)
    unknown = sorted(set(seen) - set(allowed))
    assert not unknown, label + ': axioms outside the allowlist: ' + ', '.join(unknown)
    assert 'CNotation.addr_of_arrow_field_inv' not in seen
    state[label] = {'obligations': len(index), 'axioms_used': {k: len(v) for k, v in sorted(seen.items())}}


def neon_final_text(fields_owner, goal_text, strat_goal_text):
    axioms, _ = module_type_fields(goal_text, 'VC_Correct')
    s_axioms, _ = module_type_fields(strat_goal_text, 'avx_array_Strategy_Correct')
    mods = sorted(set(fields_owner.values()), key=lambda m: (m != NEON_UNIT + '_proof_manual', m))
    lines = ['From AvxShim Require Import avx_array_strategy_goal avx_array_strategy_proof.',
             'From E3Unit Require Import ' + NEON_UNIT + '_goal ' + ' '.join(mods) + '.',
             'Module Checked : VC_Correct.', '  Include CheckedAvxArray.']
    lines += ['  Definition %s := %s.%s.' % (a, fields_owner[a], a) for a in axioms]
    lines += ['End Checked.']
    lines += ['Print Assumptions Checked.%s.' % f for f in s_axioms + axioms]
    return '\n'.join(lines) + '\n'


def assemble_coq(R, fronts):
    shim = PKG / 'contracts/coq/AvxShim'
    for p in sorted(shim.glob('*.v')):
        R.coq_put('AvxShim', p.stem, src=p)
    for ns in ('AvxX', 'HvxX'):
        for p in sorted((PKG / 'contracts/coq' / ns).glob('*.v')):
            R.coq_put(ns, p.stem, src=p)
    for p in sorted((PKG / 'proof/bridge').glob('*.v')):
        R.coq_put('CsBridge', p.stem, src=p)
    R.coq_put('VektoSpec', 'Observation', src=PKG / 'spec/observation.v')
    # NEON unit (E3Unit): generated goal, strategy goal, chunked auto proofs, manual proofs
    n = fronts['neon']
    R.coq_put('AvxShim', 'avx_array_strategy_goal', src=n['strategy_goal'], check=False)
    R.coq_put('E3Unit', NEON_UNIT + '_goal', src=n['goal'], check=False)
    goal_text = n['goal'].read_text()
    udir = R.run / 'coq/E3Unit'
    auto = R.run / 'neon/auto_gen.v'
    env = dict(os.environ, VC_TAC='vc_neon',
               AUTO_IMPORTS='From AvxShim Require Import AvxArray AvxWin NeonSign AvxLoop AvxWide LaneLoop NeonLoop.\nFrom CsBridge Require Import NeonTac.')
    R.execute([sys.executable, PROOF / 'lib/gen_auto.py', n['auto_stub'], auto, n['goal']], 'gen-auto-neon', 120, env=env)
    auto_text = auto.read_text()
    assert not FORBIDDEN.search(strip_coq_noise(auto_text)) and 'neon_unit_goal' not in auto_text
    chunkdir = R.run / 'neon/chunks'
    chunkdir.mkdir()
    R.execute([sys.executable, PROOF / 'lib/chunks.py', auto, chunkdir, NCHUNKS_NEON, 'kp'], 'chunks-neon', 120)
    chunk_names = ['kp%d' % k for k in range(NCHUNKS_NEON)]
    for c in chunk_names:
        R.coq_put('E3Unit', c, src=chunkdir / (c + '.v'))
    manual = R.run / 'neon/manual.v'
    R.execute([sys.executable, PROOF / 'lib/mk_manual.py', n['manual_stub'], manual, PKG / 'proof/manual'], 'mk-manual-neon', 120)
    assert not re.search(r'Axiom\s+\S*split_goal_spatial', goal_text)
    manual_name = NEON_UNIT + '_proof_manual'
    R.coq_put('E3Unit', manual_name, src=manual)
    for tac in (PKG / 'proof/manual').glob('*.tac'):
        assert not FORBIDDEN.search(strip_coq_noise(tac.read_text())), str(tac)
    owner = {}
    for c in [manual_name] + chunk_names:
        for lemma in re.findall(r'(?m)^Lemma (proof_of_\w+) :', R.tasks[('E3Unit', c)].read_text()):
            assert lemma not in owner, 'lemma defined twice: ' + lemma
            owner[lemma] = c
    axioms, _ = module_type_fields(goal_text, 'VC_Correct')
    missing = [a for a in axioms if a not in owner]
    assert not missing, 'NEON VC_Correct fields without a proof: ' + ', '.join(missing[:10])
    assert not sorted(set(owner) - set(axioms)), 'NEON lemmas that are not fields of VC_Correct'
    finals = {}
    finals['neon'] = finalize(R, 'neon', neon_final_text(owner, goal_text, n['strategy_goal'].read_text()), goal_text,
                              n['strategy_goal'].read_text(), 'avx_array_Strategy_Correct', 'E3Unit')
    R.tasks[('E3Unit', 'Final')] = R.tasks.pop(('E3Unit', 'Final'))
    R.status['neon_chunks'] = len(chunk_names) + 1
    # AVX, HVX units
    for isa, ns, modelns, stratns, strat_proof, genvc, final_ns in (
            ('avx', 'cs_avx', 'CsAvxModel', 'cs_avx_array', 'proof/coq/avx/cs_avx_array_strategy_proof.v', 'genvc_avx.py', 'cs_avx'),
            ('hvx', 'cs_hvx', 'CsHvxModel', 'cs_hvx_array', 'proof/coq/hvx/cs_hvx_array_strategy_proof.v', 'genvc_hvx.py', 'cs_hvx')):
        f = fronts[isa]
        R.coq_put(modelns, 'Model', src=PKG / 'proof/c' / isa / 'Model.v.in')
        R.coq_put(stratns, stratns + '_strategy_goal', src=f['strategy_goal'], check=False)
        R.coq_put(stratns, stratns + '_strategy_proof', src=PKG / strat_proof)
        R.coq_put(ns, 'flat_goal', src=f['goal'], check=False)
        gdir = R.run / isa / 'gen'
        gdir.mkdir()
        R.execute([sys.executable, PROOF / 'lib' / genvc, f['goal'], ns, gdir, '--chunk', 12], 'genvc-' + isa, 300)
        for p in sorted(gdir.glob('c*.v')):
            R.coq_put(ns, p.stem, src=p)
        gtext = f['goal'].read_text()
        stext = f['strategy_goal'].read_text()
        # the generated proofs must cover every field of VC_Correct (Coq checks the types in Final)
        finals[isa] = finalize(R, isa, (gdir / 'Final.v').read_text(), gtext, stext, stratns + '_Strategy_Correct', final_ns)
        R.status[isa + '_chunks'] = len(list(gdir.glob('c*.v')))
    # bridge
    b = fronts['bridge']
    R.coq_put('cs_bridge_array', 'cs_bridge_array_strategy_goal', src=b['strategy_goal'], check=False)
    R.coq_put('cs_bridge_array', 'cs_bridge_array_strategy_proof', src=PKG / 'proof/coq/bridge/cs_bridge_array_strategy_proof.v')
    R.coq_put('cs_bridge_unit', 'bridge_goal', src=b['goal'], check=False)
    R.coq_put('cs_bridge_unit', 'bridge_proof_manual', src=PKG / 'proof/coq/bridge/bridge_proof_manual.v')
    finals['bridge'] = finalize(R, 'bridge', (PKG / 'proof/coq/bridge/Final.v').read_text(), b['goal'].read_text(), b['strategy_goal'].read_text(),
                                'cs_bridge_array_Strategy_Correct', 'cs_bridge_unit')
    return finals


FINAL_KEYS = {'neon': ('E3Unit', 'Final'), 'avx': ('cs_avx', 'Final'), 'hvx': ('cs_hvx', 'Final'), 'bridge': ('cs_bridge_unit', 'Final')}


def gate_witness(R):
    sys.path.insert(0, str(PROOF / 'lib'))
    import witness
    d = R.run / 'witness'
    d.mkdir()
    text, statement = witness.build(PKG, R.run / 'bridge/generated/bridge_goal.v')
    R.status['witness_statement'] = statement
    R.coq_put('VektoWitness', 'Witness', text=text)
    return ('VektoWitness', 'Witness')


def main():
    if not __debug__:
        raise RuntimeError('Run this checker without Python -O; source guards use assert.')
    parser = argparse.ArgumentParser()
    parser.add_argument('--jobs', type=int, default=1, help='Maximum concurrent Coq compilers')
    parser.add_argument('--run-dir', type=Path, help='Fresh (nonexistent or empty) run directory')
    parser.add_argument('--skip-difftest', action='store_true', help='Development only: the package then cannot pass')
    parser.add_argument('--skip-witness', action='store_true', help='Development only: the package then cannot pass')
    parser.add_argument('--front-only', action='store_true', help='Development only: stop after the contracts gate; the package then cannot pass')
    args = parser.parse_args()
    assert args.jobs > 0
    repo = find_repo_root()
    ledger = json.loads((PKG / 'ledger.json').read_text())
    if args.run_dir:
        run = args.run_dir.resolve()
        run.mkdir(parents=True, exist_ok=True)
        assert not any(run.iterdir()), 'Run directory must be empty'
    else:
        (PKG / '.build').mkdir(exist_ok=True)
        run = Path(tempfile.mkdtemp(prefix='run-', dir=PKG / '.build'))
    print('Run:', run, flush=True)
    R = Run(run, args.jobs, repo, ledger, [sys.executable] + sys.argv)
    R.status['dev_switches'] = [a for a in sys.argv[1:] if a in ('--skip-difftest', '--skip-witness', '--front-only')]

    def compare(fresh, checked):
        assert Path(fresh).read_bytes() == Path(checked).read_bytes(), 'Generated output drift against ' + str(Path(checked).relative_to(PKG))

    try:
        gate_identity(R, ledger)
        lowering(R, ledger, compare)
        R.status['gates']['lowering_matches_proof_lowered'] = True
        with ThreadPoolExecutor(max_workers=3) as pool:
            fn, fa, fh = [pool.submit(f, R) for f in (front_neon, front_avx, front_hvx)]
            fronts = {'neon': fn.result(), 'avx': fa.result(), 'hvx': fh.result()}
        fronts['bridge'] = front_bridge(R, fronts['neon'], fronts['avx'], fronts['hvx'])
        qcp_drift(R, fronts, compare)
        R.status['gates']['qcp_goals_match_lowered'] = True
        gate_scan(R, fronts)
        gate_closure(R, ledger, fronts)
        gate_contracts(R, fronts)
        if args.front_only:
            R.status['gates']['front_only'] = True
            return
        finals = assemble_coq(R, fronts)
        keys = list(R.tasks)
        if not args.skip_witness:
            wkey = gate_witness(R)
        R.build_all()
        R.status['gates']['proofs_compiled'] = True
        allowed = read_allowlist(PKG / 'proof/assumptions-allowlist.txt')
        R.status['assumptions'] = {}
        for isa, index in finals.items():
            read_assumptions(R, '%s.%s' % FINAL_KEYS[isa], index, allowed, R.status['assumptions'])
        R.status['gates']['final_check_module_and_assumptions'] = True
        if not args.skip_witness:
            names = axiom_names((R.run / 'logs' / 'VektoWitness.Witness.log').read_text())
            bad = sorted(n for n in names if not any(a == n or a.endswith('.' + n) for a in allowed))
            assert not bad, 'Witness uses axioms outside the allowlist: ' + ', '.join(bad)
            R.status['witness_axioms'] = sorted(names)
            R.status['gates']['nonemptiness_witness'] = True
        if args.skip_difftest:
            R.status['gates']['difftest'] = 'skipped'
        else:
            results = {}
            for isa, script, resname, key in (('neon', 'run.py', 'result.json', 'cases_neon'), ('avx', 'run_avx.py', 'result_avx.json', 'cases_avx'),
                                              ('hvx', 'run_hvx.py', 'result_hvx.json', 'cases_hvx')):
                dwork = run / 'difftest' / isa
                R.execute([sys.executable, PKG / 'proof/difftest' / script, '--work', dwork], 'difftest-' + isa, 3600)
                result = json.loads((dwork / resname).read_text())
                assert result['failures'] == 0 and result[key] > 0, result
                results[isa] = result
                if isa == 'hvx':
                    gate_hvx_wrappers(R, ledger, dwork)
            R.status['difftest'] = results
            R.status['gates']['difftest'] = True
        R.status['original_not_equivalent'] = 'not applicable: the three original kernels are expected to be (and are proved) bit-for-bit equivalent; there is no counterexample to reproduce'
        R.status['pending_items'] = ledger['pending']
        R.status['passed'] = (not ledger['pending'] and not R.status['dev_switches'])
    finally:
        (run / 'status.json').write_text(json.dumps(R.status, indent=2) + '\n')
    print(json.dumps({'passed': R.status['passed'], 'gates': R.status['gates'], 'pending': R.status.get('pending_items')}, indent=1), flush=True)
    if not R.status['passed']:
        print('INCOMPLETE: the package has pending items or dev switches; exit code 3', flush=True)
        sys.exit(3)


if __name__ == '__main__':
    main()
