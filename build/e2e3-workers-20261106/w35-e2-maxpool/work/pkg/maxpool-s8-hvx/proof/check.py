#!/usr/bin/env python3
"""Sole entry point of the maxpool package (A = XNNPACK x86 s8 9p minmax kernel, B = the XNNPACK template instance for HVX: 128-byte vectors).

usage: check.py [--jobs 32] [--run-dir EMPTY_DIR] [--stages s0,s1,...]
       (any other argument, in particular any --update* switch, is refused: exit 2.  --stages makes the run PARTIAL.)

Exit codes: 0 = every gate passed and every stage ran      3 = every gate that ran passed, but the run is PARTIAL (--stages)
            1 = a gate failed or the run crashed             2 = bad command line / run directory not empty
status.json (written into the run directory on every exit path): full command line, cwd, run directory, jobs, partial flag, stages, every gate with its result,
sha256 of check.py / ledger / rule tool, "passed" (true only for a complete run with 0 failed gates).

Everything is rebuilt from scratch in the run directory: no .vo, goal or log of an earlier run is used.
 s0 identity     sha256 of the original x86 source (== ledger == the XNNPACK checkout), the RVV target (frozen), the rule tool, the library tree (SHA256SUMS), the shim
 s1 lowering     gcc -E + rule tool (x86, flags in ledger) and rule tool (HVX, non-preprocessed, flags in ledger) re-run; outputs byte-identical to proof/lowered/
 s2 units        every QCP input (proof/units/*.c): C tokens of the kernel / wrapper functions == tokens of the lowered output (annotations are comments; the only
                 additional statements are the qcp_assume_aligned calls of the R64 side file); the library header of the unit == the vendored library files;
                 the empty definition of XNN_FORCE_REALIZATION in the HVX unit is justified by the XNNPACK definition (empty-template asm, inputs only)
 s3 libraries    library Coq files, model libraries (proof/coq/Mp), observation, structs compiled in dependency order
 s4 strategies   StrategyCheck on both strategy files; goal == stored goal; strategy proofs compiled; Print Assumptions
 s5 units        for each of x86 wrappers, x86 kernel, HVX kernel, spec: gcc -E, QCP, goal byte-identical to proof/coq/units/*/kernel_goal.v, B1 scan, auto + manual
                 proofs compiled, Module VC_Correct instantiated, forbidden text absent, Print Assumptions (every required lemma) only mentions allowlisted axioms
 s6 contracts    kernel contracts: unit == bridge.c == spec unit, wrapper contracts: wrappers unit == kernel unit (token for token, whitespace-only normalisation),
                 plus a mutation self-test
 s7 closure      every function called by a verified body is a verified function of this package or an intrinsic contract of the vendored library
 s8 witness      non-emptiness of `equivalent` (proof/witness/NonEmpty.v compiled; the pure part of the Require of spec.c holds for a concrete call)
 s9 library      the vendored library gate (lib/<version>/gate/run-gates.sh): instruction-level differential tests re-run, Coq data regenerated
 s10 kernels     the original x86 kernel (host) and the HVX target (qemu-hexagon v67 and v73) on the same random inputs: outputs equal
"""
import atexit, concurrent.futures as cf, hashlib, json, os, re, shutil, subprocess, sys, tempfile, threading, time

PKG = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEDGER = json.load(open(os.path.join(PKG, 'ledger.json')))
V = LEDGER['variant']
SG = V == 's8'
START = time.time()
ARGV = list(sys.argv)
CMDLINE = ' '.join([sys.executable] + ARGV)
CHECK_PY = os.path.abspath(__file__)
STATUS = {'written': False}
fails, notes, GATES = [], [], []
LOCK = threading.Lock()
STAGES = ['s0', 's1', 's2', 's3', 's4', 's5', 's6', 's7', 's8', 's9', 's10']


def arg(name, default=None):
    return sys.argv[sys.argv.index(name) + 1] if name in sys.argv else default


def usage_error(msg):
    print('check.py: ' + msg + '\n' + __doc__.split('Exit codes')[0], file=sys.stderr)
    sys.exit(2)


KNOWN = {'--jobs': 1, '--run-dir': 1, '--stages': 1}
i = 1
while i < len(sys.argv):
    a = sys.argv[i]
    if a not in KNOWN:
        usage_error('unknown or forbidden argument %r (formal runs take no --update*/regeneration switch)' % a)
    if i + 1 >= len(sys.argv):
        usage_error('%s needs a value' % a)
    i += 2
SEL = arg('--stages').split(',') if arg('--stages') else list(STAGES)
assert set(SEL) <= set(STAGES + ['s5f']), SEL
PARTIAL = set(SEL) != set(STAGES)   # s5f (flat inputs only, no QCP) is a development stage and makes a run partial
JOBS = int(arg('--jobs', 32))
RD = os.path.abspath(arg('--run-dir') or tempfile.mkdtemp(prefix='maxpool-check-'))
if os.path.exists(RD) and os.listdir(RD):
    usage_error('run directory %s is not empty (every verdict must come from an empty run directory)' % RD)
os.makedirs(RD, exist_ok=True)
LOGS = os.path.join(RD, 'logs')
os.makedirs(LOGS, exist_ok=True)
print('run directory:', RD, flush=True)
print('command line:', CMDLINE, flush=True)
stage_done = {}


def sha(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def write_status(rc, verdict):
    if STATUS['written']:
        return
    STATUS['written'] = True
    passed = rc == 0 and not fails and not PARTIAL and verdict == 'PASS'
    st = {'schema': 'vekto-check-status-v1', 'package': LEDGER['package'], 'command': CMDLINE, 'argv': ARGV, 'cwd': os.getcwd(), 'pkg_dir': PKG, 'run_dir': RD,
          'jobs': JOBS, 'partial': PARTIAL, 'stages_selected': SEL, 'stages_done': stage_done, 'verdict': verdict, 'passed': passed, 'rc': rc,
          'n_gates': len(GATES), 'n_pass': sum(1 for g in GATES if g['ok']), 'n_fail': sum(1 for g in GATES if not g['ok']),
          'failed_gates': [g['name'] for g in GATES if not g['ok']], 'notes': list(notes), 'seconds': round(time.time() - START, 1),
          'check_py_sha256': sha(CHECK_PY), 'ledger_sha256': sha(os.path.join(PKG, 'ledger.json')),
          'rule_tool_sha256': sha(os.path.join(PKG, LEDGER['tools']['rule_tool_dir'], 'rvv_ptr_lower.py')), 'gates': GATES}
    with open(os.path.join(RD, 'status.json'), 'w') as f:
        json.dump(st, f, indent=1)
    print('status.json written: rc=%d passed=%s partial=%s gates=%d fail=%d' % (rc, passed, PARTIAL, len(GATES), len(fails)), flush=True)


def finish(rc, verdict):
    write_status(rc, verdict)
    sys.exit(rc)


atexit.register(lambda: write_status(1, 'CRASH') if not STATUS['written'] else None)


def gate(name, ok, msg=''):
    with LOCK:
        print(('PASS ' if ok else 'FAIL ') + name + (' : ' + str(msg)[:300] if msg and not ok else ''), flush=True)
        GATES.append({'name': name, 'ok': bool(ok), 'msg': str(msg)[:500] if not ok else ''})
        if not ok:
            fails.append(name)
    return ok


def find_up(rel):
    p = PKG
    while True:
        c = os.path.join(p, rel)
        if os.path.exists(c):
            return c
        if os.path.dirname(p) == p:
            return None
        p = os.path.dirname(p)


ENV = os.environ.get('QCP_ENV_EXEC') or find_up('.local/qcp/env-exec.sh')
COQ_FLAGS = os.environ.get('QCP_COQ_FLAGS_JSON') or find_up('.local/qcp/runtime/coq-flags.json')
XNN = find_up('benchmark/XNNPACK')
REPO = os.path.dirname(os.path.dirname(XNN)) if XNN else None
if not (ENV and COQ_FLAGS and XNN):
    usage_error('cannot find the QCP environment (.local/qcp/env-exec.sh), its coq-flags.json or benchmark/XNNPACK above the package; set QCP_ENV_EXEC / QCP_COQ_FLAGS_JSON')
FLAGS = json.load(open(COQ_FLAGS))['flags']
TOOL_DIR = os.path.join(PKG, LEDGER['tools']['rule_tool_dir'])
LIB = os.path.join(PKG, LEDGER['library']['dir'])


def run(cmd, cwd=None, timeout=3600, log=None, env=None):
    cmd = [str(c) for c in cmd]
    e = dict(os.environ, RVV_PTR_LOWER_REPO=REPO)
    if env:
        e.update(env)
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout, env=e)
    if log:
        with open(os.path.join(LOGS, log), 'w') as f:
            f.write('$ ' + ' '.join(cmd) + '\n' + r.stdout + r.stderr + 'rc=%d\n' % r.returncode)
    return r


def coqc(args, cwd, log, timeout=7200, mem=32 << 30):
    return run([ENV, 'prlimit', '--as=%d' % mem, '--'] + FLAGS + args, cwd=cwd, timeout=timeout, log=log)


def strip_c(t):
    return re.sub(r'//[^\n]*|/\*.*?\*/', ' ', t, flags=re.S)


def tokens(t):
    return re.findall(r'[A-Za-z_]\w*|\d+\w*|"[^"]*"|->|<<|>>|[<>=!&|+\-*/%^]=|&&|\|\||\+\+|--|[^\s\w]', strip_c(t))


def allowlist():
    allow = set()
    for line in open(os.path.join(PKG, 'proof/assumptions-allowlist.txt')):
        line = line.split('#')[0].strip()
        if line:
            allow.add(line.split()[0])
    return allow


def axioms_in(text):
    seen = {}
    for b in text.split('Axioms:')[1:]:
        for l in b.split('\n\n')[0].split('\n'):
            m = re.match(r'^(\S+) :', l)
            if m:
                seen[m.group(1)] = seen.get(m.group(1), 0) + 1
    return seen


def check_assumptions(label, text, nblocks):
    seen = axioms_in(text)
    closed = text.count('Closed under the global context')
    extra = sorted(set(seen) - allowlist())
    gate('%s: Print Assumptions only mentions allowlisted axioms (%d distinct, %d blocks, %d closed)' % (label, len(seen), text.count('Axioms:'), closed), not extra, str(extra))
    gate('%s: Print Assumptions has exactly one block per target' % label, text.count('Axioms:') + closed == nblocks, '%d+%d vs %d' % (text.count('Axioms:'), closed, nblocks))
    gate('%s: the forbidden axiom addr_of_arrow_field_inv does not occur' % label, 'addr_of_arrow_field_inv' not in text)


def stage(name):
    return name in SEL


# ================================================================ s0 identity
def s0():
    for key, ent in LEDGER['sources'].items():
        gate('s0 %s source sha256 == ledger' % key, sha(os.path.join(PKG, ent['path'])) == ent['sha256'], ent['path'])
    orig = os.path.join(XNN, LEDGER['sources']['x86']['xnnpack_original'])
    gate('s0 impl/x86 is byte-identical to the XNNPACK original (%s)' % LEDGER['sources']['x86']['xnnpack_original'], sha(os.path.join(PKG, LEDGER['sources']['x86']['path'])) == sha(orig))
    RT = LEDGER['tools']['rule_tool']
    for f in ('rvv_ptr_lower.py', 'config.json'):
        gate('s0 rule tool pinned: %s sha256 == ledger (%s)' % (f, RT['version']), sha(os.path.join(TOOL_DIR, f)) == RT[f + '_sha256'])
    gate('s0 rule tool version string == ledger', ('TOOL_VERSION = "%s"' % RT['version']) in open(os.path.join(TOOL_DIR, 'rvv_ptr_lower.py')).read())
    sums = os.path.join(LIB, 'SHA256SUMS')
    gate('s0 library SHA256SUMS sha256 == ledger (%s)' % LEDGER['library']['version'], sha(sums) == LEDGER['library']['sha256sums_sha256'])
    bad = []
    n = 0
    for line in open(sums):
        line = line.strip()
        if not line:
            continue
        h, f = line.split(None, 1)
        f = f.strip().lstrip('*')
        p = os.path.join(LIB, f)
        n += 1
        if not os.path.exists(p) or sha(p) != h:
            bad.append(f)
    gate('s0 every file of the vendored library matches SHA256SUMS (%d files)' % n, not bad, str(bad[:5]))
    shim = hashlib.sha256()
    for root, _, files in sorted(os.walk(os.path.join(PKG, 'shim/x86'))):
        for f in sorted(files):
            shim.update(f.encode() + sha(os.path.join(root, f)).encode())
    gate('s0 x86 preprocessing shim tree hash == ledger', shim.hexdigest() == LEDGER['lowering']['x86']['shim_tree_sha256'])
    for rel, h in LEDGER['pinned_files'].items():
        gate('s0 pinned file ' + rel, sha(os.path.join(PKG, rel)) == h)


# ================================================================ s1 lowering
LOWERED = {}


def s1():
    L = LEDGER['lowering']
    d = os.path.join(RD, 'lowered/x86')
    os.makedirs(d, exist_ok=True)
    src = os.path.join(PKG, LEDGER['sources']['x86']['path'])
    r = run(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I', os.path.join(PKG, 'shim/x86'), '-I', XNN, src, '-o', os.path.join(d, 'pre.c')], log='gcc-E-x86.log')
    gate('s1 x86: gcc -E of the original source with the shim rc=0', r.returncode == 0, r.stderr[-300:])
    gate('s1 x86: pre.c == stored proof/lowered/x86/pre.c', open(os.path.join(d, 'pre.c')).read() == open(os.path.join(PKG, 'proof/lowered/x86/pre.c')).read())
    r = run([sys.executable, '-I', os.path.join(TOOL_DIR, 'rvv_ptr_lower.py'), os.path.join(d, 'pre.c'), '--out-dir', os.path.join(d, 'out'), '--isa', 'x86'] + L['x86']['flags'],
            log='tool-x86.log')
    gate('s1 x86: rule tool rc=0 (flags %s)' % ' '.join(L['x86']['flags']), r.returncode == 0, r.stderr[-300:])
    for f in ('pre.normalized.c', 'pre.alignments.json', 'pre.lowering.json', 'pre.normalization.json'):
        gate('s1 x86: tool output %s == stored proof/lowered/x86/%s' % (f, f), open(os.path.join(d, 'out', f)).read() == open(os.path.join(PKG, 'proof/lowered/x86', f)).read())
    gate('s1 x86: tool output sha256 (pre.normalized.c) == ledger', sha(os.path.join(d, 'out/pre.normalized.c')) == L['x86']['normalized_sha256'])
    meta = json.load(open(os.path.join(d, 'out/pre.lowering.json')))
    gate('s1 x86: no rejections, tool version == pinned', not meta['rejections'] and meta['tool'] == LEDGER['tools']['rule_tool']['version'])
    LOWERED['x86'] = open(os.path.join(d, 'out/pre.normalized.c')).read()
    LOWERED['x86_alignments'] = json.load(open(os.path.join(d, 'out/pre.alignments.json')))['alignments']
    d = os.path.join(RD, 'lowered/hvx')
    os.makedirs(d, exist_ok=True)
    hsrc = os.path.join(PKG, LEDGER['sources']['hvx']['path'])
    r = run([sys.executable, '-I', os.path.join(TOOL_DIR, 'rvv_ptr_lower.py'), hsrc, '--out-dir', d, '--isa', 'hvx'] + L['hvx']['flags'], log='tool-hvx.log')
    gate('s1 hvx: rule tool rc=0 (flags %s)' % ' '.join(L['hvx']['flags']), r.returncode == 0, r.stderr[-300:])
    names = sorted(os.listdir(os.path.join(PKG, 'proof/lowered/hvx')))
    for f in names:
        gate('s1 hvx: tool output %s == stored proof/lowered/hvx/%s' % (f, f), os.path.exists(os.path.join(d, f)) and open(os.path.join(d, f)).read() == open(os.path.join(PKG, 'proof/lowered/hvx', f)).read())
    gate('s1 hvx: tool produced no file that is not stored', sorted(os.listdir(d)) == names, str(sorted(os.listdir(d))))
    hj = json.load(open(os.path.join(d, [f for f in names if f.endswith('.lowering.json')][0])))
    gate('s1 hvx: tool result records lp64_view (condition VEKTO-M-ilp32) and no rejections, tool version == pinned',
         hj.get('lp64_view', {}).get('enabled') is True and hj['lp64_view'].get('condition') == 'VEKTO-M-ilp32' and not hj['rejections'] and hj['tool'] == LEDGER['tools']['rule_tool']['version'])
    low = [f for f in names if f.endswith('.lowered.c')][0]
    gate('s1 hvx: lowered.c sha256 == ledger', sha(os.path.join(d, low)) == L['hvx']['lowered_sha256'])
    LOWERED['hvx'] = open(os.path.join(d, low)).read()


# ================================================================ s2 unit preparation
def function_text(text, name):
    """the definition of function `name` (from its return type to the closing brace), comments included"""
    m = None
    for m in re.finditer(r'^[ \t]*(?:static[ \t]+inline[ \t]+)?(?:void|int)\s+' + re.escape(name) + r'\s*\(', text, re.M):
        pass
    if not m:
        raise ValueError(name)
    i = m.end()
    depth = 1
    while depth:
        depth += (text[i] == '(') - (text[i] == ')')
        i += 1
    j = i
    while True:
        k = text.find('/*', j) if text[j:].lstrip().startswith('/*') else -1
        s = text[j:].lstrip()
        if s.startswith('/*'):
            j = text.index('*/', text.index('/*', j)) + 2
        else:
            break
    if text[j:].lstrip()[0] != '{':
        raise ValueError('%s: no body' % name)
    j = text.index('{', j)
    depth = 0
    while True:
        depth += (text[j] == '{') - (text[j] == '}')
        j += 1
        if depth == 0:
            break
    return text[m.start():j]


def functions_of(text):
    """names of all function definitions (with body) in a lowered file"""
    return re.findall(r'^[ \t]*(?:static[ \t]+inline[ \t]+)?(?:void|int)\s+(\w+)\s*\([^;{]*\)\s*\{', text, re.M)


def s2():
    x86low = LOWERED['x86']
    names = functions_of(x86low)
    kname = [n for n in names if n.startswith('xnn_%s_maxpool_minmax' % V)][0]
    wnames = [n for n in names if n != kname]
    al = LOWERED['x86_alignments']
    al_tokens = []
    for rec in al:
        al_tokens.append(['qcp_assume_aligned', '(', '&', rec['variable'], '[', '0', ']', ',', str(rec['alignment']), ')', ';'])

    def drop_calls(toks):
        out, i = [], 0
        while i < len(toks):
            hit = next((a for a in al_tokens if toks[i:i + len(a)] == a), None)
            if hit:
                i += len(hit)
            else:
                out.append(toks[i])
                i += 1
        return out
    wun = open(os.path.join(PKG, 'proof/units/x86-wrappers.c')).read()
    kun = open(os.path.join(PKG, 'proof/units/x86-kernel.c')).read()
    for n in wnames:
        gate('s2 x86 wrappers unit: tokens of %s == lowered' % n, drop_calls(tokens(function_text(wun, n))) == tokens(function_text(x86low, n)))
    n_calls = sum(1 for _ in re.finditer(r'qcp_assume_aligned\s*\(\s*&', strip_c(wun)))
    gate('s2 x86 wrappers unit: exactly one qcp_assume_aligned call per alignment record (%d)' % len(al), n_calls == len(al), str(n_calls))
    gate('s2 x86 kernel unit: tokens of %s == lowered' % kname, drop_calls(tokens(function_text(kun, kname))) == tokens(function_text(x86low, kname)))
    gate('s2 x86 kernel unit: no qcp_assume_aligned call in the kernel body', 'qcp_assume_aligned' not in strip_c(function_text(kun, kname)))
    # the kernel unit declares every wrapper without a body (their bodies are proved in the wrappers unit)
    for n in wnames:
        decl = re.search(r'^[ \t]*static[ \t]+inline[ \t]+void\s+' + n + r'\s*\(', kun, re.M)
        gate('s2 x86 kernel unit declares wrapper %s' % n, decl is not None)
    hlow = LOWERED['hvx']
    hk = [n for n in functions_of(hlow) if n.startswith('xnn_%s_maxpool_minmax' % V)][0]
    hu = open(os.path.join(PKG, 'proof/units/hvx-kernel.c')).read()
    gate('s2 HVX unit: tokens of %s == lowered' % hk, tokens(function_text(hu, hk)) == tokens(function_text(hlow, hk)))
    hdr = open(os.path.join(LIB, 'hvx/hvx_wrapper_contracts.h')).read()
    gate('s2 HVX unit starts with the vendored library header hvx_wrapper_contracts.h (byte for byte)', hu.startswith(hdr))
    gate('s2 HVX unit embeds common_contracts_v171.h (qcp_conv_u64_s64) byte for byte', open(os.path.join(LIB, 'common/common_contracts_v171.h')).read() in hu)
    xh = open(os.path.join(LIB, 'x86/x86_contracts.h')).read()
    for u, text in (('x86-wrappers', wun), ('x86-kernel', kun)):
        gate('s2 %s unit embeds the vendored x86_contracts.h and common contracts byte for byte' % u,
             xh in text and open(os.path.join(LIB, 'common/common_contracts.h')).read() in text and open(os.path.join(LIB, 'common/common_contracts_v171.h')).read() in text)
    # the macro XNN_FORCE_REALIZATION stays a macro call in the (non-preprocessed) lowered HVX file; the unit defines it empty
    fr = [l for l in open(os.path.join(XNN, 'src/xnnpack/common.h')).read().split('\n') if l.startswith('#define XNN_FORCE_REALIZATION(x)')]
    gate('s2 HVX: XNN_FORCE_REALIZATION of the XNNPACK checkout is an asm statement with an empty template and one input operand (or empty)',
         fr and all(re.fullmatch(r'#define XNN_FORCE_REALIZATION\(x\)( __asm volatile\(""\s*::"m"\(x\)\);)?', l) for l in fr), str(fr))
    gate('s2 HVX: the unit defines XNN_FORCE_REALIZATION(x) empty and the kernel invokes it exactly on vmin and vmax',
         re.search(r'^#define XNN_FORCE_REALIZATION\(x\)\s*$', hu, re.M) is not None and re.findall(r'XNN_FORCE_REALIZATION\((\w+)\)', function_text(hlow, hk)) == ['vmin', 'vmax'])


# ================================================================ s3 libraries, s4 strategies
CO = os.path.join(RD, 'coq')
LIBS_OK = {}


def coq_sources():
    """(logical prefix, source path, destination dir) of every library file: vendored library files and the model libraries"""
    out = []
    for f in ('X86Base.v', 'X86Lib.v'):
        out.append(('X86Lib', os.path.join(LIB, 'x86', f)))
    for f in ('CommonLib.v', 'CommonLibV171.v', 'FloorModel.v'):
        out.append(('CommonLib', os.path.join(LIB, 'common', f)))
    out.append(('VektoRvv', os.path.join(LIB, 'rvv', 'RvvModel.v')))
    for f in ('HvxModel.v', 'HvxMem.v', 'HvxViews.v', 'HvxExt.v', 'HvxWrap.v', 'HvxStructModel.v'):
        out.append(('HvxLib', os.path.join(LIB, 'hvx', 'coq', f)))
    out.append(('Spec', os.path.join(PKG, 'spec/observation.v')))
    for f in sorted(os.listdir(os.path.join(PKG, 'proof/coq/Mp'))):
        out.append(('Mp', os.path.join(PKG, 'proof/coq/Mp', f)))
    return out


def lib_flags():
    return ['-Q', os.path.join(CO, 'X86Lib'), 'X86Lib', '-Q', os.path.join(CO, 'CommonLib'), 'CommonLib', '-Q', os.path.join(CO, 'VektoRvv'), 'VektoRvv',
            '-Q', os.path.join(CO, 'Spec'), 'Spec', '-Q', os.path.join(CO, 'Mp'), 'Mp', '-Q', os.path.join(CO, 'HvxLib'), 'HvxLib']


def s3():
    srcs = coq_sources()
    paths = {}
    for pre, p in srcs:
        d = os.path.join(CO, pre)
        os.makedirs(d, exist_ok=True)
        dst = os.path.join(d, 'Observation.v' if pre == 'Spec' else os.path.basename(p))
        shutil.copy(p, dst)
        os.chmod(dst, 0o644)
        paths[(pre, os.path.splitext(os.path.basename(dst))[0])] = dst
    gate('s3 forbidden text (Axiom/Admitted/Parameter/admit) absent from the model libraries and observation.v (section Hypotheses are discharged at the end of their section)',
         not [p for (pre, n), p in paths.items() if pre in ('Mp', 'Spec') and re.search(r'\b(Axiom|Admitted|Parameter|admit)\b', re.sub(r'\(\*.*?\*\)', ' ', open(p).read(), flags=re.S))])
    dep = {}
    for key, p in paths.items():
        t = re.sub(r'\(\*.*?\*\)', ' ', open(p).read(), flags=re.S)
        ds = set()
        for m in re.finditer(r'From\s+(\w+)\s+Require\s+(?:Import|Export)?\s*([^.]*)\.', t):
            for n in m.group(2).split():
                if (m.group(1), n) in paths:
                    ds.add((m.group(1), n))
        for m in re.finditer(r'Require\s+(?:Import|Export)?\s*((?:Mp|Spec|VektoRvv|X86Lib|CommonLib|HvxLib)\.\w+(?:\s+(?:Mp|Spec|VektoRvv|X86Lib|CommonLib|HvxLib)\.\w+)*)\.', t):
            for n in m.group(1).split():
                a, b = n.split('.', 1)
                if (a, b) in paths:
                    ds.add((a, b))
        dep[key] = ds - {key}
    level = {}

    def lv(k):
        if k not in level:
            level[k] = 1 + max([lv(d) for d in dep[k]] or [-1])
        return level[k]
    for k in dep:
        lv(k)
    ok = True
    for L in range(max(level.values()) + 1):
        batch = [k for k in dep if level[k] == L]
        with cf.ThreadPoolExecutor(min(JOBS, len(batch))) as ex:
            futs = {k: ex.submit(coqc, lib_flags() + [os.path.basename(paths[k])], os.path.dirname(paths[k]), 'lib-%s-%s.log' % k) for k in batch}
            for k, f in futs.items():
                r = f.result()
                ok &= gate('s3 coqc %s/%s.v' % k, r.returncode == 0, (r.stdout + r.stderr)[-300:])
    LIBS_OK['ok'] = ok
    return ok


def s4():
    ok = True
    for isa in ('spec', 'hvx', 'x86'):
        d = os.path.join(RD, 'strat', isa)
        out = os.path.join(d, 'out')
        os.makedirs(out, exist_ok=True)
        for f in ('mp_arrays.strategies', 'mp_arrays_def.h'):
            shutil.copy(os.path.join(PKG, 'proof/strat', isa, f), d)
        r = run([ENV, 'StrategyCheck', '--arch=64', '--endian=little', '--no-exec-info', '--input-file=' + os.path.join(d, 'mp_arrays.strategies'),
                 '--coq-output-dir=' + out, '--coq-logic-path=MpStrat'], cwd=d, log='strategycheck-%s.log' % isa)
        gate('s4 %s: StrategyCheck rc=0' % isa, r.returncode == 0, r.stderr[-300:])
        gate('s4 %s: strategy goal == stored proof/coq/strat/%s/mp_arrays_strategy_goal.v' % (isa, isa),
             open(os.path.join(out, 'mp_arrays_strategy_goal.v')).read() == open(os.path.join(PKG, 'proof/coq/strat', isa, 'mp_arrays_strategy_goal.v')).read())
        b1_scan('s4 %s strategies' % isa, os.path.join(out, 'mp_arrays_strategy_goal.v'), 'scan-strat-%s.log' % isa)
        for f in ('mp_arrays_strategy_proof.v',):
            shutil.copy(os.path.join(PKG, 'proof/coq/strat', isa, f), out)
        gate('s4 %s: strategy proof has no Admitted/Axiom' % isa, not re.search(r'\b(Axiom|Admitted|Parameter|admit)\b', re.sub(r'\(\*.*?\*\)', ' ', open(os.path.join(out, 'mp_arrays_strategy_proof.v')).read(), flags=re.S)))
        fl = lib_flags() + ['-Q', out, 'MpStrat']
        for f in ('mp_arrays_strategy_goal', 'mp_arrays_strategy_proof'):
            r = coqc(fl + [f + '.v'], out, 'strat-%s-%s.log' % (isa, f))
            ok &= gate('s4 %s: coqc %s.v' % (isa, f), r.returncode == 0, (r.stdout + r.stderr)[-300:])
        shutil.copy(os.path.join(PKG, 'proof/coq/strat', isa, 'mp_arrays_strategy_goal_check.v'), out)
        chk = open(os.path.join(out, 'mp_arrays_strategy_goal_check.v')).read()
        r = coqc(fl + ['mp_arrays_strategy_goal_check.v'], out, 'strat-%s-check.log' % isa)
        ok &= gate('s4 %s: strategy module check compiles' % isa, r.returncode == 0, (r.stdout + r.stderr)[-300:])
    return ok


def b1_scan(label, path, logname):
    r = run([sys.executable, '-I', os.path.join(PKG, 'proof/lib/scan_goal.py'), path], log=logname)
    return gate('%s: B1 scan (%s): no VC with a duplicate-address LHS' % (label, os.path.basename(path)),
                r.returncode == 0 and re.search(r'TOTAL: \d+ VCs, \d+ LHS atoms examined, 0 VCs with duplicate-address LHS', r.stdout) is not None, r.stdout.strip()[-200:])


# ================================================================ s5 units
UNITS = [('x86-wrappers', 'x86'), ('x86-kernel', 'x86'), ('hvx-kernel', 'hvx'), ('spec', 'spec')]
FLAT = {}


def unit_input(name):
    """the QCP input text of a unit, before preprocessing"""
    if name == 'spec':
        d = os.path.join(RD, 'units', name, 'src')
        os.makedirs(os.path.join(d, 'proof/bridge'), exist_ok=True)
        shutil.copy(os.path.join(PKG, 'spec.c'), d)
        shutil.copy(os.path.join(PKG, 'proof/bridge/bridge.c'), os.path.join(d, 'proof/bridge/bridge.c'))
        return os.path.join(d, 'spec.c'), d
    return os.path.join(PKG, 'proof/units/%s.c' % name), None


def logic_of(name):
    if name == 'x86-wrappers':
        return 'MpX86%s' % V
    if name == 'x86-kernel':
        return 'MpX86%sk' % V
    if name == 'hvx-kernel':
        return 'MpHvx%sk' % V.capitalize()
    return 'MpEqHvx%s' % V


def unit_flags(name, isa, d):
    f = lib_flags()
    f += ['-Q', os.path.join(RD, 'strat', isa, 'out'), 'MpStrat', '-Q', d, logic_of(name)]
    return f


def make_flat(name):
    """the preprocessed QCP input of a unit (spec unit: spec.c + bridge.c; the HVX unit includes the library headers of lib/<version>/hvx)"""
    d = os.path.join(RD, 'units', name)
    os.makedirs(d, exist_ok=True)
    src, inc = unit_input(name)
    flat_in = os.path.join(d, 'kernel_in.c')
    if name == 'spec':
        r = run(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I', inc, src, '-o', flat_in], log='gcc-E-%s.log' % name)
        gate('s5 %s: gcc -E of spec.c + bridge.c rc=0' % name, r.returncode == 0, r.stderr[-300:])
    elif name == 'hvx-kernel':
        r = run(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I', os.path.join(LIB, 'hvx'), src, '-o', flat_in], log='gcc-E-%s.log' % name)
        gate('s5 %s: gcc -E of the unit rc=0' % name, r.returncode == 0, r.stderr[-300:])
    else:
        r = run(['gcc', '-E', '-P', '-CC', '-nostdinc', src, '-o', flat_in], log='gcc-E-%s.log' % name)
        gate('s5 %s: gcc -E of the unit rc=0' % name, r.returncode == 0, r.stderr[-300:])
    flat = os.path.join(d, 'flat')
    os.makedirs(flat, exist_ok=True)
    shutil.copy(flat_in, os.path.join(flat, 'kernel.c'))
    FLAT[name] = os.path.join(flat, 'kernel.c')
    return FLAT[name]


def s5f():
    for n, _ in UNITS:
        make_flat(n)


def s5_unit(name, isa):
    lp = logic_of(name)
    d = os.path.join(RD, 'units', name)
    os.makedirs(d, exist_ok=True)
    make_flat(name)
    flat = os.path.dirname(FLAT[name])
    gen = os.path.join(d, 'gen')
    os.makedirs(gen, exist_ok=True)
    sl = os.path.join(PKG, 'proof/strat', isa)
    r = run([ENV, 'prlimit', '--as=%d' % (64 << 30), '--', 'qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info', '--input-file=' + os.path.join(flat, 'kernel.c'),
             '--coq-output-dir=' + gen, '--coq-logic-path=' + lp, '-slp', sl, 'MpStrat'], cwd=flat, timeout=14400, log='qcp-%s.log' % name)
    if not gate('s5 %s: qcp symbolic execution rc=0' % name, r.returncode == 0 and 'Successfully finished symbolic execution' in r.stdout + r.stderr, (r.stdout + r.stderr)[-300:]):
        return False
    stored = os.path.join(PKG, 'proof/coq/units', name)
    gate('s5 %s: regenerated kernel_goal.v == stored proof/coq/units/%s/kernel_goal.v (byte for byte)' % (name, name), sha(os.path.join(gen, 'kernel_goal.v')) == sha(os.path.join(stored, 'kernel_goal.v')))
    gate('s5 %s: kernel_goal.v sha256 == ledger' % name, sha(os.path.join(gen, 'kernel_goal.v')) == LEDGER['units'][name]['goal_sha256'])
    b1_scan('s5 %s' % name, os.path.join(gen, 'kernel_goal.v'), 'scan-%s.log' % name)
    pdir = os.path.join(d, 'proof')
    os.makedirs(pdir, exist_ok=True)
    for f in ('kernel_goal.v', 'kernel_proof_auto.v', 'kernel_proof_manual.v', 'kernel_goal_check.v'):
        shutil.copy(os.path.join(stored, f), pdir)
    shutil.copy(os.path.join(gen, 'kernel_goal.v'), pdir)          # the regenerated goal (identical to the stored one, checked above)
    G = open(os.path.join(pdir, 'kernel_goal.v')).read()
    need = re.findall(r'Axiom (proof_of_\S+) :', G[G.index('Module Type VC_Correct'):])
    for f in ('kernel_proof_auto.v', 'kernel_proof_manual.v'):
        t = re.sub(r'\(\*.*?\*\)', ' ', open(os.path.join(pdir, f)).read(), flags=re.S)
        bad = re.findall(r'\b(Axiom|Admitted|Parameter|Hypothesis|admit)\b', t)
        ab = re.findall(r'Lemma (proof_of_\S+) : \S+\.\s*Proof\. Abort\.', t)
        gate('s5 %s: %s has no Axiom/Admitted/Parameter/admit; Abort only for split_goal lemmas' % (name, f), not bad and all('split_goal' in a for a in ab), str(bad[:3]))
    have = set(re.findall(r'Lemma (proof_of_\S+) :', open(os.path.join(pdir, 'kernel_proof_auto.v')).read() + open(os.path.join(pdir, 'kernel_proof_manual.v')).read()))
    gate('s5 %s: every required VC lemma (%d) is stated in the proof files, none is missing' % (name, len(need)), set(need) <= have, str(sorted(set(need) - have)[:3]))
    fl = unit_flags(name, isa, pdir)
    ok = True
    for f in ('kernel_goal', 'kernel_proof_auto', 'kernel_proof_manual', 'kernel_goal_check'):
        r = coqc(fl + [f + '.v'], pdir, 'coqc-%s-%s.log' % (name, f))
        ok &= gate('s5 %s: coqc %s.v (Module VC_Correctness : VC_Correct instantiated by the proofs)' % (name, f) if f == 'kernel_goal_check' else 's5 %s: coqc %s.v' % (name, f),
                   r.returncode == 0, (r.stdout + r.stderr)[-400:])
        if r.returncode:
            return False
    chk = open(os.path.join(pdir, 'kernel_goal_check.v')).read()
    open(os.path.join(pdir, 'check_assumptions.v'), 'w').write(chk + '\n' + ''.join('Print Assumptions VC_Correctness.%s.\n' % n for n in need))
    r = coqc(fl + ['check_assumptions.v'], pdir, 'coqc-%s-assumptions.log' % name)
    gate('s5 %s: coqc check_assumptions.v' % name, r.returncode == 0, (r.stdout + r.stderr)[-300:])
    if r.returncode == 0:
        check_assumptions('s5 %s' % name, r.stdout, len(need))
    return ok


def s5():
    if not LIBS_OK.get('ok'):
        gate('s5 needs s3 and s4 in the same run', False, 'run s3,s4 first')
        return False
    with cf.ThreadPoolExecutor(min(JOBS, len(UNITS))) as ex:
        futs = {n: ex.submit(s5_unit, n, isa) for n, isa in UNITS}
        res = [f.result() for f in futs.values()]
        return all(res)


# ================================================================ s6 contracts
def s6():
    sys.path.insert(0, os.path.join(PKG, 'proof/lib'))
    import contract_eq as C
    if not all(n in FLAT for n, _ in UNITS):
        gate('s6 needs the QCP inputs of s5 in the same run', False, 'run s5 first')
        return False
    bridge = open(os.path.join(PKG, 'proof/bridge/bridge.c')).read()
    xk = 'xnn_%s_maxpool_minmax_ukernel_9p__%s_u16' % (V, 'sse41' if SG else 'sse2')
    rk = 'xnn_%s_maxpool_minmax_ukernel_9p__hvx_u128' % V
    spec = open(FLAT['spec']).read()
    ru = open(FLAT['hvx-kernel']).read()
    for name, unit_txt, term in ((xk, open(FLAT['x86-kernel']).read(), '{'), (rk, ru, '{')):
        cs, ts = C.extract(spec, name)
        ck, tk = C.extract(unit_txt, name)
        cb, tb = C.extract(bridge, name)
        gate('s6 %s: bridge.c contract == spec unit contract (name, signature, With/Require/Ensure)' % name, C.equal(cb, cs) and tb == ts == ';', 'terminators %r %r' % (tb, ts))
        gate('s6 %s: kernel-proof contract == spec/bridge contract, token for token (whitespace-only normalisation)' % name, C.equal(ck, cs) and tk == term, 'strict=%s' % C.equal(ck, cs))
    # wrappers: contract in the wrappers unit (definition) == contract in the kernel unit (declaration)
    wun, kun = open(FLAT['x86-wrappers']).read(), open(FLAT['x86-kernel']).read()
    wn = [n for n in functions_of(LOWERED['x86']) if not n.startswith('xnn_%s_maxpool_minmax' % V)]
    for n in wn:
        cw, tw = C.extract(wun, n)
        ck, tk = C.extract(kun, n)
        gate('s6 wrapper %s: wrappers-unit contract == kernel-unit declaration contract' % n, C.equal(cw, ck) and tw == '{' and tk in ';{', '%s %s' % (tw, tk))
    # mutation self-test on the kernel contracts: every single-edit mutant (digit, comparison, function name, Ensure function, With variable, signature const, ctx predicate)
    # must make the comparison fail; a whitespace-only edit must keep it equal
    def mutants(text, name):
        s0, k0, _ = C._locate(text, name)
        c = text[s0:k0]
        p = c.index('/*@')
        rq, en = c.index('Require'), c.index('Ensure')
        out = []

        def at(desc, pos, old, new):
            assert c[pos:pos + len(old)] == old, (desc, c[pos:pos + len(old)])
            out.append((desc, text[:s0 + pos] + new + text[s0 + pos + len(old):]))
        d = re.search(r'\d', c[rq:])
        at('digit in Require', rq + d.start(), d.group(0), str((int(d.group(0)) + 1) % 10))
        o = re.search(r'<=', c[rq:])
        at('<= -> < in Require', rq + o.start(), '<=', '< ')
        n = c.index(name)
        at('function name', n + len(name) - 1, name[-1], 'x' if name[-1] != 'x' else 'y')
        e = c.index('mp_runz', en)
        at('Ensure: mp_runz', e + 6, 'z', 'y')
        w = re.search(r'\((\w+) : ', c[:rq])
        at('With variable renamed', w.start() + 1, w.group(1), 'Q' * len(w.group(1)))
        cq = c.index('const', 0, p)
        at('signature: const', cq, 'const', 'cons_')
        x = re.search(r'mp_ctxu?\(', c[rq:])
        at('ctx predicate', rq + x.start() + 3, 'ctx', 'ctw')
        return out
    n_mut, und = 0, []
    spec = open(FLAT['spec']).read()
    for name, unit_txt in ((xk, open(FLAT['x86-kernel']).read()), (rk, open(FLAT['hvx-kernel']).read())):
        base_s = C.extract(spec, name)[0]
        base_u = C.extract(unit_txt, name)[0]
        for side, text, other in (('spec', spec, base_u), ('unit', unit_txt, base_s)):
            for desc, mut in mutants(text, name):
                n_mut += 1
                try:
                    differs = not C.equal(C.extract(mut, name)[0], other)
                except ValueError:
                    differs = True
                if not differs:
                    und.append('%s %s: %s' % (name, side, desc))
    gate('s6 mutation self-test: all %d single-edit mutants of the kernel contracts are rejected' % n_mut, not und and n_mut == 28, str(und))
    s0_, k0_, _ = C._locate(spec, xk)
    ws = spec[:s0_] + re.sub(r' && ', '  &&\n   ', spec[s0_:k0_], count=2) + spec[k0_:]
    gate('s6 whitespace-only edit of a contract is still accepted (positive control)', ws != spec and C.equal(C.extract(ws, xk)[0], C.extract(open(FLAT['x86-kernel']).read(), xk)[0]))
    return True


def contract_names(text):
    """names of the functions that have a `/*@ ... */` contract right after their parameter list (declarations at the start of a line)"""
    out = set()
    for m in re.finditer(r'^[A-Za-z_][\w \t\*]*?\b(\w+)\s*\(', text, re.M):
        i, depth = m.end(), 1
        while depth and i < len(text):
            depth += (text[i] == '(') - (text[i] == ')')
            i += 1
        if text[i:].lstrip().startswith('/*@'):
            out.add(m.group(1))
    return out


# ================================================================ s7 closure
def s7():
    lib_names = set()
    for rel in ('x86/x86_contracts.h', 'common/common_contracts.h', 'common/common_contracts_v171.h', 'hvx/hvx_contracts.h', 'hvx/hvx_wrapper_contracts.h'):
        lib_names |= contract_names(open(os.path.join(LIB, rel)).read())
    x86low, rlow = LOWERED['x86'], LOWERED['hvx']
    xnames = functions_of(x86low)
    kx = [n for n in xnames if n.startswith('xnn_%s_maxpool_minmax' % V)][0]
    kr = [n for n in functions_of(rlow) if n.startswith('xnn_%s_maxpool_minmax' % V)][0]
    proven = set(xnames) | {kr, 'equivalent'}
    skip = {'if', 'for', 'while', 'switch', 'return', 'sizeof', 'qcp_assert', 'qcp_assume_aligned'}

    def calls(fn_text):
        body = strip_c(fn_text)
        body = body[body.index('{'):]
        return set(re.findall(r'\b([A-Za-z_]\w*)\s*\(', body)) - skip
    for u, text, names in (('x86 wrappers', open(FLAT['x86-wrappers']).read(), [n for n in xnames if n != kx]), ('x86 kernel', open(FLAT['x86-kernel']).read(), [kx]),
                           ('hvx', open(FLAT['hvx-kernel']).read(), [kr]), ('spec', open(FLAT['spec']).read(), ['equivalent'])):
        for n in names:
            cs = calls(function_text(text, n))
            ext = sorted(c for c in cs if c not in proven and c not in lib_names and not c.startswith('qcp_'))
            gate('s7 closure: every function called by %s (%s) is verified in this package or an intrinsic contract of the library' % (n, u), not ext, str(ext))
            qc = sorted(c for c in cs if c.startswith('qcp') and c not in lib_names and c not in proven)
            gate('s7 closure: every qcp_* function called by %s (%s) has a contract in the vendored library' % (n, u), not qc, str(qc))
    return True


# ================================================================ s8 witness
def s8():
    sys.path.insert(0, os.path.join(PKG, 'proof/lib'))
    import witness_gen
    spec = open(os.path.join(PKG, 'spec.c')).read()
    t = open(os.path.join(PKG, 'proof/witness/NonEmpty.v')).read()
    gate('s8 witness proof has no Axiom/Admitted/Parameter', not re.search(r'\b(Axiom|Admitted|Parameter|admit)\b', re.sub(r'\(\*.*?\*\)', ' ', t, flags=re.S)))
    hdr = 'From Coq Require Import ZArith List.\nFrom AUXLib Require Import ListLib.\nFrom Mp Require Import MpModel MpModel2.\nLocal Open Scope Z_scope.\n'
    d = os.path.join(RD, 'witness', 'hvx')
    os.makedirs(d, exist_ok=True)
    stmt = witness_gen.witness_statement(spec, 0)
    open(os.path.join(d, 'Stmt.v'), 'w').write(hdr + stmt)
    shutil.copy(os.path.join(PKG, 'proof/witness/NonEmpty.v'), d)
    fl = lib_flags() + ['-Q', d, 'Witness']
    ok = True
    for f in ('Stmt.v', 'NonEmpty.v'):
        r = coqc(fl + [f], d, 'witness-%s.log' % f)
        ok &= gate('s8: coqc %s' % f, r.returncode == 0, (r.stdout + r.stderr)[-400:])
    if ok:
        check_assumptions('s8 witness', r.stdout, 1)
    gate('s8 the generated statement covers every pure conjunct of the Require of spec.c (%d) and the pairwise disjointness of the heap extents' % LEDGER['witness']['n_conjuncts'],
         witness_gen.witness_statement(spec, 32).count('/\\') + 1 == LEDGER['witness']['n_statement_conjuncts'])


# ================================================================ s9 library gates
def s9():
    depth = len(os.path.relpath(RD, REPO).split(os.sep))
    gate('s9 run directory is at most 5 levels below the repository root (the vendored HVX difftest of the library searches 12 directory levels upward for the emulator tools): %d' % depth,
         depth <= 5 and not os.path.relpath(RD, REPO).startswith('..'), RD)
    rd = os.path.join(RD, 'libgate')
    lc = os.path.join(RD, 'libcopy', os.path.basename(LIB))
    shutil.copytree(LIB, lc)                       # a writable copy: the gate compiles in place
    run(['chmod', '-R', 'u+w', lc])
    r = run(['bash', os.path.join(lc, 'gate/run-gates.sh'), lc, rd, REPO], timeout=14400, log='library-gates.log')
    rc = open(os.path.join(rd, 'rc.txt')).read().strip() if os.path.exists(os.path.join(rd, 'rc.txt')) else 'missing'
    gate('s9 vendored library gate (run-gates.sh: instruction-level difftests re-run, Coq data regenerated) rc=0: %s' % rc, r.returncode == 0, (r.stdout + r.stderr)[-300:] + ' ' + rc)
    for sub, key, good in (('x86', 'result', 'PASS'), ('common', 'rc', 0), ('common170', 'rc', 0), ('common171', 'rc', 0), ('rvvhvx', 'ok', True)):
        p = os.path.join(rd, sub, 'status.json')
        gate('s9 library gate %s: status.json %s == %r' % (sub, key, good), os.path.exists(p) and json.load(open(p)).get(key) == good, p)


# ================================================================ s10 kernels
def s10():
    dt = os.path.join(PKG, 'difftest/maxpool_dt.c')
    d = os.path.join(RD, 'kernels')
    os.makedirs(d, exist_ok=True)
    tools = find_up('research/sol-pipeline-comparison-20261030/tools')
    if not tools:
        gate('s10 emulator tools found', False)
        return
    stub = os.path.join(TOOL_DIR, 'stub-include')
    gate('s10 stub-include/pthreadpool.h sha256 == ledger', sha(os.path.join(stub, 'pthreadpool.h')) == LEDGER['tools']['stub_pthreadpool_h_sha256'])
    gate('s10 difftest driver sha256 == ledger', sha(dt) == LEDGER['pinned_files']['difftest/maxpool_dt.c'])
    env = dict(ZIG_GLOBAL_CACHE_DIR=os.path.join(d, 'zig-g'), ZIG_LOCAL_CACHE_DIR=os.path.join(d, 'zig-l'))
    xs, hs = os.path.join(PKG, LEDGER['sources']['x86']['path']), os.path.join(PKG, LEDGER['sources']['hvx']['path'])
    kx = 'xnn_%s_maxpool_minmax_ukernel_9p__%s_u16' % (V, 'sse41' if SG else 'sse2')
    kh = 'xnn_%s_maxpool_minmax_ukernel_9p__hvx_u128' % V
    flag = '-msse4.1' if SG else '-msse2'
    assert 'sse4_1' in open('/proc/cpuinfo').read() or not SG
    r = run(['gcc', '-O2', flag, '-I', XNN, '-I', stub, '-DKERNEL=' + kx, '-DSG=%d' % (1 if SG else 0), dt, xs, '-o', os.path.join(d, 'x86')], log='kdt-build-x86.log')
    gate('s10 build the original x86 kernel + driver (host, %s)' % flag, r.returncode == 0, r.stderr[-300:])
    r2 = run([os.path.join(tools, 'ziglang/zig'), 'cc', '-target', 'hexagon-linux-musl', '-mcpu=hexagonv67+hvxv68+hvx_length128b', '-O2', '-static', '-I', XNN, '-I', stub, '-DKERNEL=' + kh,
              '-DSG=%d' % (1 if SG else 0), dt, hs, '-o', os.path.join(d, 'hvx')], env=env, log='kdt-build-hvx.log')
    gate('s10 build the HVX target + driver (hexagon-linux-musl, hexagonv67+hvxv68, 128-byte vectors)', r2.returncode == 0, r2.stderr[-300:])
    if r.returncode or r2.returncode:
        return
    ref = run([os.path.join(d, 'x86')], log='kdt-run-x86.log').stdout
    last = ref.strip().splitlines()[-1]
    gate('s10 original x86 kernel vs the scalar reference of the model: %s' % last, re.fullmatch(r'TOTAL (\d+) BAD 0', last) is not None and int(last.split()[1]) >= 1000, last)
    q11 = os.path.join(tools, 'qemu-11.1.3-dl/x/usr/bin/qemu-hexagon')
    for label, cmd in (('qemu 7.2 v67', [os.path.join(tools, 'qemu-hexagon-static'), '-cpu', 'v67']), ('qemu 11.1.3 v68', [q11, '-cpu', 'v68']), ('qemu 11.1.3 v73', [q11, '-cpu', 'v73'])):
        out = run(cmd + [os.path.join(d, 'hvx')], log='kdt-run-hvx-%s.log' % label.replace(' ', '_')).stdout
        gate('s10 HVX target (%s): per-case output hashes identical to the original x86 kernel (%s)' % (label, out.strip().splitlines()[-1] if out.strip() else 'no output'), out == ref, 'differs')


STAGE_FN = {'s5f': s5f, 's0': s0, 's1': s1, 's2': s2, 's3': s3, 's4': s4, 's5': s5, 's6': s6, 's7': s7, 's8': s8, 's9': s9, 's10': s10}
DEPS = {'s2': ['s1'], 's5': ['s1', 's3', 's4'], 's6': ['s1', 's5|s5f'], 's7': ['s1', 's5|s5f']}
if JOBS != 32:
    gate('G0 --jobs 32 (user policy)', False, str(JOBS))
for st in ['s5f'] + STAGES:
    if st not in SEL:
        continue
    for dep in DEPS.get(st, []):
        if not any(x in SEL for x in dep.split('|')):
            usage_error('stage %s needs stage %s in the same run' % (st, dep))
    t0 = time.time()
    n0 = len(fails)
    try:
        STAGE_FN[st]()
        stage_done[st] = {'seconds': round(time.time() - t0, 1), 'failed_gates': len(fails) - n0}
    except Exception as e:  # a crash of a stage is a failure, not a pass
        import traceback
        traceback.print_exc()
        gate('%s crashed: %r' % (st, e), False)
        stage_done[st] = {'crashed': repr(e)}
print()
for n in notes:
    print('NOTE ' + n)
if fails:
    print('RESULT: FAIL (%d gate(s)): %s' % (len(fails), '; '.join(fails[:20])))
    finish(1, 'FAIL')
if PARTIAL:
    print('RESULT: PARTIAL RUN (stages %s): every gate that ran passed, but this is NOT a verdict (status.json partial=true, passed=false) -> exit 3' % ','.join(SEL))
    finish(3, 'PARTIAL')
print('RESULT: PASS')
finish(0, 'PASS')
