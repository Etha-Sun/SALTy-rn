#!/usr/bin/env python3
"""check.py: the single entry point of the x86 unified contract library.
  python3 lib/x86/check.py --jobs 32 --run-dir <EMPTY dir>
Gates (all re-run from scratch in the run dir; nothing is read from historical outputs):
  G0  environment record (compilers, coqc, qcp, CPU flags) and the full command line (status.json)
  G1  the generated library files (X86Lib.v, x86_contracts.h) are byte-identical to the checked-in ones
      (regenerated from tools/ops.py + tools/gen_lib.py)
  G1b backward compatibility with the published v1.6.6 baseline (x86/baseline-v166): no baseline line of the Coq files changed, every baseline
      declaration block verbatim in the new header under every v1.6.6 memory-variant configuration (tools/compat_check.py)
  G2  Coq: X86Base.v, X86Range.v, X86Lib.v, Xtac.v compile
  G3  QCP front end parses x86_contracts.h in both memory-variant configurations and the generated goal compiles against X86Lib
  G4  differential test of every register-level intrinsic: C harness on the real instructions (gcc/clang x -O0/-O2/-O3, several call
      contexts), Coq data files regenerated, every library function proved equal to / inside the relation of ALL observed outputs
  G5  differential test of the memory intrinsics (guard-page harness, frame check) -- same method
  G6  differential test of the common helpers (ORIGINAL unaligned_store_u16/u32 bodies executed)
  G7  negative control: a corrupted datum must make the Coq check FAIL
  G8  cross-check lemmas (every package's named functions vs the library): compile; PENDING.json lists the open items
  G9  Print Assumptions of every checked lemma: only whitelisted axioms; addr_of_arrow_field_inv forbidden; no Admitted/Axiom/Parameter text
  G10 coverage: every library intrinsic has differential observations
Exit code: 0 everything passed and no pending cross-check items; 3 all gates passed but cross-check items are PENDING;
1 a gate failed."""
import argparse, glob, hashlib, json, os, re, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))          # work/ (contains lib/, tools/)
sys.path.insert(0, os.path.join(ROOT, 'tools'))
B = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/'
ENVX = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
ZIG = '/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools/ziglang/zig'
ALLOW = B + 'assumptions-allowlist.STANDARD.txt'
XNNPACK = '/srv/home/yuechunsun/tools/lean/benchmark/XNNPACK'

ap = argparse.ArgumentParser()
ap.add_argument('--jobs', type=int, required=True)
ap.add_argument('--run-dir', required=True)
ap.add_argument('--skip-xcheck', action='store_true', help='only for development; recorded in status.json and forces rc=1')
args = ap.parse_args()
RUN = os.path.abspath(args.run_dir)
if os.path.exists(RUN) and os.listdir(RUN):
    sys.exit('run dir must be empty')
os.makedirs(RUN, exist_ok=True)
JOBS = args.jobs
status = dict(cmdline=sys.argv, argv_joined=' '.join(sys.argv), start=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()), gates={}, notes=[])
if args.skip_xcheck:
    status['notes'].append('--skip-xcheck given: development run, not a valid result')
LOG = os.path.join(RUN, 'logs')
os.makedirs(LOG, exist_ok=True)


def gate(name, ok, detail=''):
    status['gates'][name] = dict(ok=bool(ok), detail=str(detail)[:1500])
    print(('PASS ' if ok else 'FAIL ') + name, str(detail)[:200], flush=True)
    return ok


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


def run(cmd, cwd=None, log=None, timeout=7200, env=None):
    out = open(os.path.join(LOG, log), 'w') if log else subprocess.PIPE
    r = subprocess.run(cmd, cwd=cwd, stdout=out, stderr=subprocess.STDOUT if log else subprocess.PIPE, text=True, timeout=timeout, env=env)
    return r


def coqc(f, qs, cwd, timeout=7200):
    """returns (rc, stdout)"""
    pre = ['prlimit', '--as=34359738368']
    r = subprocess.run(pre + [ENVX] + FL + qs + [f], cwd=cwd, capture_output=True, text=True, timeout=timeout)
    return r.returncode, r.stdout + r.stderr


def par(fn, items):
    with ThreadPoolExecutor(JOBS) as ex:
        return list(ex.map(fn, items))


def axioms_of(out):
    """names of the axioms printed by (possibly several) `Print Assumptions`"""
    names, on = [], False
    for l in out.splitlines():
        if l.strip() == 'Axioms:':
            on = True
        elif l.startswith('Closed under') or l.startswith('File ') or l.startswith('Warning'):
            on = False
        elif on:
            m = re.match(r'^(\S+)\s*:', l)
            if m: names.append(m.group(1))
    return names


def fail_exit(msg):
    status['end'] = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
    status['result'] = 'FAIL: ' + msg
    json.dump(status, open(os.path.join(RUN, 'status.json'), 'w'), indent=1)
    print('FAILED:', msg)
    sys.exit(1)


# ---------------------------------------------------------------- G0
def tool_version(cmd):
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
        return (r.stdout + r.stderr).strip().splitlines()[0]
    except Exception as e:
        return 'ERR %s' % e


status['env'] = dict(gcc=tool_version(['gcc', '--version']), clang=tool_version([ZIG, 'cc', '--version']),
                     coqc=tool_version([ENVX, 'coqc', '--version']), qcp=tool_version([ENVX, 'qcp', '--version']),
                     cpu_flags=' '.join(f for f in ('avx', 'avx2', 'fma', 'avx512f') if (' %s ' % f) in (' ' + open('/proc/cpuinfo').read().split('flags')[1].split('\n')[0].replace(':', ' ') + ' ')),
                     premises='x86-64 little endian; MXCSR RC=RNE, DAZ=0, FTZ=0 (host default); -mavx2 -mfma; no separate-intrinsic fp-contract fusion assumed')
gate('G0 environment recorded', True, json.dumps(status['env'])[:300])

# ---------------------------------------------------------------- G1 regenerate
gen_out = os.path.join(RUN, 'genlib')
r = run([sys.executable, os.path.join(ROOT, 'tools/gen_lib.py'), gen_out], log='gen_lib.log')
same = all(sha(os.path.join(gen_out, f)) == sha(os.path.join(HERE, f)) for f in ('X86Lib.v', 'x86_contracts.h', 'x86_named_contracts.h')) if r.returncode == 0 else False
if not gate('G1 generated library identical to checked-in files', same, 'rc=%d' % r.returncode):
    fail_exit('G1')
rc_c = run([sys.executable, os.path.join(ROOT, 'tools/compat_check.py'), HERE, os.path.join(HERE, 'baseline-v166'), os.path.join(RUN, 'compat.json')], log='compat_check.log').returncode
if not gate('G1b backward compatibility with the v1.6.6 baseline (old text unchanged, new flags off by default)', rc_c == 0, open(os.path.join(LOG, 'compat_check.log')).read()[-300:]):
    fail_exit('G1b')
rc_c2 = run([sys.executable, os.path.join(ROOT, 'tools/compat_check.py'), HERE, os.path.join(HERE, 'baseline-v171'), os.path.join(RUN, 'compat171.json')], log='compat_check171.log').returncode
if not gate('G1c backward compatibility with the published v1.7.1 (x86/baseline-v171): additions only', rc_c2 == 0, open(os.path.join(LOG, 'compat_check171.log')).read()[-300:]):
    fail_exit('G1c')
rc_c3 = run([sys.executable, os.path.join(ROOT, 'tools/compat_check.py'), HERE, os.path.join(HERE, 'baseline-v172'), os.path.join(RUN, 'compat172.json')], log='compat_check172.log').returncode
if not gate('G1d backward compatibility with the published v1.7.2 (x86/baseline-v172): additions only', rc_c3 == 0, open(os.path.join(LOG, 'compat_check172.log')).read()[-300:]):
    fail_exit('G1d')
status['lib_sha256'] = {f: sha(os.path.join(HERE, f)) for f in ('X86Base.v', 'X86Range.v', 'X86Lib.v', 'x86_contracts.h', 'x86_named_contracts.h', 'ops.json')}
status['lib_sha256']['common/CommonLib.v'] = sha(os.path.join(ROOT, 'lib/common/CommonLib.v'))
status['lib_sha256']['common/common_contracts.h'] = sha(os.path.join(ROOT, 'lib/common/common_contracts.h'))
status['lib_sha256']['common/common_contracts_v170.h'] = sha(os.path.join(ROOT, 'lib/common/common_contracts_v170.h'))
status['lib_sha256']['common/CommonLibV170.v'] = sha(os.path.join(ROOT, 'lib/common/CommonLibV170.v'))

# ---------------------------------------------------------------- G2 compile library
LIB = os.path.join(RUN, 'libc')
os.makedirs(LIB)
for f in ('X86Base.v', 'X86Range.v', 'X86Lib.v', 'xcheck/Xtac.v', 'xcheck/XFloat.v', 'xcheck/XLane.v', 'difftest/DiffBase.v'):
    shutil.copy(os.path.join(HERE, f), LIB)
QL = ['-Q', LIB, 'X86Lib']
ok = True
for f in ('X86Base.v', 'X86Range.v', 'X86Lib.v', 'Xtac.v', 'XFloat.v', 'XLane.v', 'DiffBase.v'):
    rc, out = coqc(os.path.join(LIB, f), QL, LIB)
    open(os.path.join(LOG, f + '.log'), 'w').write(out)
    ok &= rc == 0
    if rc:
        break
if not gate('G2 library compiles (X86Base, X86Range, X86Lib, Xtac, DiffBase)', ok):
    fail_exit('G2')
# forbidden text
bad = []
for f in glob.glob(os.path.join(HERE, '*.v')) + glob.glob(os.path.join(HERE, 'xcheck/*.v')) + glob.glob(os.path.join(HERE, 'difftest/*.v')) + glob.glob(os.path.join(HERE, 'xcheck/manual/*.v')):
    t = re.sub(r'\(\*.*?\*\)', '', open(f).read(), flags=re.S)
    for w in ('Admitted', 'Axiom', 'Parameter', 'admit', 'addr_of_arrow_field_inv'):
        if re.search(r'\b%s\b' % w, t):
            bad.append((os.path.basename(f), w))
gate('G2b no Admitted/Axiom/Parameter/admit/addr_of_arrow_field_inv in library sources', not bad, bad)

# ---------------------------------------------------------------- G3 QCP front end
qt = os.path.join(RUN, 'qcp')
os.makedirs(os.path.join(qt, 'strat'))
open(os.path.join(qt, 'strat/t.strategies'), 'w').close()
shutil.copy(os.path.join(HERE, 'x86_contracts.h'), qt)
shutil.copy(os.path.join(ROOT, 'lib/common/common_contracts.h'), qt)
g3 = True
shutil.copy(os.path.join(ROOT, 'lib/common/CommonLib.v'), qt)
rc0, out0 = coqc(os.path.join(qt, 'CommonLib.v'), ['-Q', qt, 'CommonLib'], qt)
g3 &= rc0 == 0
shutil.copy(os.path.join(ROOT, 'lib/common/CommonLibV170.v'), qt)
shutil.copy(os.path.join(ROOT, 'lib/common/common_contracts_v170.h'), qt)
rcv, outv = coqc(os.path.join(qt, 'CommonLibV170.v'), ['-Q', qt, 'CommonLib'], qt)
g3 &= rcv == 0
shutil.copy(os.path.join(ROOT, 'lib/common/FloorModel.v'), qt)
rcf, outf = coqc(os.path.join(qt, 'FloorModel.v'), ['-Q', qt, 'CommonLib'], qt)
g3 &= rcf == 0
for tag, defs in (('uchar', ['VEKTO_X86_BYTES_UCHAR', 'VEKTO_COMMON_BYTES_UCHAR', 'VEKTO_COMMON_MEMCPY_UC']),
                  ('char_i32', ['VEKTO_X86_BYTES_CHAR', 'VEKTO_X86_LOADU_SI256_I32', 'VEKTO_COMMON_BYTES_CHAR', 'VEKTO_COMMON_MEMCPY_CU']),
                  ('uchar_words_mixed', ['VEKTO_X86_BYTES_UCHAR', 'VEKTO_X86_STORE_WORDS', 'VEKTO_X86_MIXED_FULL', 'VEKTO_COMMON_BYTES_UCHAR', 'VEKTO_COMMON_MEMCPY_UU']),
                  ('char_mixed', ['VEKTO_X86_BYTES_CHAR', 'VEKTO_X86_MIXED_FULL', 'VEKTO_COMMON_BYTES_CHAR', 'VEKTO_COMMON_MEMCPY_CC']),
                  ('u32', ['VEKTO_X86_LOADU_SI256_U32', 'VEKTO_X86_BYTES_UCHAR', 'VEKTO_COMMON_BYTES_UCHAR', 'VEKTO_COMMON_MEMCPY_UU']),
                  ('i64', ['VEKTO_X86_LOADU_SI256_I64', 'VEKTO_X86_BYTES_UCHAR', 'VEKTO_COMMON_BYTES_UCHAR', 'VEKTO_COMMON_MEMCPY_UU'])):
    src = os.path.join(qt, tag + '.c')
    open(src, 'w').write(''.join('#define %s\n' % d for d in defs) + '#include "x86_contracts.h"\n#include "common_contracts.h"\n#include "common_contracts_v170.h"\nint dummy(void) { return 0; }\n')
    r = run(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I', qt, src, '-o', os.path.join(qt, tag + '_pp.c')], log='pp_%s.log' % tag)
    r2 = run([ENVX, 'qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info', '--input-file=' + os.path.join(qt, tag + '_pp.c'),
              '--coq-output-dir=' + os.path.join(qt, 'out_' + tag), '--coq-logic-path=Tst', '-slp', os.path.join(qt, 'strat'), 't'], cwd=qt, log='qcp_%s.log' % tag)
    goal = os.path.join(qt, 'out_%s/%s.i_goal.v' % (tag, tag))
    g = glob.glob(os.path.join(qt, 'out_%s/*_goal.v' % tag))
    g3 &= (r.returncode == 0 and r2.returncode == 0 and bool(g))
    if g:
        rc, out = coqc(g[0], ['-Q', LIB, 'X86Lib', '-Q', os.path.join(qt, 'out_' + tag), 'Tst', '-Q', qt, 'CommonLib'], qt)
        open(os.path.join(LOG, 'goal_%s.log' % tag), 'w').write(out)
        g3 &= rc == 0
gate('G3 QCP front end parses the contract headers (6 variant configurations) and the generated goals compile against X86Lib/CommonLib', g3)
# front-end names are the rule-tool names qcpo_ + _mm...
hdr = open(os.path.join(HERE, 'x86_contracts.h')).read()
ops = json.load(open(os.path.join(HERE, 'ops.json')))
miss = [o['cname'] for o in ops['ops'] if 'qcpo_' + o['cname'] not in hdr]
gate('G3b every library intrinsic has a contract named qcpo_<intrinsic> in the header', not miss, miss)

# G3c call witnesses of the v1.7.0 memory contracts: a unit that calls the contract (with the call-site bindings a kernel proof would use)
# must symbolically execute and its generated goal must compile
WIT = {'words': ['VEKTO_X86_BYTES_UCHAR', 'VEKTO_X86_STORE_WORDS'], 'mixed': ['VEKTO_X86_BYTES_UCHAR', 'VEKTO_X86_MIXED_FULL'], 'pd': ['VEKTO_X86_BYTES_UCHAR'],
       'u32flag': ['VEKTO_X86_LOADU_SI256_U32'], 'named_uchar': ['VEKTO_X86_BYTES_UCHAR'], 'named_char': ['VEKTO_X86_BYTES_CHAR'], 'i64flag': ['VEKTO_X86_LOADU_SI256_I64']}
g3c = True
for tag, defs in WIT.items():
    d = os.path.join(RUN, 'wit_' + tag)
    os.makedirs(os.path.join(d, 'strat'))
    open(os.path.join(d, 'strat/t.strategies'), 'w').close()
    shutil.copy(os.path.join(HERE, 'x86_contracts.h'), d)
    shutil.copy(os.path.join(HERE, 'x86_named_contracts.h'), d)
    src = os.path.join(d, tag + '.c')
    open(src, 'w').write(''.join('#define %s\n' % x for x in defs) + '#include "x86_contracts.h"\n' + open(os.path.join(HERE, 'witness', tag + '.c')).read())
    r = run(['gcc', '-E', '-P', '-CC', '-nostdinc', '-I', d, src, '-o', os.path.join(d, tag + '_pp.c')], log='wit_pp_%s.log' % tag)
    r2 = run([ENVX, 'qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info', '--input-file=' + os.path.join(d, tag + '_pp.c'),
              '--coq-output-dir=' + os.path.join(d, 'out'), '--coq-logic-path=Tst', '-slp', os.path.join(d, 'strat'), 't'], cwd=d, log='wit_qcp_%s.log' % tag)
    g = glob.glob(os.path.join(d, 'out/*_goal.v'))
    okq = r.returncode == 0 and r2.returncode == 0 and 'Successfully finished symbolic execution' in open(os.path.join(LOG, 'wit_qcp_%s.log' % tag)).read() and bool(g)
    if g:
        rc, out = coqc(g[0], ['-Q', LIB, 'X86Lib', '-Q', os.path.join(d, 'out'), 'Tst'], d)
        open(os.path.join(LOG, 'wit_goal_%s.log' % tag), 'w').write(out)
        okq &= rc == 0
    g3c &= okq
gate('G3c call witnesses of the v1.7.x memory contracts (store words, mixed_full load, maskload_pd/storeu_pd/undefined_pd, uint32_t view flag, named specs bytes+u32 in one unit): symbolic execution + goal compiles', g3c)

# G3d the named specs of x86_named_contracts.h are the default variant texts under a name: every block, with the spec name removed, occurs verbatim
# (whitespace normalised) in x86_contracts.h; and the two names are exactly `bytes` and `u32`
def _blks(t):
    return [' '.join(m.group(0).split()) for m in re.finditer(r'void qcpo__mm256_loadu_si256\(.*?\*/;', t, re.S)]
_nb = _blks(open(os.path.join(HERE, 'x86_named_contracts.h')).read())
_db = _blks(open(os.path.join(HERE, 'x86_contracts.h')).read())
_names = [re.search(r'/\*@ (\w+) With', b).group(1) for b in _nb]
_ok_named = len(_nb) == 3 and sorted(_names) == ['bytes', 'bytes', 'u32'] and all(re.sub(r'/\*@ (bytes|u32) With', '/*@ With', b) in _db for b in _nb)
gate('G3d named specs of x86_named_contracts.h equal the default variant texts of x86_contracts.h under the names bytes / u32', _ok_named, _names)

# ---------------------------------------------------------------- G4/G5/G6 differential tests
def diff_compile(d, files, qs):
    def one(f):
        rc, out = coqc(os.path.join(d, f), qs, d)
        open(os.path.join(LOG, f + '.log'), 'w').write(out)
        return f, rc
    return par(one, files)


DR = os.path.join(RUN, 'diff')
r = run([sys.executable, os.path.join(HERE, 'difftest/gen.py'), DR, '--n', '150'], log='difftest_reg.log')
summ = json.load(open(os.path.join(DR, 'diff_summary.json'))) if r.returncode == 0 else {}
inc = {k: v['det_inconsistent'] for k, v in summ.items() if v['det_inconsistent']}
gate('G4a register-level harness ran on real instructions (6 builds)', r.returncode == 0, open(os.path.join(LOG, 'difftest_reg.log')).read()[-300:])
shutil.copy(os.path.join(HERE, 'difftest/DiffBase.v'), DR)
for f in ('X86Base.v', 'X86Range.v', 'X86Lib.v'):
    shutil.copy(os.path.join(LIB, f), DR)
for f in ('X86Base.vo', 'X86Range.vo', 'X86Lib.vo', 'DiffBase.vo'):
    shutil.copy(os.path.join(LIB, f), DR)
regfiles = sorted(os.path.basename(x) for x in glob.glob(os.path.join(DR, 'DiffReg_*.v')))
res = diff_compile(DR, regfiles, ['-Q', DR, 'X86Lib'])
gate('G4b every register-level library function agrees with ALL hardware observations (Coq vm_compute, %d files)' % len(regfiles),
     all(rc == 0 for _, rc in res) and not inc, 'failing=%s deterministic-disagreement=%s' % ([f for f, rc in res if rc], inc))

DM = os.path.join(RUN, 'diffm')
r = run([sys.executable, os.path.join(HERE, 'difftest/gen_mem.py'), DM], log='difftest_mem.log')
gate('G5a memory harness ran (guard pages, frame check, 6 builds)', r.returncode == 0, open(os.path.join(LOG, 'difftest_mem.log')).read()[-300:])
for f in ('X86Base.v', 'X86Range.v', 'X86Lib.v', 'X86Base.vo', 'X86Range.vo', 'X86Lib.vo', 'X86Base.vo'):
    shutil.copy(os.path.join(LIB, f), DM)
shutil.copy(os.path.join(HERE, 'difftest/DiffBase.v'), DM)
shutil.copy(os.path.join(LIB, 'DiffBase.vo'), DM)
res = diff_compile(DM, ['DiffMem_0.v'], ['-Q', DM, 'X86Lib'])
gate('G5b memory library functions agree with all hardware observations', all(rc == 0 for _, rc in res) and 'frame violations: []' in open(os.path.join(LOG, 'difftest_mem.log')).read())

DC = os.path.join(RUN, 'diffc')
r = run([sys.executable, os.path.join(ROOT, 'lib/common/gen_common.py'), DC, XNNPACK], log='difftest_common.log')
shutil.copy(os.path.join(ROOT, 'lib/common/CommonLib.v'), DC)
rc, out = coqc(os.path.join(DC, 'CommonLib.v'), ['-Q', DC, 'CommonLib'], DC)
rc2, out2 = coqc(os.path.join(DC, 'DiffCommon.v'), ['-Q', DC, 'CommonLib'], DC)
gate('G6 common helpers: ORIGINAL unaligned_store_u16/u32 bodies executed and compared with CommonLib', r.returncode == 0 and rc == 0 and rc2 == 0,
     open(os.path.join(LOG, 'difftest_common.log')).read()[-200:])

# ---------------------------------------------------------------- G7 negative control
neg = os.path.join(RUN, 'neg')
os.makedirs(neg)
for f in ('X86Base.vo', 'X86Range.vo', 'X86Lib.vo', 'DiffBase.vo'):
    shutil.copy(os.path.join(LIB, f), neg)
src = open(os.path.join(DR, regfiles[0])).read()
m = re.search(r'(Definition d_(\w+) :[^\[]*\[\s*\(\[.*?\], \[\[)(\(\d+\))', src, flags=re.S)
if m:
    mut = src[:m.start(3)] + '(12345)' + src[m.end(3):]
    open(os.path.join(neg, 'DiffNeg.v'), 'w').write(mut)
    rc, out = coqc(os.path.join(neg, 'DiffNeg.v'), ['-Q', neg, 'X86Lib'], neg)
    gate('G7 negative control: a corrupted hardware datum makes the Coq check fail', rc != 0, 'rc=%d' % rc)
else:
    gate('G7 negative control', False, 'could not locate a datum to corrupt')

# ---------------------------------------------------------------- G8 cross-check
pending = []
if not args.skip_xcheck:
    from mk_orig import PK
    ORIG = os.path.join(RUN, 'orig')

    def build_pkg(pk):
        root, files = PK[pk]
        base = os.path.join(ORIG, pk)
        nss = sorted(set(ns for _, ns, _ in files))
        for ns in nss:
            os.makedirs(os.path.join(base, ns), exist_ok=True)
        qs = []
        for ns in nss:
            qs += ['-Q', os.path.join(base, ns), ns]
        for src, ns, f in files:
            dst = os.path.join(base, ns, f + '.v')
            shutil.copy(B + root + src + f + '.v', dst)
            rc, out = coqc(dst, qs, base)
            if rc:
                open(os.path.join(LOG, 'orig_%s.log' % pk), 'w').write(out)
                return pk, rc
        return pk, 0
    res = par(build_pkg, sorted(PK))
    gate('G8a package Coq lane libraries (copied byte-identically from the approved packages) compile', all(rc == 0 for _, rc in res), [p for p, rc in res if rc])
    shutil.copy(os.path.join(B, 'w30-intr-x86/work/inventory.json') if False else os.path.join(ROOT, 'inventory.json'), RUN)
    r = run([sys.executable, os.path.join(ROOT, 'tools/build_inventory.py')], cwd=RUN, log='inventory.log')
    inv = os.path.join(RUN, 'inventory.json')
    XC = os.path.join(RUN, 'xc')
    r = run([sys.executable, os.path.join(HERE, 'xcheck/xcheck_gen.py'), inv, XC], log='xcheck_gen.log', env=dict(os.environ, W30_ORIG=ORIG))
    gate('G8b cross-check statements generated from the approved packages\' contracts', r.returncode == 0, open(os.path.join(LOG, 'xcheck_gen.log')).read()[-200:])
    man = json.load(open(os.path.join(XC, 'xc_manifest.json')))
    for f in ('X86Base.vo', 'X86Range.vo', 'X86Lib.vo', 'Xtac.vo', 'XFloat.vo', 'XLane.vo', 'Xtac.v', 'XFloat.v', 'XLane.v'):
        shutil.copy(os.path.join(LIB, f), XC)
    pendf = os.path.join(HERE, 'xcheck/PENDING.json')
    pending = json.load(open(pendf)) if os.path.exists(pendf) else []
    pend_ids = set(p['lemma'] if isinstance(p, dict) else p for p in pending)

    # add Print Assumptions to a copy of every file
    def xone(f):
        pk, lem = f['pk'], f['lemma']
        nss = sorted(set(ns for _, ns, _ in PK[pk][1]))
        qs = ['-Q', XC, 'X86Lib']
        for ns in nss:
            qs += ['-Q', os.path.join(ORIG, pk, ns), ns]
        p = os.path.join(XC, f['file'])
        txt = open(p).read()
        open(p, 'w').write(txt + '\nPrint Assumptions %s.\n' % lem)
        rc, out = coqc(p, qs, XC)
        open(os.path.join(LOG, f['file'] + '.log'), 'w').write(out)
        return f, rc, out
    admitted = [f['lemma'] for f in man['files'] if re.search(r'\bAdmitted\b|\badmit\b', re.sub(r'\(\*.*?\*\)', '', open(os.path.join(XC, f['file'])).read(), flags=re.S).split('Print Assumptions')[0])]
    xres = par(xone, man['files'])
    failed = [f['lemma'] for f, rc, _ in xres if rc and f['lemma'] not in pend_ids]
    pfail = [f['lemma'] for f, rc, _ in xres if rc and f['lemma'] in pend_ids]
    gate('G8c cross-check lemmas compile (%d files; %d pending listed in PENDING.json)' % (len(man['files']), len(pending)), not failed, failed[:20])
    badadm = [l for l in admitted if l not in pend_ids]
    gate('G8d no generated cross-check lemma is Admitted unless it is listed as PENDING', not badadm, badadm[:20])
    pending = [p for p in pending] + [dict(lemma=l, reason='generated file contains Admitted') for l in admitted if l in pend_ids and l not in [q.get('lemma') for q in pending if isinstance(q, dict)]]
    status['xcheck'] = dict(files=len(man['files']), compiled=sum(1 for _, rc, _ in xres if rc == 0), pending_listed=len(pending), pending_failing=pfail,
                            statements=len(man['files']), kinds={k: sum(1 for s in man['files'] if s['kind'] == k) for k in set(s['kind'] for s in man['files'])},
                            manual=sum(1 for s in man['files'] if s.get('status') == 'manual'), copies=len(man.get('copies', [])),
                            copies_not_identical=[c['cname'] + '/' + c['pk'] for c in man.get('copies', []) if not c.get('identical') and not c.get('same_up_to_order')])
    # G9 assumptions
    allow = set()
    for l in open(ALLOW):
        l = l.split('#')[0].strip()
        if l: allow.add(l.split()[0])
    badax = {}
    for f, rc, out in xres:
        if rc: continue
        extra = [n for n in axioms_of(out) if n not in allow]
        if extra: badax[f['lemma']] = extra
    gate('G9 Print Assumptions of every cross-check lemma: only whitelisted axioms', not badax, dict(list(badax.items())[:5]))
else:
    gate('G8 cross-check', False, 'skipped (--skip-xcheck)')

# ---------------------------------------------------------------- G9 for the differential lemmas
def ass_diff(d, files, qs, lemmas):
    def one(f):
        p = os.path.join(d, f)
        txt = open(p).read()
        names = re.findall(r'^Lemma (ok\w+)', txt, flags=re.M)
        open(p, 'w').write(txt + ''.join('\nPrint Assumptions %s.' % n for n in names) + '\n')
        rc, out = coqc(p, qs, d)
        return f, rc, out
    return par(one, files)


allow = set()
for l in open(ALLOW):
    l = l.split('#')[0].strip()
    if l: allow.add(l.split()[0])
badd = []
for d, files in ((DR, regfiles), (DM, ['DiffMem_0.v'])):
    for f, rc, out in ass_diff(d, files, ['-Q', d, 'X86Lib'], None):
        if rc: badd.append((f, 'rc'))
        for n in axioms_of(out):
            if n not in allow: badd.append((f, n))
gate('G9b Print Assumptions of the differential lemmas: only whitelisted axioms', not badd, badd[:5])

# ---------------------------------------------------------------- G10 coverage
ids = [o['cname'].lstrip('_') for o in ops['ops'] if not (o['cls'] == 'ex' and not o['params'])]
nocov = [i for i in ids if summ.get(i, {}).get('observations', 0) == 0]
gate('G10 every library intrinsic (except the operand-free undefined-bits constructors, no observable result) has differential observations', not nocov, nocov)
tot = sum(v['observations'] for v in summ.values())
status['difftest'] = dict(register_ops=len(summ), register_cases=sum(v['cases'] for v in summ.values()), register_observations=tot,
                          builds=['gcc -O0/-O2/-O3', 'clang 20.1.2 (zig cc) -O0/-O2/-O3'], contexts='loop, noinline reg, mem1/mem2/mem3 load-folded (arithmetic ops)')
status['pending'] = pending
allok = all(g['ok'] for g in status['gates'].values()) and not args.skip_xcheck
status['end'] = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
rc = 1
if allok:
    rc = 3 if pending else 0
status['result'] = {0: 'PASS', 3: 'PASS with PENDING cross-check items', 1: 'FAIL'}[rc]
status['rc'] = rc
json.dump(status, open(os.path.join(RUN, 'status.json'), 'w'), indent=1)
print('RESULT', status['result'], 'rc=%d' % rc)
sys.exit(rc)
