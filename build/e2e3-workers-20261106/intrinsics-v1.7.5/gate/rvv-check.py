#!/usr/bin/env python3
"""Single entry of the RVV + HVX unified intrinsic contract library (w32).

usage: python3 lib/check.py --jobs 32 --run-dir <empty dir> [--skip-hvx]

Everything is regenerated / re-run in <run-dir>; nothing is taken from earlier outputs.  No --update* switch exists.  status.json records the
full command line.  Exit code 0 iff every gate passes.
Gates: pins | regen headers == committed | contract audit | coq lib + Print Assumptions | QCP front-end | differential tests (RVV: VLEN 128/256/512 x
qemu 7.2, 11.1.3, all-ones tail; Coq vm_compute bit comparison) | negative control | cross-check dirs | HVX (lib/hvx/check_hvx.py)
"""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
WORK = os.path.abspath(os.path.join(HERE, '..'))
RVV = os.path.join(HERE, 'rvv')
ALLOW = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt'
sys.path.insert(0, os.path.join(WORK, 'tools'))


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


class Run:
    def __init__(self, a):
        self.a = a
        self.run = os.path.abspath(a.run_dir)
        self.gates = []
        self.t0 = time.time()

    def gate(self, name, ok, detail=''):
        self.gates.append(dict(name=name, ok=bool(ok), detail=detail if isinstance(detail, (str, int, float, list, dict)) else str(detail)))
        print(('PASS ' if ok else 'FAIL ') + name, flush=True)
        return ok

    def sh(self, cmd, log, cwd=None, timeout=7200):
        with open(os.path.join(self.run, log), 'w') as f:
            r = subprocess.run(cmd, cwd=cwd, stdout=f, stderr=subprocess.STDOUT, timeout=timeout)
        return r.returncode


def load_allow():
    s = set()
    for line in open(ALLOW):
        line = line.split('#')[0].strip()
        if line:
            s.add(line.split()[0])
    return s


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--jobs', type=int, default=32)
    ap.add_argument('--run-dir', required=True)
    ap.add_argument('--skip-hvx', action='store_true')
    a = ap.parse_args()
    if os.path.exists(a.run_dir) and os.listdir(a.run_dir):
        sys.exit('run dir must be empty')
    os.makedirs(a.run_dir, exist_ok=True)
    R = Run(a)
    coqc = os.path.join(WORK, 'tools', 'coqc.py')

    # ---- pins
    srcs = {}
    for r, ds, fs in os.walk(RVV):
        ds[:] = [d for d in ds if d not in ('__pycache__', 'scratch')]
        for f in fs:
            if f.endswith(('.v', '.py', '.h', '.json', '.sh', '.md')) and not f.startswith('Dt'):
                p = os.path.join(r, f)
                srcs[os.path.relpath(p, HERE)] = sha(p)
    srcs['check.py'] = sha(os.path.abspath(__file__))
    R.gate('pins: library sources sha256 recorded (%d files)' % len(srcs), True)

    # ---- copy lib, regenerate headers, compare
    lib = os.path.join(R.run, 'lib')
    os.makedirs(lib)
    for f in ('RvvModel.v', 'DiffLib.v', 'RvvNan.v', 'RvvArray.v', 'gen_rvv.py', 'audit_contracts.py', 'qcp_parse_check.py'):
        shutil.copy(os.path.join(RVV, f), lib)
    shutil.copy(os.path.join(WORK, 'inventory.json'), os.path.join(R.run, 'inventory.json'))
    os.makedirs(os.path.join(R.run, 'lib_gen'))
    # gen_rvv.py reads ../../inventory.json relative to its own dir: emulate the layout run/lib/rvv/gen_rvv.py -> run/inventory.json
    gdir = os.path.join(R.run, 'genroot', 'lib', 'rvv')
    os.makedirs(gdir)
    shutil.copy(os.path.join(RVV, 'gen_rvv.py'), gdir)
    shutil.copy(os.path.join(WORK, 'inventory.json'), os.path.join(R.run, 'genroot', 'inventory.json'))
    rc = R.sh(['python3', '-I', os.path.join(gdir, 'gen_rvv.py'), gdir], 'gen.log')
    same = rc == 0
    for n in ['rvv_contracts_vlen%d.h' % v for v in (128, 256, 512)] + ['rvv_sparse_contracts_vlen%d.h' % v for v in (128, 256, 512)] + ['rvv_sliced_contracts_vlen%d.h' % v for v in (128, 256, 512)] + ['rvv_e2_aliases.h', 'rvv_ops.json']:
        same = same and os.path.exists(os.path.join(gdir, n)) and sha(os.path.join(gdir, n)) == sha(os.path.join(RVV, n))
        if os.path.exists(os.path.join(gdir, n)):
            shutil.copy(os.path.join(gdir, n), lib)
    R.gate('regenerated contract headers are byte-identical to the committed ones', same)

    # ---- audit
    rc = R.sh(['python3', '-I', os.path.join(RVV, 'audit_contracts.py'), lib], 'audit.log')
    R.gate('contract audit (bodyless, functional, every named function defined in RvvModel.v, unsigned cells, vf-form vsetvl)', rc == 0, open(os.path.join(R.run, 'audit.log')).read()[-300:])

    # ---- ABI lint over current RVV and read-only shared ISA headers
    rc = R.sh(['python3', '-I', os.path.join(RVV, 'header_abi_lint.py'), lib], 'header_abi_lint.json')
    lint = json.load(open(os.path.join(R.run, 'header_abi_lint.json')))
    R.gate('contract ABI lint: no plain long/unsigned long (RVV, NEON, x86, HVX, common)',
           rc == 0 and not lint['errors'], dict(counts=lint['counts'], errors=lint['errors']))

    # ---- coq library
    ok = True
    for f in ('RvvModel.v', 'DiffLib.v', 'RvvNan.v', 'RvvArray.v'):
        rc = R.sh(['python3', '-I', coqc, '-Q', lib, 'VektoRvv', os.path.join(lib, f)], 'coq_%s.log' % f, cwd=lib)
        ok = ok and rc == 0
    R.gate('coqc library (RvvModel, DiffLib, RvvNan, RvvArray)', ok)
    names = []
    for f in ('RvvModel.v', 'DiffLib.v', 'RvvNan.v', 'RvvArray.v'):
        txt = open(os.path.join(lib, f)).read()
        if re.search(r'^\s*(Axiom|Parameter|Admitted|Hypothesis)\b', txt, re.M) or 'admit.' in txt:
            ok = False
        names += [(f[:-2], n) for n in re.findall(r'^(?:Lemma|Theorem)\s+(\w+)', txt, re.M)]
    pa = os.path.join(lib, 'PA.v')
    open(pa, 'w').write('From Coq Require Import ZArith.\n' + ''.join('Require VektoRvv.%s.\n' % m for m in sorted({m for m, n in names})) +
                        ''.join('Print Assumptions VektoRvv.%s.%s.\n' % (m, n) for m, n in names))
    rc = R.sh(['python3', '-I', coqc, '-Q', lib, 'VektoRvv', pa], 'pa_lib.log', cwd=lib)
    out = open(os.path.join(R.run, 'pa_lib.log')).read()
    seen = set()
    for line in out.splitlines():
        m = re.match(r'^(\S+)\s*:', line)
        if m and not line.startswith('Axioms'):
            seen.add(m.group(1))
    blocks = out.count('Axioms:') + out.count('Closed under the global context')
    bad = sorted(seen - load_allow())
    R.gate('Print Assumptions of the library lemmas (%d) within STANDARD allowlist; no Axiom/Parameter/Admitted text' % len(names),
           rc == 0 and blocks == len(names) and not bad and ok, dict(axioms=sorted(seen), outside=bad))

    # ---- QCP front-end
    rc = R.sh(['python3', '-I', os.path.join(RVV, 'qcp_parse_check.py'), lib, os.path.join(R.run, 'qcp')], 'qcp_parse.log')
    R.gate('QCP front-end accepts the contract headers (3 VLENs) and a caller reaches the store', rc == 0, open(os.path.join(R.run, 'qcp_parse.log')).read()[-300:])

    # ---- signed64 stride width and large-stride symbolic goal checks (no large-memory execution)
    rc = R.sh(['python3', '-I', os.path.join(RVV, 'stride_abi_check.py'), '--lib-dir', lib,
               '--run-dir', os.path.join(R.run, 'stride_abi'), '--jobs', str(a.jobs)], 'stride_abi.log')
    abi = json.load(open(os.path.join(R.run, 'stride_abi', 'status.json')))
    R.gate('RVV stride ABI: QCP Int64 size, 4 providers x 3 VLEN x 6 boundary values, native LP64 assertions, reverted-long control',
           rc == 0 and abi['rc'] == 0, dict(checks=abi['checks'], qcp017=abi['qcp017']))

    # ---- unsigned64 stride entry points: direct calls and canonical-name aliases
    rc = R.sh(['python3', '-I', os.path.join(RVV, 'ustride_abi_check.py'), '--lib-dir', lib,
               '--run-dir', os.path.join(R.run, 'ustride_abi'), '--jobs', str(a.jobs)], 'ustride_abi.log')
    uabi = json.load(open(os.path.join(R.run, 'ustride_abi', 'status.json')))
    R.gate('RVV unsigned stride ABI: size_t callers, signed64 decode, direct/alias goals, native LP64 conversion, closed Coq facts',
           rc == 0 and uabi['rc'] == 0, dict(checks=uabi['checks'], symbolic_cases=uabi.get('symbolic_cases'), facts=uabi.get('facts')))

    # ---- signed/unsigned constant-stride stores (symbolic large strides only)
    rc = R.sh(['python3', '-I', os.path.join(RVV, 'store_stride_abi_check.py'), '--lib-dir', lib,
               '--run-dir', os.path.join(R.run, 'store_stride_abi'), '--jobs', str(a.jobs)], 'store_stride_abi.log')
    sabi = json.load(open(os.path.join(R.run, 'store_stride_abi', 'status.json')))
    R.gate('RVV vsse32 stride ABI: signed64, size_t direct/alias, 3 VLEN, symbolic boundary goals',
           rc == 0 and sabi['rc'] == 0, dict(checks=sabi['checks'], symbolic_cases=sabi.get('symbolic_cases'), facts=sabi.get('facts')))

    # ---- v1.6.6 sparse store: named specs, proved callers, unknown-gap frame
    rc = R.sh(['python3', '-I', os.path.join(RVV, 'sparse_check.py'), '--lib-dir', lib,
               '--run-dir', os.path.join(R.run, 'sparse'), '--jobs', str(a.jobs)], 'sparse.log', timeout=3600)
    sparse = json.load(open(os.path.join(R.run, 'sparse', 'status.json')))
    R.gate('RVV sparse vsse32: old specs verbatim, named-spec mutations, QCP caller proofs with arbitrary frame, unknown-gap hardware/Coq tests',
           rc == 0 and sparse['rc'] == 0, dict(checks=sparse['checks'], cases=sparse['cases']))

    # ---- differential tests
    dt = os.path.join(R.run, 'dt')
    os.makedirs(dt)
    rc = R.sh(['bash', os.path.join(RVV, 'difftest', 'build_dt.sh'), dt], 'dt_build.log')
    R.gate('difftest: C harness regenerated and built for riscv64', rc == 0)
    sums = {}
    allok = rc == 0
    for v in (128, 256, 512):
        rc = R.sh(['python3', '-I', os.path.join(RVV, 'difftest', 'run_dt.py'), '--vlen', str(v), '--run-dir', os.path.join(dt, 'r%d' % v),
                   '--binary', os.path.join(dt, 'rvv_dt'), '--jobs', str(a.jobs)], 'dt_%d.log' % v, timeout=7200)
        sj = os.path.join(dt, 'r%d' % v, 'summary.json')
        s = json.load(open(sj)) if os.path.exists(sj) else {}
        sums[v] = {k: s.get(k) for k in ('cases', 'ops', 'hw_lane_values', 'qemu72_equals_qemu1113', 'tail_policy_diffs', 'coq_files', 'coq_failures', 'errors', 'seconds')}
        R.gate('difftest VLEN %d: %s cases on %s ops, bit-exact vs qemu 7.2 / 11.1.3 / all-ones tail, Coq vm_compute of %s named functions' %
               (v, s.get('cases'), s.get('ops'), s.get('coq_files')), rc == 0 and not s.get('errors'), sums[v])
        allok = allok and rc == 0
    # negative control: a corrupted expected lane must be rejected by Coq
    r128 = os.path.join(dt, 'r128', 'coq')
    negs = ['Dt128_qcp_p_vfmul_vf_f32m2.v', 'Dt128_qcp_p_vwmul_vx_i16m2.v', 'Dt128_qcp_p_vsra_vx_i32m4.v', 'Dt128_qcp_p_vmfgt_vv_f32m8_b4.v']
    rcs = [R.sh(['python3', '-I', os.path.join(WORK, 'tools', 'negctl.py'), r128, nf], 'negctl_%s.log' % nf[:-2]) for nf in negs]
    R.gate('negative control: one flipped expected lane makes the Coq check fail (%d files)' % len(negs), all(c == 0 for c in rcs))

    # ---- cross-check dirs
    xdir = os.path.join(RVV, 'crosscheck')
    xs = sorted(d for d in os.listdir(xdir) if os.path.exists(os.path.join(xdir, d, 'BUILD.json'))) if os.path.isdir(xdir) else []
    xsum = {}
    import concurrent.futures as cf

    def runx(d):
        rc = R.sh(['python3', '-I', os.path.join(xdir, 'build_xc.py'), os.path.join(xdir, d), lib, os.path.join(R.run, 'xc'), '--allow', ALLOW],
                  'xc_%s.log' % d, timeout=7200)
        return d, rc
    with cf.ThreadPoolExecutor(max(1, min(len(xs), a.jobs))) as ex:
        res = list(ex.map(runx, xs))
    for d, rc in res:
        txt = open(os.path.join(R.run, 'xc_%s.log' % d)).read().strip().splitlines()
        try:
            xsum[d] = json.loads(txt[-1])
        except Exception:
            xsum[d] = dict(errors=['no summary'])
        R.gate('cross-check %s: verbatim copies pinned, lemmas compile, Print Assumptions within allowlist' % d, rc == 0 and not xsum[d].get('errors'),
               dict(lemmas=xsum[d].get('lemmas'), axioms=xsum[d].get('axioms'), errors=xsum[d].get('errors')))
    rc = R.sh(['python3', '-I', os.path.join(xdir, 'coverage.py'), os.path.join(WORK, 'inventory.json'), xdir], 'xc_coverage.log')
    R.gate('cross-check coverage: every (package, named Coq function) of inventory.json (RVV) is treated in an XC file',
           rc == 0, open(os.path.join(R.run, 'xc_coverage.log')).read()[-300:])
    if not xs:
        R.gate('cross-check directories present', False)

    # ---- HVX
    if not a.skip_hvx:
        hv = os.path.join(HERE, 'hvx', 'check_hvx.py')
        if os.path.exists(hv):
            rc = R.sh(['python3', '-I', hv, '--jobs', str(a.jobs), '--run-dir', os.path.join(R.run, 'hvx')], 'hvx.log', timeout=7200)
            R.gate('HVX library check (lib/hvx/check_hvx.py)', rc == 0, open(os.path.join(R.run, 'hvx.log')).read()[-300:])
        else:
            R.gate('HVX library check (lib/hvx/check_hvx.py) present', False)

    ok_all = all(g['ok'] for g in R.gates)
    st = dict(command_line=[sys.executable] + sys.argv, run_dir=R.run, cwd=os.getcwd(), ok=ok_all, seconds=round(time.time() - R.t0, 1),
              pins=srcs, gates=R.gates, difftest=sums)
    json.dump(st, open(os.path.join(R.run, 'status.json'), 'w'), indent=1)
    print('RESULT', 'OK' if ok_all else 'FAILED')
    sys.exit(0 if ok_all else 1)


main()
