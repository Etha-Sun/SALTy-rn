#!/usr/bin/env python3
"""RVV differential test driver (one VLEN).  usage: run_dt.py --vlen V --run-dir D [--seed S] [--jobs J]

  1. generate cases (gen_difftest.py), 2. run them on the real instructions: qemu-riscv64 7.2, 11.1.3 and 7.2 with
  rvv_ta_all_1s/rvv_ma_all_1s (tail/mask-agnostic lanes forced to all ones), 3. python-level checks (7.2 == 11.1.3 bit for bit;
  all-ones run agrees on every defined lane; memory stores write nothing beyond vl; vsetvl is a function of avl),
  4. one Coq data+checker file per operation, compiled in parallel (vm_compute: named function == hardware, bit for bit).
Writes D/summary.json.  Exit code 0 iff everything agrees.  Never reuses earlier outputs.
"""
import argparse, concurrent.futures as cf, json, os, shutil, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen_difftest as G
import gen_coq as C

TOOLS = '/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools'
Q72 = TOOLS + '/qemu-riscv64-static'
Q11 = TOOLS + '/qemu-11.1.3-dl/x/usr/bin/qemu-riscv64'
COQC = os.path.join(HERE, '..', '..', '..', 'tools', 'coqc.py')
LIB = os.path.join(HERE, '..')


def run_q(q, cpu, binary, inp, out, tries=5):
    for t in range(tries):
        with open(inp) as fi, open(out, 'w') as fo:
            rc = subprocess.call([q, '-cpu', cpu, binary], stdin=fi, stdout=fo, stderr=subprocess.DEVNULL)
        if rc == 0:
            return t
    raise RuntimeError('qemu failed %s' % cpu)


def parse(path):
    return [l.split() for l in open(path)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--vlen', type=int, required=True)
    ap.add_argument('--run-dir', required=True)
    ap.add_argument('--seed', type=int, default=20261110)
    ap.add_argument('--jobs', type=int, default=32)
    ap.add_argument('--binary', required=True)
    ap.add_argument('--only', default=None, help='development only: comma separated operation names (the gate never passes it)')
    a = ap.parse_args()
    V, D = a.vlen, os.path.abspath(a.run_dir)
    os.makedirs(D, exist_ok=True)
    t0 = time.time()
    only = set(a.only.split(',')) if a.only else None
    cases = G.make_cases(V, a.seed, only)
    with open(D + '/cases.txt', 'w') as f:
        f.write('\n'.join(G.case_line(c) for c in cases) + '\n')
    cpu = 'rv64,v=true,vlen=%d,vext_spec=v1.0' % V
    retries = {}
    retries['q72'] = run_q(Q72, cpu, a.binary, D + '/cases.txt', D + '/out72.txt')
    retries['q11'] = run_q(Q11, cpu, a.binary, D + '/cases.txt', D + '/out11.txt')
    retries['q72_ta1'] = run_q(Q72, cpu + ',rvv_ta_all_1s=true,rvv_ma_all_1s=true', a.binary, D + '/cases.txt', D + '/out72ta1.txt')
    o72, o11, o1 = parse(D + '/out72.txt'), parse(D + '/out11.txt'), parse(D + '/out72ta1.txt')
    errors = []
    if not (len(o72) == len(cases) == len(o11) == len(o1)):
        errors.append('line count mismatch')
    same_72_11 = o72 == o11
    if not same_72_11:
        errors.append('qemu 7.2 and 11.1.3 differ')
    # group by op
    by_op = {}
    for c, x, y in zip(cases, o72, o1):
        assert x[0] == c['op']
        by_op.setdefault(c['op'], []).append((c, [int(t) for t in x[1:]], [int(t) for t in y[1:]]))
    # tail-agnostic check: defined lanes agree with the all-ones run
    ta_bad = 0
    for n, lst in by_op.items():
        sh = G.OPS[n]['shape']
        for c, x, y in lst:
            if sh == 'strided':
                NN=V//16
                if any(x[kk*NN:kk*NN+c['vl']]!=y[kk*NN:kk*NN+c['vl']] for kk in range(G.OPS[n]['nf'])):ta_bad+=1
                continue
            if sh in ('vset','undefined','sseg','sstore','ssegE','vstoreB','sliced','tuload'):
                if x != y: ta_bad+=1
                continue
            if sh in ('stridedE', 'lsegU'):
                nfE = G.OPS[n]['nf']; NNE = V // (8 * G.OPS[n]['E'])
                if any(x[kk*NNE:kk*NNE+c['vl']] != y[kk*NNE:kk*NNE+c['vl']] for kk in range(nfE)): ta_bad += 1
                continue
            if sh == 'lseg6':
                NN = V // 32
                if any(x[kk * NN: kk * NN + c['vl']] != y[kk * NN: kk * NN + c['vl']] for kk in range(6)):
                    ta_bad += 1
                continue
            if sh in ('vsetvl', 'vsetvlmax', 'xs', 'fs', 'red', 'fred', 'store', 'load', 'gather'):
                k = None
                if sh in ('load', 'gather'):
                    k = c['vl']
                elif sh == 'store':
                    k = len(x)
                elif sh in ('red', 'fred'):
                    k = 1
                else:
                    k = len(x)
            elif sh in ('tu', 'whole', 'copy', 'vget'):
                k = len(x)
            else:
                k = c['vl']
            if x[:k] != y[:k]:
                ta_bad += 1
    if ta_bad:
        errors.append('%d cases differ between default and all-ones tail policy on defined lanes' % ta_bad)
    # Strided stores must ignore inactive register lanes and preserve all untouched bytes.
    for n,lst in by_op.items():
        if G.OPS[n]['shape'] not in ('sstore', 'sliced'): continue
        pairs={}
        for c,x,y in lst:
            if 'tail_pair' in c:
                key=c['tail_pair']
                if pairs.setdefault(key,x)!=x: errors.append(n+': inactive source lane influenced memory')
    # Each new store relation must also reject a mutation in an untouched interleaved word.
    # v1.7.0 stores: nothing written beyond the active bytes (sentinel 0xA5)
    for n, lst in by_op.items():
        sh_ = G.OPS[n]['shape']
        if sh_ in ('ssegE', 'vstoreB'):
            for c, x, y in lst:
                act = (G.OPS[n]['nf'] if sh_ == 'ssegE' else G.OPS[n]['E']) * c['vl']
                if any(v != 0xA5 for v in x[act:]):
                    errors.append('%s: write beyond the active bytes' % n)
                    break
    # stores write nothing beyond vl
    for n, lst in by_op.items():
        if G.OPS[n]['shape'] in ('store','sseg'):
            for c, x, y in lst:
                sent = 0xA5A5A5A5A5A5A5A5 if 'uint64_t' in G.SIGS[n] else 0xA5A5A5A5 if ('float' in G.SIGS[n] or '32_t' in G.SIGS[n] or 'int *' in G.SIGS[n]) else 0xA5A5 if 'uint16_t' in G.SIGS[n] else 0xA5
                if any(v != sent for v in x[c['vl']*(2 if G.OPS[n]['shape']=='sseg' else 1):]):
                    errors.append('%s: write beyond vl' % n)
                    break
    # vsetvl: function of avl, table for the reduction check
    vsl_tab = {}
    for n, lst in by_op.items():
        if G.OPS[n]['shape'] == 'vsetvl':
            seen = {}
            for c, x, y in lst:
                if seen.setdefault(c['avl'], x[1]) != x[1]:
                    errors.append('%s: vl is not a function of avl' % n)
                if x[0] != c['avl']:
                    errors.append('%s: echo mismatch' % n)
            if n == '__riscv_vsetvl_e32m8':
                vsl_tab = {a_: v for a_, v in seen.items()}
    # Coq files
    cdir = D + '/coq'
    os.makedirs(cdir, exist_ok=True)
    for f in ('RvvModel.v', 'DiffLib.v'):
        shutil.copy(os.path.join(LIB, f), cdir)
    files = []
    ncases = {}
    for n, lst in sorted(by_op.items()):
        cs = [c for c, x, y in lst]
        outs = [x if G.OPS[n]['shape'] != 'vsetvl' else [x[1]] for c, x, y in lst]
        table = None
        if G.OPS[n]['shape'] == 'fred':
            need = sorted({c['vl'] for c in cs})
            miss = [v for v in need if v not in vsl_tab]
            if miss:
                errors.append('fred avl without vsetvl table entry: %s' % miss[:5])
            table = 'assoc_def 0 a [' + '; '.join('(%d, %d)' % (k, vsl_tab[k]) for k in need if k in vsl_tab) + ']'
        text, cnt = C.op_file(n, V, cs, outs, table)
        fn = 'Dt%d_%s.v' % (V, n.replace('__riscv_', 'rv_'))
        open(os.path.join(cdir, fn), 'w').write(text)
        files.append(fn)
        ncases[n] = cnt
    env = dict(os.environ)
    def coq(f):
        r = subprocess.run(['python3', '-I', COQC, '-Q', cdir, 'VektoRvv', f], cwd=cdir, capture_output=True, text=True, timeout=7200)
        return f, r.returncode, (r.stdout + r.stderr)[-400:]
    for f in ('RvvModel.v', 'DiffLib.v'):
        fn, rc, msg = coq(f)
        if rc:
            errors.append('coqc %s: %s' % (fn, msg))
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        res = list(ex.map(coq, files))
    bad = [(f, m) for f, rc, m in res if rc]
    for f, m in bad:
        errors.append('coq check failed: %s: %s' % (f, m))
    # v1.6 negative controls are regenerated from the same inputs with exactly one observed active output bit flipped.
    negative_controls = {}
    targets = ['qcp_p_vnclip_wx_i16m4','qcp_p_vsmul_vv_i16m8','qcp_p_vfsgnj_vv_f32m8_mu',
               'qcp_p_vlsseg4e32_v_u32m2x4','qcp_p_vget_v_u32m2x3_u32m2','qcp_p_vset_v_u32m2_u32m2x2',
               'qcp_p_vsseg2e32_v_u32m2x2','qcp_p_vundefined_u32m2x2','qcp_p_copy_vint8m2_t',
               'qcp_p_vlsseg4e32_v_u32m2x4_ustride','qcp_p_vsse32_v_u32m2','qcp_p_vsse32_v_u32m2_ustride']
    negfiles=[]
    if not bad and only is None:
        for n in targets:
            lst=by_op[n]; cs=[c for c,x,y in lst]; outs=[list(x) for c,x,y in lst]
            idx=next(i for i,(c,x,y) in enumerate(lst) if x and (c['vl']>0 or G.OPS[n]['shape'] in ('copy','vget','vset','undefined','whole')))
            outs[idx][0] ^= 1
            txt,_=C.op_file(n,V,cs,outs)
            f='Neg16_%d_%s.v' % (V,n)
            open(os.path.join(cdir,f),'w').write(txt)
            negfiles.append(f)
        for n in ('qcp_p_vsse32_v_u32m2','qcp_p_vsse32_v_u32m2_ustride'):
            lst=by_op[n]; cs=[c for c,x,y in lst]; outs=[list(x) for c,x,y in lst]
            idx=next(i for i,(c,x,y) in enumerate(lst) if c['vl']==2 and c['stride']==8)
            # The word immediately after lane 0 lies in the stride=8 gap.
            outs[idx][cs[idx]['k']//4+1] ^= 1
            txt,_=C.op_file(n,V,cs,outs)
            f='NegFrame_%d_%s.v'%(V,n)
            open(os.path.join(cdir,f),'w').write(txt); negfiles.append(f)
        with cf.ThreadPoolExecutor(a.jobs) as ex:
            nr=list(ex.map(coq,negfiles))
        for f,rc,msg in nr:
            negative_controls[f]=(rc!=0 and 'Unable to unify' in msg)
        if not all(negative_controls.values()): errors.append('v16 negative control did not reject an output mutation')
        # v1.7.0 negative controls: exactly one observed bit flipped in an active output (and, for the sliced store, in a gap byte)
        t17 = ['qcp_p_vlsseg3e16_v_u16m1x3', 'qcp_p_vlsseg2e64_v_u64m1x2_ustride', 'qcp_p_vlsseg4e16_v_u16m1x4_bytes', 'qcp_p_vlse8_v_u8m1',
               'qcp_p_vlseg8e8_v_u8m1x8', 'qcp_p_vsseg3e8_v_u8m1x3', 'qcp_p_vse16_v_u16m1_bytes', 'qcp_p_vse64_v_u64m1_bytes',
               'qcp_p_vle8_v_u8m1_tu', 'qcp_p_vssseg8e8_v_u8m1x8', 'qcp_p_vreinterpret_v_u32m8_u8m8', 'qcp_p_vreinterpret_v_u32m2_u8m2', 'qcp_p_vmax_vv_i8m2', 'qcp_p_vnclipu_wx_u8m1']
        neg17 = []
        for n in t17:
            if n not in by_op:
                continue
            lst = by_op[n]; cs = [c for c, x, y in lst]; outs = [list(x) for c, x, y in lst]
            idx = next(i for i, (c, x, y) in enumerate(lst) if x and (c['vl'] > 0 or G.OPS[n]['shape'] in ('whole',)))
            outs[idx][0] ^= 1
            txt, _ = C.op_file(n, V, cs, outs)
            f = 'Neg17_%d_%s.v' % (V, n); open(os.path.join(cdir, f), 'w').write(txt); neg17.append(f)
        n = 'qcp_p_vssseg8e8_v_u8m1x8'
        if n in by_op:
            lst = by_op[n]; cs = [c for c, x, y in lst]; outs = [list(x) for c, x, y in lst]
            idx = next(i for i, (c, x, y) in enumerate(lst) if c['vl'] == 2 and c['stride'] == 64)
            outs[idx][cs[idx]['k'] + 8] ^= 1       # first gap byte after slice 0
            txt, _ = C.op_file(n, V, cs, outs)
            f = 'NegGap17_%d_%s.v' % (V, n); open(os.path.join(cdir, f), 'w').write(txt); neg17.append(f)
        with cf.ThreadPoolExecutor(a.jobs) as ex:
            nr17 = list(ex.map(coq, neg17))
        for f, rc, msg in nr17:
            negative_controls[f] = (rc != 0 and 'Unable to unify' in msg)
        if not all(negative_controls.values()): errors.append('v1.7.0 negative control did not reject an output mutation')
    total_lanes = sum(len(x) for lst in by_op.values() for c, x, y in lst)
    summary = dict(vlen=V, seed=a.seed, cases=len(cases), ops=len(by_op), cases_per_op=ncases, hw_lane_values=total_lanes,
                   qemu72_equals_qemu1113=same_72_11, tail_policy_diffs=ta_bad, retries=retries, coq_files=len(files),
                   coq_failures=len(bad), negative_controls=negative_controls, errors=errors, seconds=round(time.time() - t0, 1))
    json.dump(summary, open(D + '/summary.json', 'w'), indent=1)
    print(json.dumps({k: v for k, v in summary.items() if k != 'cases_per_op'}))
    sys.exit(1 if errors else 0)


main()
