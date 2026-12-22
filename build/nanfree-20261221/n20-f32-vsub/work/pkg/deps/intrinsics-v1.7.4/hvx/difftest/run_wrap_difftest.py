#!/usr/bin/env python3
"""Differential test of the contracts of the XNNPACK HVX SIMD wrappers (hvx_wrapper_contracts.h, v1.7.1) under qemu-hexagon.
The hardware side (hvx_wrap_dt.c) includes the ORIGINAL pinned headers src/xnnpack/simd/{s8,u8}-hvx.h and calls their functions.
Every run: generate the cases (fixed seed), build for five hardware configurations (qemu 7.2 v67, qemu 11.1.3 v68/v69/v71/v73), run, require
byte-identical output, write Coq data files from the primary results and check them with vm_compute against the named library functions
(hvx_vmaxb/vminb/vmaxub/vminub, hvx_vsplatb, hvx_load_s8/u8, hvx_store_s8/u8, hvx_ld_mix_relb with hvx_some_all / hvx_some_pre / hvx_win,
hvx_vstu_bytes / hvx_vstu_bytes_s); negative control per group.  usage: run_wrap_difftest.py --run-dir DIR --lib-coq-dir DIR --jobs 32"""
import argparse, concurrent.futures, hashlib, json, os, random, re, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent


def find_repo():
    p = HERE
    for _ in range(12):
        if (p / 'research/sol-pipeline-comparison-20261030/tools/ziglang/zig').exists():
            return p
        p = p.parent
    sys.exit('repository root not found')


REPO = find_repo()
TOOLS = REPO / 'research/sol-pipeline-comparison-20261030/tools'
ZIG = TOOLS / 'ziglang/zig'
XNN = REPO / 'benchmark/XNNPACK'
STUB = REPO / 'tools/rvv_ptr_lower/stub-include'
BUILD = REPO / 'build/e2e3-workers-20261106'
ENV_EXEC = REPO / '.local/qcp/env-exec.sh'
COQ_FLAGS_JSON = REPO / '.local/qcp/runtime/coq-flags.json'
HW = [
    ('qemu7.2-v67', TOOLS / 'qemu-hexagon-static', 'v67', 'hexagonv67+hvxv68+hvx_length128b'),
    ('qemu11.1.3-v68', TOOLS / 'qemu-11.1.3-dl/x/usr/bin/qemu-hexagon', 'v68', 'hexagonv68+hvxv68+hvx_length128b'),
    ('qemu11.1.3-v69', TOOLS / 'qemu-11.1.3-dl/x/usr/bin/qemu-hexagon', 'v69', 'hexagonv69+hvxv69+hvx_length128b'),
    ('qemu11.1.3-v71', TOOLS / 'qemu-11.1.3-dl/x/usr/bin/qemu-hexagon', 'v71', 'hexagonv71+hvxv71+hvx_length128b'),
    ('qemu11.1.3-v73', TOOLS / 'qemu-11.1.3-dl/x/usr/bin/qemu-hexagon', 'v73', 'hexagonv73+hvxv73+hvx_length128b'),
]


def sh(cmd, log, cwd=None, timeout=7200, env=None):
    with open(log, 'w') as f:
        r = subprocess.run([str(c) for c in cmd], stdout=f, stderr=subprocess.STDOUT, cwd=cwd, timeout=timeout, env=env)
    return r.returncode


def hx(b):
    return b.hex()


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.groups = {}

    def vec(self, n=128, kind=None):
        r = self.r
        kind = kind or r.choice(['rand', 'rand', 'rand', 'ramp', 'zero', 'ones', 'alt'])
        if kind == 'rand':
            return bytes(r.getrandbits(8) for _ in range(n))
        if kind == 'ramp':
            s = r.randrange(256)
            return bytes((s + i) & 255 for i in range(n))
        if kind == 'zero':
            return bytes(n)
        if kind == 'ones':
            return bytes([255]) * n
        return bytes([0xAA, 0x55] * (n // 2))

    def add(self, group, op, args):
        self.groups.setdefault(group, []).append((op, args))


GROUPS_OPS = {}


def make_cases(seed):
    g = Gen(seed)
    r = g.r

    def pairvec(c):
        return (bytes(((c * 128 + i) >> 8) & 255 for i in range(128)), bytes((c * 128 + i) & 255 for i in range(128)))
    for tag in ('s8', 'u8'):
        T = tag.upper()
        for kind in ('max', 'min'):
            grp = 'w%s_%s' % (kind, tag)
            op = 'W%s_%s' % (kind.upper(), T)
            for c in range(512):                              # all 65536 ordered byte pairs
                a, b = pairvec(c)
                g.add(grp, op, [hx(a), hx(b)])
            for _ in range(100):
                g.add(grp, op, [hx(g.vec()), hx(g.vec())])
            for a in ('zero', 'ones', 'alt'):
                for b in ('zero', 'ones', 'alt', 'ramp'):
                    g.add(grp, op, [hx(g.vec(kind=a)), hx(g.vec(kind=b))])
        for x in (range(-128, 128) if tag == 's8' else range(0, 256)):          # every byte value
            g.add('wset1_' + tag, 'WSET1_' + T, [str(x)])
        for off in range(0, 256):
            for _ in range(2):
                g.add('wloadu_' + tag, 'WLOADU_' + T, [str(off), hx(g.vec(384, 'rand'))])
        for off in range(0, 256):
            for kind in ('rand', 'zero'):
                g.add('wstoreu_' + tag, 'WSTOREU_' + T, [str(off), hx(g.vec(kind=kind))])
        for off in (0, 128, 256):                           # aligned load xnn_load_*: 128-byte aligned addresses only (the contract requires it)
            for _ in range(6):
                g.add('wloada_' + tag, 'WLOADA_' + T, [str(off), hx(g.vec(384, 'rand'))])
        # tail load: the window is [off, off+128); the first n bytes are the defined ones, the rest holds garbage (random)
        for off in (0, 1, 5, 31, 64, 127, 128, 200, 255):
            for n in list(range(1, 129)) + [0]:
                mask = '1' * (off + n) + '0' * (384 - off - n)
                g.add('wltail_' + tag, 'WLTAIL_' + T, [str(off), str(n), hx(g.vec(384, 'rand')), mask])
        # tail store: 16 offsets x all n in 1..128; all offsets 0..127 x 9 lengths; random
        offs16 = [0, 1, 2, 3, 7, 8, 31, 32, 63, 64, 65, 96, 100, 120, 126, 127]
        for off in offs16:
            for n in range(1, 129):
                g.add('wstail_' + tag, 'WSTAIL_' + T, [str(off), str(n), hx(g.vec())])
        for off in range(0, 128):
            for n in (1, 2, 3, 4, 63, 64, 65, 127, 128):
                g.add('wstail_' + tag, 'WSTAIL_' + T, [str(off), str(n), hx(g.vec())])
        for _ in range(200):
            g.add('wstail_' + tag, 'WSTAIL_' + T, [str(r.randrange(0, 256)), str(r.randrange(1, 129)), hx(g.vec())])
        # tail-safe load with a guard page right after the n bytes (+gap): n in 1..128 (then 0), idx in {0, 3, 16}, gap in {0, 1, 7}
        for n in list(range(1, 129)) + [0]:
            for idx in (0, 3, 16):
                for gap in (0, 1, 7):
                    g.add('wlsafe_' + tag, 'WLSAFE_' + T, [str(idx), str(n), str(gap), hx(g.vec(idx + n, 'rand'))])
    return g


COQ_HEAD = '''From Coq Require Import ZArith List String.
From AUXLib Require Import ListLib.
From HvxLib Require Import HvxModel HvxMem HvxExt HvxWrap.
From DiffT Require Import DiffUtil DiffUtilExt.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
'''


def q(s):
    return '"%s"' % s


def zl(x):
    return '(%d)' % x


GROUP_COQ = {}
for tag, fmax, fmin, fload, fstore, cell, vstu_chk in (
        ('s8', 'hvx_vmaxb', 'hvx_vminb', 'hvx_load_s8 (map hvx_s8 (hex2bytes b)) off', 'map (fun z => z mod 256) (hvx_store_s8 (hex2bytes v))',
         'map hvx_s8', 'lbeq (map hvx_s8 (sublist off (off + n) (hex2bytes out))) (hvx_vstu_bytes_s n (hex2bytes v))'),
        ('u8', 'hvx_vmaxub', 'hvx_vminub', 'hvx_load_u8 (hex2bytes b) off', 'hvx_store_u8 (hex2bytes v)',
         '(fun l => l)', 'lbeq (sublist off (off + n) (hex2bytes out)) (hvx_vstu_bytes n (hex2bytes v))')):
    for kind, fn in (('max', fmax), ('min', fmin)):
        GROUP_COQ['w%s_%s' % (kind, tag)] = (
            'string * string * string', lambda c, o: '(%s, %s, %s)' % (q(c[0]), q(c[1]), q(o[0])),
            'let a := fst (fst t) in let b := snd (fst t) in lbeq (%s (hex2bytes a) (hex2bytes b)) (hex2bytes (snd t))' % fn)
    GROUP_COQ['wset1_' + tag] = ('Z * string', lambda c, o: '(%s, %s)' % (zl(int(c[0])), q(o[0])), 'lbeq (hvx_vsplatb (fst t)) (hex2bytes (snd t))')
    GROUP_COQ['wloadu_' + tag] = ('Z * string * string', lambda c, o: '(%s, %s, %s)' % (zl(int(c[0])), q(c[1]), q(o[0])),
                                  'match t with (off, b, out) => lbeq (%s) (hex2bytes out) end' % fload)
    GROUP_COQ['wloada_' + tag] = ('Z * string * string', lambda c, o: '(%s, %s, %s)' % (zl(int(c[0])), q(c[1]), q(o[0])),
                                  'match t with (off, b, out) => lbeq (%s) (hex2bytes out) end' % fload)
    GROUP_COQ['wstoreu_' + tag] = ('Z * string * string', lambda c, o: '(%s, %s, %s)' % (zl(int(c[0])), q(c[1]), q(o[0])),
                                   'match t with (off, v, out) => lbeq (put (sentinel 384) off (%s)) (hex2bytes out) end' % fstore)
    sg = 'true' if tag == 's8' else 'false'
    # the register is related to the partially initialised window (prefix of n defined cells) AND to the fully defined window
    GROUP_COQ['wltail_' + tag] = (
        'Z * Z * string * string * string', lambda c, o: '(%s, %s, %s, %s, %s)' % (zl(int(c[0])), zl(int(c[1])), q(c[2]), q(c[3]), q(o[0])),
        'match t with (off, n, b, m, out) => hvx_ld_mix_relb off (mask2S (hex2bytes b) m %s) (hex2bytes out) && '
        'hvx_ld_mix_relb off (hvx_some_all (%s (hex2bytes b))) (hex2bytes out) end' % (sg, cell))
    GROUP_COQ['wstail_' + tag] = (
        'Z * Z * string * string', lambda c, o: '(%s, %s, %s, %s)' % (zl(int(c[0])), zl(int(c[1])), q(c[2]), q(o[0])),
        'match t with (off, n, v, out) => lbeq (put (sentinel 384) off (hvx_vstu_bytes n (hex2bytes v))) (hex2bytes out) && %s end' % vstu_chk)
    GROUP_COQ['wlsafe_' + tag] = (
        'Z * Z * string * string', lambda c, o: '(%s, %s, %s, %s)' % (zl(int(c[0])), zl(int(c[1])), q(c[3]), q(o[0])),
        'match t with (idx, n, b, out) => hvx_ld_mix_relb 0 (hvx_some_pre (hvx_win (%s (hex2bytes b)) idx n) (128 - n)) (hex2bytes out) end' % cell)


def emit_group(name, rows, ttype, chk):
    return (COQ_HEAD + 'Definition data : list (%s) :=\n[\n%s\n].\n' % (ttype, ';\n'.join(rows)) +
            'Definition chk (t : %s) : bool := %s.\n' % (ttype, chk) +
            'Lemma ok_%s : forallb chk data = true.\nProof. vm_compute. reflexivity. Qed.\n' % name +
            'Print Assumptions ok_%s.\n' % name)


def build_and_run(work, label, qemu, cpu, mcpu, cases_file, env):
    exe = work / ('wdt_' + label)
    rc = sh([ZIG, 'cc', '-target', 'hexagon-linux-musl', '-mcpu=' + mcpu, '-O1', '-static', '-I', XNN, '-I', XNN / 'src', '-I', STUB,
             HERE / 'hvx_wrap_dt.c', '-o', exe], work / ('build_%s.log' % label), env=env, timeout=1800)
    if rc:
        return dict(label=label, status='build-failed', rc=rc)
    out = work / ('hw_%s.txt' % label)
    with open(out, 'w') as f, open(work / ('run_%s.log' % label), 'w') as e:
        r = subprocess.run([str(qemu), '-cpu', cpu, str(exe), str(cases_file)], stdout=f, stderr=e, timeout=3600)
    return dict(label=label, status='ok' if r.returncode == 0 else 'run-failed', rc=r.returncode, out=str(out), sha256=hashlib.sha256(out.read_bytes()).hexdigest())


def coqc(flags, file, log, cwd, timeout=7200):
    return sh(['prlimit', '--as=34359738368', 'timeout', str(timeout), ENV_EXEC] + flags[1:] + [str(file)], log, cwd=cwd, timeout=timeout + 60)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--run-dir', required=True)
    ap.add_argument('--lib-coq-dir', required=True)
    ap.add_argument('--jobs', type=int, default=32)
    ap.add_argument('--seed', type=int, default=20261116)
    a = ap.parse_args()
    run = Path(a.run_dir).resolve()
    work = run / 'wrapdiff'
    work.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(work / 'zigcache'), ZIG_LOCAL_CACHE_DIR=str(work / 'zigcache-l'))
    g = make_cases(a.seed)
    order = list(g.groups)
    flat = [(grp, op, args) for grp in order for (op, args) in g.groups[grp]]
    cases_file = work / 'cases.txt'
    cases_file.write_text('ARCH\n' + '\n'.join(' '.join([op] + args) for _, op, args in flat) + '\n')
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(HW)) as ex:
        results = list(ex.map(lambda h: build_and_run(work, h[0], h[1], h[2], h[3], cases_file, env), HW))
    summary = dict(seed=a.seed, cases=len(flat), hardware=[], groups={})
    if results[0]['status'] != 'ok':
        summary['error'] = 'primary hardware configuration failed: %s' % results[0]
        (work / 'summary.json').write_text(json.dumps(summary, indent=1))
        sys.exit(1)
    lines0 = Path(results[0]['out']).read_text().split('\n')
    summary['arch_line_primary'] = lines0[0]
    hw0 = [l for l in lines0[1:] if l]
    assert len(hw0) == len(flat), (len(hw0), len(flat))
    for res in results:
        e = dict(label=res['label'], status=res['status'])
        if res['status'] == 'ok':
            ls = [l for l in Path(res['out']).read_text().split('\n')[1:] if l]
            e['identical_to_primary'] = ls == hw0
            e['arch_line'] = Path(res['out']).read_text().split('\n')[0]
        summary['hardware'].append(e)
    cdir = work / 'coq'
    cdir.mkdir(exist_ok=True)
    (cdir / 'DiffUtil.v').write_text((HERE / 'DiffUtil.v').read_text())
    (cdir / 'DiffUtilExt.v').write_text((HERE / 'DiffUtilExt.v').read_text())
    flags = json.loads(COQ_FLAGS_JSON.read_text())['flags']
    base = flags + ['-Q', str(Path(a.lib_coq_dir).resolve()), 'HvxLib', '-Q', str(cdir), 'DiffT']
    rc = coqc(base, cdir / 'DiffUtil.v', work / 'coq_DiffUtil.log', cdir) or coqc(base, cdir / 'DiffUtilExt.v', work / 'coq_DiffUtilExt.log', cdir)
    if rc:
        summary['error'] = 'DiffUtil failed'
        (work / 'summary.json').write_text(json.dumps(summary, indent=1))
        sys.exit(1)
    idx, per = 0, {}
    for grp in order:
        rows = []
        ttype, rowf, chk = GROUP_COQ[grp]
        for (op, args) in g.groups[grp]:
            toks = hw0[idx].split()
            assert toks[0] == op, (toks[0], op)
            rows.append(rowf(args, toks[1:]))
            idx += 1
        per[grp] = len(rows)
        (cdir / ('Diff_%s.v' % grp)).write_text(emit_group(grp, rows, ttype, chk))
    summary['groups'] = per

    def run_one(grp):
        return grp, coqc(base, cdir / ('Diff_%s.v' % grp), work / ('coq_%s.log' % grp), cdir)
    fails = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
        for grp, rc in ex.map(run_one, order):
            summary.setdefault('coq', {})[grp] = rc
            if rc:
                fails.append(grp)
    allowed = [l.split()[0] for l in (BUILD / 'assumptions-allowlist.STANDARD.txt').read_text().splitlines() if l.strip() and not l.strip().startswith('#')]
    bad = []
    for grp in order:
        t = (work / ('coq_%s.log' % grp)).read_text()
        if 'Axioms:' not in t and 'Closed under the global context' not in t:
            bad.append((grp, 'no Print Assumptions output'))
        for l in t.splitlines():
            mm = re.match(r'^(\S+)\s*:', l)
            if mm and not l.startswith(' ') and mm.group(1) != 'Axioms':
                nme = mm.group(1)
                if 'addr_of_arrow_field_inv' in nme or not any(nme == x or nme.endswith('.' + x) for x in allowed):
                    bad.append((grp, nme))

    def neg_one(grp):
        txt = (cdir / ('Diff_%s.v' % grp)).read_text()
        i = txt.index('Definition data')
        j = txt.index('[\n', i) + 2
        k = txt.index('\n', j)
        row = txt[j:k]
        m = list(re.finditer(r'"([0-9a-f]+)"', row))[-1]
        s = m.group(1)
        flipped = ('0' if s[0] != '0' else '1') + s[1:]
        (cdir / ('Neg_%s.v' % grp)).write_text(txt[:j] + row[:m.start(1)] + flipped + row[m.end(1):] + txt[k:])
        return grp, coqc(base, cdir / ('Neg_%s.v' % grp), work / ('coq_neg_%s.log' % grp), cdir)
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
        negres = dict(ex.map(neg_one, order))
    summary['negative_control'] = dict(groups=len(order), not_rejected=sorted(k for k, v in negres.items() if v == 0))
    if summary['negative_control']['not_rejected']:
        fails.append('negative-control-not-rejected')
    summary['failed_groups'] = fails
    summary['groups_with_disallowed_axioms'] = bad
    summary['secondary_all_identical'] = all(h.get('identical_to_primary', False) for h in summary['hardware'] if h['status'] == 'ok') and all(h['status'] == 'ok' for h in summary['hardware'])
    summary['function_coverage'] = {
        'hvx_vmaxb': ['wmax_s8'], 'hvx_vminb': ['wmin_s8'], 'hvx_vmaxub': ['wmax_u8'], 'hvx_vminub': ['wmin_u8'], 'hvx_vsplatb': ['wset1_s8', 'wset1_u8'],
        'hvx_load_s8': ['wloadu_s8', 'wloada_s8'], 'hvx_load_u8': ['wloadu_u8', 'wloada_u8'], 'hvx_store_s8': ['wstoreu_s8'], 'hvx_store_u8': ['wstoreu_u8'],
        'hvx_ld_mix_relb(tail)': ['wltail_s8', 'wltail_u8'], 'hvx_win+hvx_some_pre': ['wlsafe_s8', 'wlsafe_u8'],
        'hvx_vstu_bytes': ['wstail_u8', 'wstail_s8'], 'hvx_vstu_bytes_s': ['wstail_s8']}
    summary['cases_per_function'] = {f: sum(per[x] for x in gs) for f, gs in summary['function_coverage'].items()}
    summary['all_groups_ok'] = not fails and not bad and summary['secondary_all_identical']
    (work / 'summary.json').write_text(json.dumps(summary, indent=1))
    print(json.dumps({k: v for k, v in summary.items() if k != 'coq'}, indent=1)[:3000])
    sys.exit(0 if summary['all_groups_ok'] else 1)


main()
