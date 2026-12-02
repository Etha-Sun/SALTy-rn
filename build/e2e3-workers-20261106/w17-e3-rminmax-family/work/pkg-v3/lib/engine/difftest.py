"""Differential tests (faithfulness evidence, not proof) of the named Coq functions of the shared intrinsic contract libraries
(lib/contracts/{neon,rvv}, lib/coq/{Vspec,NeonModel,NeonLanes,RvvLanes}.v) against the real instructions, for both s8 and u8:
NEON on qemu-aarch64, RVV 1.0 on qemu-riscv64 at several VLEN.

The hardware harnesses (lib/difftest/{neon_dt,rvv_dt}.c) print one record per case.  For every record the named Coq function is
evaluated with `Compute` and compared with the hardware result; vsetvl_rel (a relation) is checked by a Coq proof per case.
Nothing is assumed: a mismatch raises AssertionError with the first offending case.

run_difftest(run, libdir_flags, execute, tools_dir, vlens, srcdir) -> summary dict
  run          Path of the run directory (outputs go to run/difftest, Coq logs to run/<label>.log via `execute`)
  libdir_flags full list of coqc flags: the usual QCP flags (QCP_COQ_FLAGS "flags"[2:]) plus `-Q <compiled VekLib> VekLib`
  execute      execute(command, label, timeout): runs the command, writes run/<label>.log, raises on non-zero rc
  tools_dir    directory holding ziglang/zig, qemu-aarch64-static, qemu-riscv64-static
  vlens        iterable of VLEN in bits (e.g. [128, 256, 512])
  srcdir       directory holding neon_dt.c and rvv_dt.c (W/lib/difftest)"""
import concurrent.futures as cf
import json
import os
import re
import subprocess
from pathlib import Path

NEON_HEAD = '''Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import int_auto ListLib.
From VekLib Require Import Vspec NeonModel.
Local Open Scope Z_scope.
Import ListNotations.
'''

RVV_HEAD = '''Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import int_auto ListLib.
From VekLib Require Import Vspec RvvLanes.
Local Open Scope Z_scope.
Import ListNotations.
'''

# per record kind: minimal number of cases (per type) that must be present (guards against an empty harness)
MIN_CASES = {'VMAX': 4000, 'VMIN': 4000, 'DUP': 300, 'LD': 600, 'GLOW': 2000, 'GHIGH': 2000, 'VPMAX': 3000, 'VPMIN': 3000,
             'GL': 1000,
             'VSETVL': 150, 'VMAXTU': 200, 'VMINTU': 200, 'VLE8': 200, 'VLE8M1': 200, 'VMVXS': 200, 'REDMAX': 300,
             'REDMIN': 300}

NEON_KINDS = ['VMAX', 'VMIN', 'DUP', 'LD', 'GLOW', 'GHIGH', 'VPMAX', 'VPMIN', 'GL']       # order of the Compute commands
RVV_KINDS = ['VMAXTU', 'VMINTU', 'VLE8', 'VLE8M1', 'VMVXS', 'REDMAX', 'REDMIN']


def zl(xs):
    return '[' + '; '.join(str(x) for x in xs) + ']'


def parse(text):
    recs = {}
    for line in text.splitlines():
        parts = line.split()
        if parts:
            recs.setdefault(parts[0], []).append([int(x) for x in parts[1:]])
    return recs


def coq_values(log):
    """All `Compute` results of a coqc log as flat integer lists, in order."""
    out = []
    for m in re.finditer(r'^\s+=\s(.*?)\n\s+:\s', log, re.S | re.M):
        out.append([int(x) for x in re.findall(r'-?\d+', m.group(1))])
    return out


def toolchain(tools_dir, run):
    env = dict(os.environ)
    env['ZIG_GLOBAL_CACHE_DIR'] = str(run / 'zig-cache-global')
    env['ZIG_LOCAL_CACHE_DIR'] = str(run / 'zig-cache-local')
    return env, Path(tools_dir)


def build_and_run(tools_dir, run, src, target, extra, qemu, qemu_args_list, label):
    env, tools = toolchain(tools_dir, run)
    exe = run / 'difftest' / (label + '.elf')
    cc = [str(tools / 'ziglang/zig'), 'cc', '-target', target, *extra, '-O1', '-static', str(src), '-o', str(exe)]
    r = subprocess.run(cc, env=env, capture_output=True, text=True, timeout=900)
    if r.returncode:
        raise RuntimeError('difftest compile failed (%s):\n%s' % (label, r.stderr[-2000:]))
    outs = []
    for qargs in qemu_args_list:
        r = subprocess.run([str(tools / qemu), *qargs[0], str(exe), *qargs[1]], capture_output=True, text=True, timeout=1800)
        if r.returncode:
            raise RuntimeError('difftest run failed (%s %s): rc=%d\n%s' % (label, qargs, r.returncode, r.stderr[-2000:]))
        outs.append(r.stdout)
    return outs


# ---------------------------------------------------------------- NEON
def neon_coq(sfx, recs):
    """Coq file for one element type (sfx = s8|u8); one Compute per kind in NEON_KINDS order."""
    lane = 'lane8s' if sfx == 's8' else 'lane8u'
    zop = {'VMAX': 'zmax', 'VMIN': 'zmin'}
    R = lambda kind: recs[kind + '_' + sfx]
    P = []
    for kind in ('VMAX', 'VMIN'):
        P.append('Definition %s_c : list (list Z * list Z) := [%s].' % (kind.lower(), '; '.join(
            '(%s, %s)' % (zl(r[:16]), zl(r[16:32])) for r in R(kind))))
        P.append('Compute (map (fun p => map (fun q => %s (fst q) (snd q)) (combine (fst p) (snd p))) %s_c).' % (
            zop[kind], kind.lower()))
    P.append('Compute (map (fun v => repeat v 16) %s).' % zl(r[0] for r in R('DUP')))
    P.append('Definition ld_c : list (Z * list Z) := [%s].' % '; '.join('(%d, %s)' % (r[0], zl(r[1:49])) for r in R('LD')))
    P.append('Compute (map (fun p => map (fun i => Znth (fst p + Z.of_nat i) (snd p) 0) (seq 0 16)) ld_c).')
    for kind, lo in (('GLOW', 0), ('GHIGH', 8)):
        P.append('Definition %s_c : list (list Z) := [%s].' % (kind.lower(), '; '.join(zl(r[:16]) for r in R(kind))))
        args = ' '.join('(Znth %d a 0)' % (lo + k) for k in range(8))
        P.append('Compute (map (fun a => pack8 %s) %s_c).' % (args, kind.lower()))
    for kind, op in (('VPMAX', 'zmax'), ('VPMIN', 'zmin')):
        P.append('Definition %s_c : list (Z * Z) := [%s].' % (kind.lower(), '; '.join('(%d, %d)' % (r[0], r[1]) for r in R(kind))))
        ps = lambda w: ['(%s (%s %s %d) (%s %s %d))' % (op, lane, w, 2 * k, lane, w, 2 * k + 1) for k in range(4)]
        P.append('Compute (map (fun p => pack8 %s) %s_c).' % (' '.join(ps('(fst p)') + ps('(snd p)')), kind.lower()))
    P.append('Compute (map (fun w => %s w 0) %s).' % (lane, zl(r[0] for r in R('GL'))))
    return NEON_HEAD + '\n'.join(P) + '\n'


def neon_compare(sfx, recs, vals):
    R = lambda kind: recs[kind + '_' + sfx]
    exp = {'VMAX': [r[32:48] for r in R('VMAX')], 'VMIN': [r[32:48] for r in R('VMIN')],
           'DUP': [r[1:17] for r in R('DUP')], 'LD': [r[49:65] for r in R('LD')],
           'GLOW': [[r[16]] for r in R('GLOW')], 'GHIGH': [[r[16]] for r in R('GHIGH')],
           'VPMAX': [[r[2]] for r in R('VPMAX')], 'VPMIN': [[r[2]] for r in R('VPMIN')], 'GL': [[r[1]] for r in R('GL')]}
    widths = {'VMAX': 16, 'VMIN': 16, 'DUP': 16, 'LD': 16, 'GLOW': 1, 'GHIGH': 1, 'VPMAX': 1, 'VPMIN': 1, 'GL': 1}
    assert len(vals) == len(NEON_KINDS), 'unexpected number of Compute results: %d' % len(vals)
    got = {}
    for kind, flat in zip(NEON_KINDS, vals):
        w = widths[kind]
        got[kind] = [flat[i:i + w] for i in range(0, len(flat), w)]
    return exp, got


# ---------------------------------------------------------------- RVV
def rvv_vsetvl_coq(N, recs):
    P = []
    for i, r in enumerate(recs['VSETVL']):
        P.append('Lemma vsetvl_case_%d : vsetvl_rel %d %d %d /\\ 1 <= %d /\\ %d <= %d.\n'
                 'Proof. unfold vsetvl_rel; lia. Qed.' % (i, N, r[0], r[1], r[1], r[1], r[0]))
    return RVV_HEAD + '\n'.join(P) + '\n'


def rvv_coq(N, sfx, recs):
    """Coq file for one element type (sfx = i8|u8) at VLEN N; one Compute per kind in RVV_KINDS order."""
    N8 = N // 8
    R = lambda kind: recs[kind + '_' + sfx]
    P = []
    for kind, fn in (('VMAXTU', 'vmax_tu_list'), ('VMINTU', 'vmin_tu_list')):
        P.append('Definition %s_c : list (Z * (list Z * list Z)) := [%s].' % (kind.lower(), '; '.join(
            '(%d, (%s, %s))' % (r[0], zl(r[1:1 + N]), zl(r[1 + N:1 + 2 * N])) for r in R(kind))))
        P.append('Compute (map (fun c => %s (fst c) (fst (snd c)) (snd (snd c))) %s_c).' % (fn, kind.lower()))
    P.append('Definition vle8_c : list (Z * list Z) := [%s].' % '; '.join('(%d, %s)' % (r[0], zl(r[1:1 + N])) for r in R('VLE8')))
    P.append('Compute (map (fun c => sublist 0 (fst c) (snd c)) vle8_c).')
    # vle8 m1 with vl == 1 returns cons x T: lane 0 = x
    P.append('Compute (map (fun x => Znth 0 (cons x nil) 0) %s).' % zl(r[0] for r in R('VLE8M1')))
    P.append('Definition vmvxs_c : list (list Z) := [%s].' % '; '.join(zl(r[:N8]) for r in R('VMVXS')))
    P.append('Compute (map (fun B => Znth 0 B 0) vmvxs_c).')
    for kind, fn in (('REDMAX', 'rmax_fold'), ('REDMIN', 'rmin_fold')):
        P.append('Definition %s_c : list (Z * (list Z * list Z)) := [%s].' % (kind.lower(), '; '.join(
            '(%d, (%s, %s))' % (r[0], zl(r[1:1 + N]), zl(r[1 + N:1 + N + N8])) for r in R(kind))))
        P.append('Compute (map (fun c => %s (Znth 0 (snd (snd c)) 0) (sublist 0 (fst c) (fst (snd c)))) %s_c).' % (
            fn, kind.lower()))
    return RVV_HEAD + '\n'.join(P) + '\n'


def rvv_compare(N, sfx, recs, vals):
    N8 = N // 8
    R = lambda kind: recs[kind + '_' + sfx]
    assert len(vals) == len(RVV_KINDS), 'unexpected number of Compute results: %d' % len(vals)
    exp, got = {}, {}
    for i, kind in enumerate(('VMAXTU', 'VMINTU')):
        exp[kind] = [r[1 + 2 * N:1 + 3 * N] for r in R(kind)]
        got[kind] = [vals[i][j:j + N] for j in range(0, len(vals[i]), N)]
    exp['VLE8'], got['VLE8'] = [], []
    pos = 0
    for r in R('VLE8'):
        vl = r[0]
        exp['VLE8'].append(r[1 + N:1 + N + vl])
        got['VLE8'].append(vals[2][pos:pos + vl])
        pos += vl
    assert pos == len(vals[2]), 'VLE8: result length mismatch'
    exp['VLE8M1'] = [[r[1]] for r in R('VLE8M1')]
    got['VLE8M1'] = [[x] for x in vals[3]]
    exp['VMVXS'] = [[r[N8]] for r in R('VMVXS')]
    got['VMVXS'] = [[x] for x in vals[4]]
    exp['REDMAX'] = [[r[1 + N + N8]] for r in R('REDMAX')]
    got['REDMAX'] = [[x] for x in vals[5]]
    exp['REDMIN'] = [[r[1 + N + N8]] for r in R('REDMIN')]
    got['REDMIN'] = [[x] for x in vals[6]]
    return exp, got


def run_difftest(run, libdir_flags, execute, tools_dir, vlens, srcdir):
    run = Path(run)
    srcdir = Path(srcdir)
    vlens = list(vlens)
    flags = list(libdir_flags)
    dt = run / 'difftest'
    dt.mkdir(parents=True, exist_ok=True)
    summary = {'neon': {}, 'rvv': {}}

    def tally(isa, key, kind, exp, got):
        assert len(exp) == len(got), '%s %s: case count mismatch (hardware %d, coq %d)' % (isa, key, len(exp), len(got))
        bad = [i for i, (a, b) in enumerate(zip(exp, got)) if a != b]
        assert len(exp) >= MIN_CASES[kind], '%s %s: only %d cases' % (isa, key, len(exp))
        assert not bad, '%s %s: %d mismatches, first case %d: hardware=%s coq=%s' % (
            isa, key, len(bad), bad[0], exp[bad[0]][:20], got[bad[0]][:20])
        summary[isa][key] = {'cases': len(exp), 'mismatches': 0}

    # ---- hardware harnesses
    (nout,) = build_and_run(tools_dir, run, srcdir / 'neon_dt.c', 'aarch64-linux-musl', [],
                            'qemu-aarch64-static', [([], [])], 'neon_dt')
    (dt / 'neon.out').write_text(nout)
    qargs = [(['-cpu', 'rv64,v=true,vlen=%d,vext_spec=v1.0' % v], [str(v)]) for v in vlens]
    routs = build_and_run(tools_dir, run, srcdir / 'rvv_dt.c', 'riscv64-linux-musl', ['-mcpu=baseline_rv64+v'],
                          'qemu-riscv64-static', qargs, 'rvv_dt')
    nrecs = parse(nout)
    rrecs = {}
    for v, out in zip(vlens, routs):
        (dt / ('rvv%d.out' % v)).write_text(out)
        rrecs[v] = parse(out)

    # ---- Coq files (one per ISA / element type / VLEN), evaluated in parallel
    jobs = []   # (label, file, timeout)
    for sfx in ('s8', 'u8'):
        f = dt / ('neon_%s.v' % sfx)
        f.write_text(neon_coq(sfx, nrecs))
        jobs.append(('difftest_neon_%s' % sfx, f, 900))
    for v in vlens:
        f = dt / ('rvv%d_vsetvl.v' % v)
        f.write_text(rvv_vsetvl_coq(v, rrecs[v]))
        jobs.append(('difftest_rvv%d_vsetvl' % v, f, 900))
        for sfx in ('i8', 'u8'):
            f = dt / ('rvv%d_%s.v' % (v, sfx))
            f.write_text(rvv_coq(v, sfx, rrecs[v]))
            jobs.append(('difftest_rvv%d_%s' % (v, sfx), f, 1800))
    with cf.ThreadPoolExecutor(max_workers=min(len(jobs), 6)) as pool:
        futs = [pool.submit(execute, ['qcp-env', 'coqc', *flags, f], label, tmo) for label, f, tmo in jobs]
        for fu in futs:
            fu.result()

    # ---- NEON comparison
    names = {'VMAX': 'vmaxq_%s = map zmax', 'VMIN': 'vminq_%s = map zmin', 'DUP': 'vdupq_n_%s = repeat',
             'LD': 'vld1q_%s = Znth(idx+i)', 'GLOW': 'vget_low_%s = pack8(a0..a7)', 'GHIGH': 'vget_high_%s = pack8(a8..a15)',
             'VPMAX': 'vpmax_%s = pack8(zmax(lane8..))', 'VPMIN': 'vpmin_%s = pack8(zmin(lane8..))',
             'GL': 'vget_lane_%s(.,0) = lane8(.,0)'}
    for sfx in ('s8', 'u8'):
        log = (run / ('difftest_neon_%s.log' % sfx)).read_text()
        exp, got = neon_compare(sfx, nrecs, coq_values(log))
        for kind in NEON_KINDS:
            tally('neon', names[kind] % sfx, kind, exp[kind], got[kind])

    # ---- RVV comparison
    for v in vlens:
        recs = rrecs[v]
        assert len(recs['VSETVL']) >= MIN_CASES['VSETVL'], 'rvv VSETVL @VLEN%d: only %d cases' % (v, len(recs['VSETVL']))
        # the vsetvl lemmas were all checked by coqc (rc 0); also check the three sections and 1 <= vl <= avl are covered
        avls = [r[0] for r in recs['VSETVL']]
        assert any(a <= v for a in avls) and any(v < a < 2 * v for a in avls) and any(a >= 2 * v for a in avls), \
            'rvv VSETVL @VLEN%d: a section of vsetvl_rel is not covered' % v
        summary['rvv']['vsetvl_e8m8 satisfies vsetvl_rel, 1<=vl<=avl @VLEN%d (proved per case)' % v] = {
            'cases': len(recs['VSETVL']), 'mismatches': 0}
        for sfx, tn in (('i8', 'i8'), ('u8', 'u8')):
            u = 'u' if sfx == 'u8' else ''
            nm = {'VMAXTU': 'vmax%s_vv_%sm8_tu = vmax_tu_list (all lanes)' % (u, tn),
                  'VMINTU': 'vmin%s_vv_%sm8_tu = vmin_tu_list (all lanes)' % (u, tn),
                  'VLE8': 'vle8_v_%sm8 = sublist 0 vl (defined lanes)' % tn,
                  'VLE8M1': 'vle8_v_%sm1(.,1) lane0 = x' % tn,
                  'VMVXS': 'vmv_x_s_%sm1_%s = Znth 0' % (tn, tn),
                  'REDMAX': 'vredmax%s_vs_%sm8_%sm1 lane0 = rmax_fold(B[0], sublist 0 vl V)' % (u, tn, tn),
                  'REDMIN': 'vredmin%s_vs_%sm8_%sm1 lane0 = rmin_fold(B[0], sublist 0 vl V)' % (u, tn, tn)}
            log = (run / ('difftest_rvv%d_%s.log' % (v, sfx))).read_text()
            exp, got = rvv_compare(v, sfx, recs, coq_values(log))
            for kind in RVV_KINDS:
                tally('rvv', '%s @VLEN%d' % (nm[kind], v), kind, exp[kind], got[kind])
    (dt / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    return summary
