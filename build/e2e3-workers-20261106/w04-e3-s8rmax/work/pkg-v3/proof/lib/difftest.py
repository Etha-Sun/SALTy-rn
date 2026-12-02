"""Differential tests (faithfulness evidence, not proof) of the named Coq functions of the shared intrinsic contract libraries
against the real instructions: NEON on qemu-aarch64, RVV on qemu-riscv64 at VLEN 128/256/512.

For every record printed by the hardware harness, the named Coq function is evaluated with `Compute` in Coq and the two results
are compared; vsetvl_rel (a relation) is checked by a Coq proof per case."""
import json
import os
import re
import subprocess
from pathlib import Path

COQ_HEAD = '''Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import int_auto ListLib.
From RmaxSpec Require Import RmaxSpec.
%s
Local Open Scope Z_scope.
Import ListNotations.
'''

# per record kind: minimal number of cases that must be present (guards against an empty harness)
MIN_CASES = {'VMAX': 4000, 'DUP': 300, 'LD': 600, 'GLOW': 2000, 'GHIGH': 2000, 'VPM': 3000, 'GL': 1000,
             'VSETVL': 150, 'VMAXTU': 200, 'VLE8': 200, 'VLE8M1': 200, 'VMVXS': 200, 'REDMAX': 300}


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
    for m in re.finditer(r'=\s*(.*?)\n\s*:\s', log, re.S):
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
    r = subprocess.run(cc, env=env, capture_output=True, text=True, timeout=600)
    if r.returncode:
        raise RuntimeError('difftest compile failed (%s):\n%s' % (label, r.stderr[-2000:]))
    outs = []
    for qargs in qemu_args_list:
        r = subprocess.run([str(tools / qemu), *qargs[0], str(exe), *qargs[1]], capture_output=True, text=True, timeout=1200)
        if r.returncode:
            raise RuntimeError('difftest run failed (%s %s): rc=%d\n%s' % (label, qargs, r.returncode, r.stderr[-2000:]))
        outs.append(r.stdout)
    return outs


def neon_coq(recs):
    P = []
    P.append('Definition vmax_c : list (list Z * list Z) := [%s].' % '; '.join(
        '(%s, %s)' % (zl(r[:16]), zl(r[16:32])) for r in recs['VMAX']))
    P.append('Compute (map (fun p => map (fun q => zmax (fst q) (snd q)) (combine (fst p) (snd p))) vmax_c).')
    P.append('Compute (map (fun v => repeat v 16) %s).' % zl(r[0] for r in recs['DUP']))
    P.append('Definition ld_c : list (Z * list Z) := [%s].' % '; '.join('(%d, %s)' % (r[0], zl(r[1:49])) for r in recs['LD']))
    P.append('Compute (map (fun p => map (fun i => Znth (fst p + Z.of_nat i) (snd p) 0) (seq 0 16)) ld_c).')
    for tag, lo in (('GLOW', 0), ('GHIGH', 8)):
        P.append('Definition %s_c : list (list Z) := [%s].' % (tag.lower(), '; '.join(zl(r[:16]) for r in recs[tag])))
        args = ' '.join('(Znth %d a 0)' % (lo + k) for k in range(8))
        P.append('Compute (map (fun a => pack8 %s) %s_c).' % (args, tag.lower()))
    P.append('Definition vpm_c : list (Z * Z) := [%s].' % '; '.join('(%d, %d)' % (r[0], r[1]) for r in recs['VPM']))
    ps = lambda w: [('zmax (lane8 %s %d) (lane8 %s %d)' % (w, 2 * k, w, 2 * k + 1)) for k in range(4)]
    P.append('Compute (map (fun p => pack8 %s) vpm_c).' % ' '.join('(%s)' % e for e in ps('(fst p)') + ps('(snd p)')))
    P.append('Compute (map (fun w => lane8 w 0) %s).' % zl(r[0] for r in recs['GL']))
    return COQ_HEAD % 'From RmaxNeon Require Import Model.' + '\n'.join(P) + '\n'


def neon_compare(recs, vals):
    exp = {'VMAX': [r[32:48] for r in recs['VMAX']],
           'DUP': [r[1:17] for r in recs['DUP']],
           'LD': [r[49:65] for r in recs['LD']],
           'GLOW': [[r[16]] for r in recs['GLOW']], 'GHIGH': [[r[16]] for r in recs['GHIGH']],
           'VPM': [[r[2]] for r in recs['VPM']], 'GL': [[r[1]] for r in recs['GL']]}
    got = {'VMAX': [], 'DUP': [], 'LD': [], 'GLOW': [], 'GHIGH': [], 'VPM': [], 'GL': []}
    sizes = [('VMAX', 16), ('DUP', 16), ('LD', 16), ('GLOW', 1), ('GHIGH', 1), ('VPM', 1), ('GL', 1)]
    assert len(vals) == len(sizes), 'unexpected number of Compute results: %d' % len(vals)
    for (tag, w), flat in zip(sizes, vals):
        got[tag] = [flat[i:i + w] for i in range(0, len(flat), w)]
    return exp, got


def rvv_coq(N, recs):
    N8 = N // 8
    P = []
    P.append('Require Import Coq.micromega.Psatz.')
    P.append('From RmaxRvv Require Import Lanes.')
    for i, r in enumerate(recs['VSETVL']):
        P.append('Lemma vsetvl_case_%d : vsetvl_rel %d %d %d /\\ 1 <= %d /\\ %d <= %d.\n'
                 'Proof. unfold vsetvl_rel; lia. Qed.' % (i, N, r[0], r[1], r[1], r[1], r[0]))
    P.append('Definition vmaxtu_c : list (Z * (list Z * list Z)) := [%s].' % '; '.join(
        '(%d, (%s, %s))' % (r[0], zl(r[1:1 + N]), zl(r[1 + N:1 + 2 * N])) for r in recs['VMAXTU']))
    P.append('Compute (map (fun c => vmax_tu_list (fst c) (fst (snd c)) (snd (snd c))) vmaxtu_c).')
    P.append('Definition vle8_c : list (Z * list Z) := [%s].' % '; '.join('(%d, %s)' % (r[0], zl(r[1:1 + N])) for r in recs['VLE8']))
    P.append('Compute (map (fun c => sublist 0 (fst c) (snd c)) vle8_c).')
    P.append('Compute (map (fun x => x) %s).' % zl(r[0] for r in recs['VLE8M1']))
    P.append('Definition vmvxs_c : list (list Z) := [%s].' % '; '.join(zl(r[:N8]) for r in recs['VMVXS']))
    P.append('Compute (map (fun B => Znth 0 B 0) vmvxs_c).')
    P.append('Definition redmax_c : list (Z * (list Z * list Z)) := [%s].' % '; '.join(
        '(%d, (%s, %s))' % (r[0], zl(r[1:1 + N]), zl(r[1 + N:1 + N + N8])) for r in recs['REDMAX']))
    P.append('Compute (map (fun c => rmax_fold (Znth 0 (snd (snd c)) 0) (sublist 0 (fst c) (fst (snd c)))) redmax_c).')
    return COQ_HEAD % '' + '\n'.join(P) + '\n'


def rvv_compare(N, recs, vals):
    N8 = N // 8
    assert len(vals) == 5, 'unexpected number of Compute results: %d' % len(vals)
    exp, got = {}, {}
    exp['VMAXTU'] = [r[1 + 2 * N:1 + 3 * N] for r in recs['VMAXTU']]
    got['VMAXTU'] = [vals[0][i:i + N] for i in range(0, len(vals[0]), N)] if vals[0] else []
    exp['VLE8'], got['VLE8'] = [], []
    flat = vals[1]
    pos = 0
    for r in recs['VLE8']:
        vl = r[0]
        exp['VLE8'].append(r[1 + N:1 + N + vl])
        got['VLE8'].append(flat[pos:pos + vl])
        pos += vl
    exp['VLE8M1'] = [[r[1]] for r in recs['VLE8M1']]
    got['VLE8M1'] = [[x] for x in vals[2]]
    exp['VMVXS'] = [[r[N8]] for r in recs['VMVXS']]
    got['VMVXS'] = [[x] for x in vals[3]]
    exp['REDMAX'] = [[r[1 + N + N8]] for r in recs['REDMAX']]
    got['REDMAX'] = [[x] for x in vals[4]]
    return exp, got


def run_difftest(pkg, run, flags, execute, tools_dir, vlens):
    dt = run / 'difftest'
    dt.mkdir(parents=True, exist_ok=True)
    summary = {'neon': {}, 'rvv': {}}

    def tally(isa, key, kind, exp, got, extra=None):
        assert len(exp) == len(got) == len(exp), '%s %s: case count mismatch' % (isa, kind)
        bad = [i for i, (a, b) in enumerate(zip(exp, got)) if a != b]
        assert len(exp) >= MIN_CASES[kind], '%s %s: only %d cases' % (isa, kind, len(exp))
        assert not bad, '%s %s: %d mismatches, first case %d: hardware=%s coq=%s' % (
            isa, kind, len(bad), bad[0], exp[bad[0]][:20], got[bad[0]][:20])
        summary[isa][key] = {'cases': len(exp), 'mismatches': 0, **(extra or {})}

    # ---- NEON (AArch64, qemu user mode)
    (out,) = build_and_run(tools_dir, run, pkg / 'proof/difftest/neon_dt.c', 'aarch64-linux-musl', [],
                           'qemu-aarch64-static', [([], [])], 'neon_dt')
    (dt / 'neon.out').write_text(out)
    recs = parse(out)
    (dt / 'neon_dt.v').write_text(neon_coq(recs))
    execute(['qcp-env', 'coqc', *flags, dt / 'neon_dt.v'], 'difftest_neon', 900)
    exp, got = neon_compare(recs, coq_values((run / 'difftest_neon.log').read_text()))
    names = {'VMAX': 'vmaxq_s8 = map zmax', 'DUP': 'vdupq_n_s8 = repeat', 'LD': 'vld1q_s8 = Znth(idx+i)',
             'GLOW': 'vget_low_s8 = pack8(a0..a7)', 'GHIGH': 'vget_high_s8 = pack8(a8..a15)',
             'VPM': 'vpmax_s8 = pack8(zmax(lane8..))', 'GL': 'vget_lane_s8(.,0) = lane8(.,0)'}
    for kind, label in names.items():
        tally('neon', label, kind, exp[kind], got[kind])

    # ---- RVV (RISC-V 64, V extension 1.0, qemu user mode)
    qargs = [(['-cpu', 'rv64,v=true,vlen=%d,vext_spec=v1.0' % v], [str(v)]) for v in vlens]
    outs = build_and_run(tools_dir, run, pkg / 'proof/difftest/rvv_dt.c', 'riscv64-linux-musl', ['-mcpu=baseline_rv64+v'],
                         'qemu-riscv64-static', qargs, 'rvv_dt')
    for v, out in zip(vlens, outs):
        (dt / ('rvv%d.out' % v)).write_text(out)
        recs = parse(out)
        (dt / ('rvv%d_dt.v' % v)).write_text(rvv_coq(v, recs))
        execute(['qcp-env', 'coqc', *flags, dt / ('rvv%d_dt.v' % v)], 'difftest_rvv%d' % v, 1800)
        exp, got = rvv_compare(v, recs, coq_values((run / ('difftest_rvv%d.log' % v)).read_text()))
        names = {'VMAXTU': 'vmax_vv_i8m8_tu = vmax_tu_list', 'VLE8': 'vle8_v_i8m8 = sublist 0 vl (defined lanes)',
                 'VLE8M1': 'vle8_v_i8m1(.,1) lane0 = x', 'VMVXS': 'vmv_x_s_i8m1_i8 = Znth 0',
                 'REDMAX': 'vredmax_vs lane0 = rmax_fold(B[0], sublist 0 vl V)'}
        for kind, label in names.items():
            tally('rvv', '%s @VLEN%d' % (label, v), kind, exp[kind], got[kind])
        summary['rvv']['vsetvl_e8m8 satisfies vsetvl_rel @VLEN%d (proved per case)' % v] = {
            'cases': len(recs['VSETVL']), 'mismatches': 0}
        assert len(recs['VSETVL']) >= MIN_CASES['VSETVL']
    (dt / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    return summary
