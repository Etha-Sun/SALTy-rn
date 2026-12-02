"""Differential test (faithfulness evidence, NOT a proof) of the named Coq functions of the SSE intrinsic contract library
shim/x86/SseLanes.v (sse_loadu_lanes, sse_loadl_lanes, sse_add/sub/mul_lanes, sse_unpacklo/movelh/movehl_lanes,
sse_storeu/storel/store_ss_vals, with ib_write for the stores) against the real instructions (gcc, native x86-64).

Method: proof/difftest/sse_dt.c prints the observed behaviour of _mm_add_ps ... _mm_store_ss (MXCSR set and read back);
the Coq functions are evaluated with `Compute` in coqc (QCP environment, Flocq binary32, round-to-nearest-even) on the same inputs
and compared bit for bit, except that a NaN model lane only requires some NaN in hardware (payload/sign are not modelled).
Negative controls (all must be DETECTED): swapped sub operands, add/mul rounding toward zero, loadu shifted by one lane, storeu at
offset+1, movelh<->movehl swapped, unpacklo replaced by movelh; real hardware with MXCSR = RZ, and with DAZ+FTZ, against the RNE model.

Usage (development): python3 proof/lib/sse_difftest.py --run-dir <dir> [--seeds 1 2] [--no-control]
(run through .local/qcp/env-exec.sh so that qcp-env and QCP_COQ_FLAGS exist)."""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

LOGS_PREFIX = 'ssedt-'
MXCSR_RNE = 0x1f80
MXCSR_RZ = 0x7f80
MXCSR_DAZFTZ = 0x9fc0

BIN = ['ADD', 'SUB', 'MUL', 'UNPACKLO', 'MOVELH', 'MOVEHL']
ALL = BIN + ['LOADU', 'LOADL', 'STOREU', 'STOREL', 'STORESS']
MIN_RECORDS = {'ADD': 5000, 'SUB': 5000, 'MUL': 5000, 'UNPACKLO': 3000, 'MOVELH': 3000, 'MOVEHL': 3000,
               'LOADU': 1000, 'LOADL': 1000, 'STOREU': 1000, 'STOREL': 1000, 'STORESS': 1000}
FULL_NAMES = {'ADD': '_mm_add_ps = sse_add_lanes', 'SUB': '_mm_sub_ps = sse_sub_lanes', 'MUL': '_mm_mul_ps = sse_mul_lanes',
              'UNPACKLO': '_mm_unpacklo_ps = sse_unpacklo_lanes', 'MOVELH': '_mm_movelh_ps = sse_movelh_lanes',
              'MOVEHL': '_mm_movehl_ps = sse_movehl_lanes', 'LOADU': '_mm_loadu_ps = sse_loadu_lanes',
              'LOADL': '_mm_loadl_pi = sse_loadl_lanes', 'STOREU': '_mm_storeu_ps = ib_write(L,s,sse_storeu_vals)',
              'STOREL': '_mm_storel_pi = ib_write(L,s,sse_storel_vals)', 'STORESS': '_mm_store_ss = ib_write(L,s,sse_store_ss_vals)'}
BINFUN = {'ADD': 'sse_add_lanes', 'SUB': 'sse_sub_lanes', 'MUL': 'sse_mul_lanes', 'UNPACKLO': 'sse_unpacklo_lanes',
          'MOVELH': 'sse_movelh_lanes', 'MOVEHL': 'sse_movehl_lanes'}
STOREFUN = {'STOREU': 'sse_storeu_vals', 'STOREL': 'sse_storel_vals', 'STORESS': 'sse_store_ss_vals'}

COQ_HEAD = '''Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From IbSpec Require Import IbSpec.
%sRequire Import Flocq.IEEE754.BinarySingleNaN.
Require Import Flocq.IEEE754.Binary.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
'''

COQ_MUTANTS = '''
Definition fp32_add_rz : fp32 -> fp32 -> fp32 := Binary.Bplus 24 128 eq_refl eq_refl fp32_binary_nan mode_ZR.
Definition fp32_mul_rz : fp32 -> fp32 -> fp32 := Binary.Bmult 24 128 eq_refl eq_refl fp32_binary_nan mode_ZR.
Definition m_sub_swap (X Y : list Z) : list Z := sse_sub_lanes Y X.
Definition m_add_rz (X Y : list Z) : list Z :=
  lanes 4 (fun i => sse_lane (fp32_add_rz (sse_f32 (Znth i X 0)) (sse_f32 (Znth i Y 0)))).
Definition m_mul_rz (X Y : list Z) : list Z :=
  lanes 4 (fun i => sse_lane (fp32_mul_rz (sse_f32 (Znth i X 0)) (sse_f32 (Znth i Y 0)))).
Definition m_loadu_shift (F : list fp32) (k : Z) : list Z := sse_loadu_lanes F (k + 1).
Definition m_storeu_off (L : list fp32) (s : Z) (V : list Z) : list fp32 := firstn 12 (ib_write L (s + 1) (sse_storeu_vals V)).
'''


def zl(xs):
    return '[' + '; '.join(str(x) for x in xs) + ']'


def parse_hw(text):
    scal, recs = {}, {}
    for line in text.splitlines():
        line = line.strip()
        if not line:
            continue
        head, *groups = line.split('|')
        parts = head.split()
        kind, hdr = parts[0], [int(x) for x in parts[1:]]
        if kind == 'MXCSR':
            scal[kind] = hdr[0]
            continue
        recs.setdefault(kind, []).append((hdr, [[int(x) for x in g.split()] for g in groups]))
    return scal, recs


def coq_values(log):
    out = []
    for m in re.finditer(r'=\s*(.*?)\n\s*:\s', log, re.S):
        out.append([int(x) for x in re.findall(r'-?\d+', m.group(1))])
    return out


def is_nan(b):
    return (b >> 23) & 0xFF == 0xFF and (b & 0x7FFFFF) != 0


CHUNK = 40


class Src:
    def __init__(self, lanes_import):
        self.P = [COQ_HEAD % lanes_import]
        self.ev = []
        self.groups = []
        self.chunks = {}

    def data(self, name, typ, items):
        n = 0
        for i in range(0, len(items), CHUNK):
            self.P.append('Definition %s_%d : %s := [%s].' % (name, n, typ, '; '.join(items[i:i + CHUNK])))
            n += 1
        self.chunks[name] = n

    def comp(self, name, template):
        for n in range(self.chunks[name]):
            self.ev.append('Compute (%s).' % (template % ('%s_%d' % (name, n))))
        self.groups.append(self.chunks[name])

    def text(self):
        return '\n'.join(self.P) + '\n' + '\n'.join(self.ev) + '\n'


def coq_source(recs, mutants, lanes_import):
    s = Src(lanes_import)
    TB = 'list (list Z * list Z)'
    for k in BIN:
        s.data(k.lower(), TB, ['(%s, %s)' % (zl(g[0]), zl(g[1])) for h, g in recs[k]])
    s.data('loadu', 'list (Z * list Z)', ['(%d, %s)' % (h[0], zl(g[0])) for h, g in recs['LOADU']])
    s.data('loadl', 'list (list Z * list Z)', ['(%s, %s)' % (zl(g[0]), zl(g[1])) for h, g in recs['LOADL']])
    for k in STOREFUN:
        s.data(k.lower(), 'list (Z * (list Z * list Z))', ['(%d, (%s, %s))' % (h[0], zl(g[0]), zl(g[1])) for h, g in recs[k]])
    BINT = 'flat_map (fun c => %s (fst c) (snd c)) %%s'
    LOADU = 'flat_map (fun c => %s (map fp32_of_bits (snd c)) (fst c)) %%s'
    LOADL = 'flat_map (fun c => %s (fst c) (map fp32_of_bits (snd c))) %%s'
    STORE = ('flat_map (fun c => map bits_of_fp32 (ib_write (map fp32_of_bits (snd (snd c))) (fst c) (%s (fst (snd c))))) %%s')
    for k in BIN:
        s.comp(k.lower(), BINT % BINFUN[k])
    s.comp('loadu', LOADU % 'sse_loadu_lanes')
    s.comp('loadl', LOADL % 'sse_loadl_lanes')
    for k in STOREFUN:
        s.comp(k.lower(), STORE % STOREFUN[k])
    if mutants:
        s.P.append(COQ_MUTANTS)
        s.comp('sub', BINT % 'm_sub_swap')
        s.comp('add', BINT % 'm_add_rz')
        s.comp('mul', BINT % 'm_mul_rz')
        s.comp('loadu', LOADU % 'm_loadu_shift')
        s.comp('storeu', ('flat_map (fun c => map bits_of_fp32 (m_storeu_off (map fp32_of_bits (snd (snd c))) (fst c) (fst (snd c)))) %s'))
        s.comp('movelh', BINT % 'sse_movehl_lanes')     # control: hardware movelh vs the movehl model
        s.comp('unpacklo', BINT % 'sse_movelh_lanes')   # control: hardware unpacklo vs the movelh model
    return s.text(), s.groups


def regroup(vals, groups):
    assert len(vals) == sum(groups), 'unexpected number of Compute results: %d vs %d' % (len(vals), sum(groups))
    out, pos = [], 0
    for g in groups:
        out.append([x for v in vals[pos:pos + g] for x in v])
        pos += g
    return out


def split_flat(flat, lens):
    out, pos = [], 0
    for n in lens:
        out.append(flat[pos:pos + n])
        pos += n
    assert pos == len(flat), 'Coq output length %d != expected %d' % (len(flat), pos)
    return out


def hw_outputs(recs):
    hw = {}
    for k in BIN:
        hw[k] = [g[2] for h, g in recs[k]]
    hw['LOADU'] = [g[1] for h, g in recs['LOADU']]
    hw['LOADL'] = [g[2] for h, g in recs['LOADL']]
    for k in STOREFUN:
        hw[k] = [g[2] for h, g in recs[k]]
    for k in ('ADD', 'SUB', 'MUL', 'UNPACKLO', 'MOVELH', 'MOVEHL', 'LOADL'):
        assert all(len(x) == 4 for x in hw[k])
    assert all(len(x) == 4 for x in hw['LOADU'])
    for k in STOREFUN:
        assert all(len(x) == 12 and len(g[1]) == 12 and len(g[0]) == 4 for x, (h, g) in zip(hw[k], recs[k]))
    return hw


def compare(real, model):
    rbad = lbad = lanes = relaxed = payload = 0
    first = None
    for ci, (r, m) in enumerate(zip(real, model)):
        assert len(r) == len(m)
        bad = False
        for li, (a, b) in enumerate(zip(r, m)):
            lanes += 1
            if is_nan(b):
                relaxed += 1
                if not is_nan(a):
                    bad = True
                    lbad += 1
                    first = first or (ci, li, a, b)
                elif a != b:
                    payload += 1
            elif a != b:
                bad = True
                lbad += 1
                first = first or (ci, li, a, b)
        rbad += bad
    return rbad, lbad, lanes, relaxed, payload, first


def build_hw(run, src):
    exe = run / 'difftest' / 'sse_dt.elf'
    cc = ['gcc', '-O1', '-msse2', '-mno-fma', '-ffp-contract=off', str(src), '-o', str(exe)]
    r = subprocess.run(cc, capture_output=True, text=True, timeout=600)
    if r.returncode:
        raise RuntimeError('sse_dt compile failed:\n%s' % r.stderr[-2000:])
    return exe


def run_hw(exe, seed, mxcsr):
    r = subprocess.run([str(exe), str(seed), hex(mxcsr)], capture_output=True, text=True, timeout=1200)
    if r.returncode:
        raise RuntimeError('sse_dt run failed (seed=%d mxcsr=%#x): rc=%d\n%s' % (seed, mxcsr, r.returncode, r.stderr[-2000:]))
    return r.stdout


def run_sse_difftest(pkg, run, flags, execute, seeds, control=True):
    pkg, run = Path(pkg), Path(run)
    dt = run / 'difftest'
    dt.mkdir(parents=True, exist_ok=True)
    flags = list(map(str, flags))
    if 'IbSpec' not in flags:
        d = dt / 'ibspec'
        d.mkdir(exist_ok=True)
        shutil.copyfile(pkg / 'proof/bridge/IbSpec/IbSpec.v', d / 'IbSpec.v')
        flags = flags + ['-Q', str(d), 'IbSpec']
        execute(['qcp-env', 'coqc', *flags, d / 'IbSpec.v'], 'difftest_sse_ibspec', 900)
    d = dt / 'ssel'
    d.mkdir(exist_ok=True)
    shutil.copyfile(pkg / 'shim/x86/SseLanes.v', d / 'SseLanes.v')
    flags = flags + ['-Q', str(d), 'SseLanesDT']
    execute(['qcp-env', 'coqc', *flags, d / 'SseLanes.v'], 'difftest_sse_lanes', 900)
    lanes_import = 'From SseLanesDT Require Import SseLanes.\n'
    exe = build_hw(run, pkg / 'proof/difftest/sse_dt.c')
    summary = {'rounding_mode': 'RNE (MXCSR 0x1f80: all exceptions masked, RC=RNE, DAZ=0, FTZ=0; set and read back by the harness)',
               'compiler': subprocess.run(['gcc', '--version'], capture_output=True, text=True).stdout.splitlines()[0],
               'functions': {}, 'seeds': list(seeds), 'negative_control': {}}
    failures = []
    for si, seed in enumerate(seeds):
        out = run_hw(exe, seed, MXCSR_RNE)
        (dt / ('sse_seed%d.out' % seed)).write_text(out)
        scal, recs = parse_hw(out)
        assert scal['MXCSR'] == MXCSR_RNE, 'harness sanity failed: MXCSR=%#x' % scal['MXCSR']
        for k, mn in MIN_RECORDS.items():
            assert len(recs[k]) >= mn, 'seed %d %s: only %d records' % (seed, k, len(recs[k]))
        mutants = control and si == 0
        src, groups = coq_source(recs, mutants, lanes_import)
        (dt / ('sse_seed%d_dt.v' % seed)).write_text(src)
        lab = 'difftest_sse_seed%d' % seed
        execute(['qcp-env', 'coqc', *flags, dt / ('sse_seed%d_dt.v' % seed)], lab, 3600)
        vals = regroup(coq_values((run / (lab + '.log')).read_text()), groups)
        nreal = len(ALL)
        assert len(vals) == (nreal + 7 if mutants else nreal)
        hw = hw_outputs(recs)
        lens = {k: [len(x) for x in hw[k]] for k in ALL}
        for k, flat in zip(ALL, vals[:nreal]):
            model = split_flat(flat, lens[k])
            rb, lb, lanes, rel, pay, first = compare(hw[k], model)
            e = summary['functions'].setdefault(FULL_NAMES[k], {'records': 0, 'lanes_compared': 0, 'record_mismatches': 0,
                                                               'lane_mismatches': 0, 'nan_model_lanes_relaxed': 0,
                                                               'nan_payload_or_sign_differs_from_model': 0})
            e['records'] += len(hw[k])
            e['lanes_compared'] += lanes
            e['record_mismatches'] += rb
            e['lane_mismatches'] += lb
            e['nan_model_lanes_relaxed'] += rel
            e['nan_payload_or_sign_differs_from_model'] += pay
            if rb:
                failures.append('seed %d %s: %d record mismatches, first (case,lane,hw,coq)=%s' % (seed, k, rb, first))
        if mutants:
            nc = summary['negative_control']
            names = ['SUB', 'ADD', 'MUL', 'LOADU', 'STOREU', 'MOVELH', 'UNPACKLO']
            what = ['sub with swapped operands', 'add rounding toward zero', 'mul rounding toward zero',
                    'loadu shifted by one lane', 'storeu written at offset s+1', 'movelh modelled as movehl',
                    'unpacklo modelled as movelh']
            for k, w, flat in zip(names, what, vals[nreal:]):
                rb, lb, lanes, rel, pay, first = compare(hw[k], split_flat(flat, lens[k]))
                nc['mutant: ' + w] = {'record_mismatches': rb, 'lane_mismatches': lb, 'detected': rb > 0}
            for tag, csr in (('MXCSR=RZ', MXCSR_RZ), ('MXCSR=DAZ+FTZ', MXCSR_DAZFTZ)):
                out1 = run_hw(exe, seed, csr)
                (dt / ('sse_seed%d.%s.out' % (seed, tag.replace('=', '_').replace('+', '_')))).write_text(out1)
                scal1, recs1 = parse_hw(out1)
                assert scal1['MXCSR'] == csr, 'hardware control: MXCSR %#x' % scal1['MXCSR']
                for k in ('ADD', 'SUB', 'MUL'):
                    assert [g[:2] for h, g in recs1[k]] == [g[:2] for h, g in recs[k]], 'inputs differ between runs'
                hw1 = hw_outputs(recs1)
                for k, flat in zip(ALL, vals[:nreal]):
                    if k not in ('ADD', 'SUB', 'MUL'):
                        continue
                    rb, lb, lanes, rel, pay, first = compare(hw1[k], split_flat(flat, lens[k]))
                    nc['hardware %s vs RNE model: %s' % (tag, k)] = {'record_mismatches': rb, 'lane_mismatches': lb, 'detected': rb > 0}
            undetected = [n for n, r in nc.items() if not r['detected']]
            summary['negative_control_all_detected'] = not undetected
            if undetected:
                failures.append('negative control NOT detected: %s' % undetected)
    (dt / 'sse_summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    if failures:
        raise AssertionError('SSE difftest failed:\n' + '\n'.join(failures))
    return summary


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--run-dir', type=Path, required=True)
    ap.add_argument('--seeds', type=int, nargs='*', default=[1])
    ap.add_argument('--no-control', action='store_true')
    args = ap.parse_args()
    pkg = Path(__file__).resolve().parents[2]
    run = args.run_dir.resolve()
    run.mkdir(parents=True, exist_ok=True)
    logs = pkg / 'logs'
    logs.mkdir(exist_ok=True)
    cfg = json.loads(Path(os.environ['QCP_COQ_FLAGS']).read_text())
    flags = cfg['flags'][2:]

    def execute(command, label, timeout=180):
        command = list(map(str, command))
        cwd = run / 'jobs' / label
        cwd.mkdir(parents=True, exist_ok=True)
        log = run / (label + '.log')
        with log.open('w') as o:
            r = subprocess.run(command, cwd=cwd, stdout=o, stderr=o, timeout=timeout)
        shutil.copyfile(log, logs / (LOGS_PREFIX + label + '.log'))
        print(label, r.returncode, flush=True)
        if r.returncode:
            raise RuntimeError(log.read_text()[-3000:])

    s = run_sse_difftest(pkg, run, flags, execute, args.seeds, control=not args.no_control)
    print(json.dumps(s, indent=2))


if __name__ == '__main__':
    try:
        main()
    except Exception as e:  # noqa: BLE001
        print('FAILED:', e, file=sys.stderr)
        sys.exit(1)
