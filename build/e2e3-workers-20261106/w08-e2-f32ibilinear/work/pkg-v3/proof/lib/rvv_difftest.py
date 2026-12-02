"""Differential test (faithfulness evidence, NOT a proof) of the named Coq functions used by the RVV intrinsic contracts of
xnn_f32_ibilinear_ukernel__rvv_u4v (e32, LMUL=4; vsetvl_rel, vle_lanes, vsub_lanes, vadd_lanes, vmulf_lanes, vse_vals, defined in
proof/bridge/IbSpec/IbSpec.v or, in the newer layout, shim/rvv/RvvLanes.v; plus ib_write from IbSpec.v) against the real RVV instructions (qemu-riscv64 user mode at VLEN 128/256/512).

Method (as W04's difftest.py): proof/difftest/rvv_dt.c prints the observed behaviour of the real intrinsics; the Coq model
functions are evaluated with `Compute` (vm_compute) inside coqc (QCP environment, Flocq binary32 model, round-to-nearest-even)
on the same inputs; the results are compared bit for bit, except that a NaN model lane only requires some NaN in hardware.
Lanes >= vl (tail) are never compared: the contract leaves them arbitrary. vsetvl_rel is proved per observed case by lia.
Negative controls: mutated Coq models (swapped vsub operands, round-toward-zero add/mul, shifted vle, off-by-one vse offset,
strict / exact-ceil vsetvl) and the real hardware run with frm=RTZ must all be DETECTED (nonzero mismatches).

Usage (development):  python3 proof/lib/rvv_difftest.py --run-dir <dir> [--vlens 128 256 512] [--no-control]
(run through .local/qcp/env-exec.sh or `dev/e`, so that qcp-env and QCP_COQ_FLAGS exist)."""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

LOGS_PREFIX = 'rvvdt-'

MIN_RECORDS = {'VSETVL': 150, 'VLE': 400, 'VSUB': 400, 'VADD': 400, 'VMULF': 400, 'VSE': 400}
KINDS = ['VLE', 'VSUB', 'VADD', 'VMULF', 'VSE']
FULL_NAMES = {'VLE': 'vle32_v_f32m4 = vle_lanes (via vse of the loaded register)',
              'VSUB': 'vfsub_vv_f32m4 = vsub_lanes', 'VADD': 'vfadd_vv_f32m4 = vadd_lanes',
              'VMULF': 'vfmul_vf_f32m4 = vmulf_lanes', 'VSE': 'vse32_v_f32m4 = ib_write(L, s, vse_vals)'}

COQ_HEAD = '''Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From IbSpec Require Import IbSpec.
Require Import Flocq.IEEE754.BinarySingleNaN.
Require Import Flocq.IEEE754.Binary.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
'''

# mutants of the model (negative control); never used for the real comparison
COQ_MUTANTS = '''
Definition fp32_add_rz : fp32 -> fp32 -> fp32 := Binary.Bplus 24 128 eq_refl eq_refl fp32_binary_nan mode_ZR.
Definition fp32_mul_rz : fp32 -> fp32 -> fp32 := Binary.Bmult 24 128 eq_refl eq_refl fp32_binary_nan mode_ZR.
Definition m_vsub_swap (vl : Z) (A B : list Z) : list Z := vsub_lanes vl B A.
Definition m_vadd_rz (vl : Z) (A B : list Z) : list Z :=
  lanes vl (fun i => lane_of_f32 (fp32_add_rz (f32_of_lane (Znth i A 0)) (f32_of_lane (Znth i B 0)))).
Definition m_vmulf_rz (vl : Z) (A : list Z) (s : fp32) : list Z :=
  lanes vl (fun i => lane_of_f32 (fp32_mul_rz (f32_of_lane (Znth i A 0)) s)).
Definition m_vle_shift (vl k : Z) (F : list fp32) : list Z := vle_lanes vl (k + 1) F.
Definition m_vse_off (L : list fp32) (s : Z) (X : list fp32) : list fp32 := ib_write L (s + 1) X.
Definition m_vsl_strict (N avl vl : Z) : Z := if Z.eqb vl avl then 1 else 0.
Definition m_vsl_ceil (N avl vl : Z) : Z :=
  if Z.leb avl N then (if Z.eqb vl avl then 1 else 0)
  else if Z.ltb avl (2 * N) then (if Z.eqb vl ((avl + 1) / 2) then 1 else 0)
  else (if Z.eqb vl N then 1 else 0).
'''


def zl(xs):
    return '[' + '; '.join(str(x) for x in xs) + ']'


def parse_hw(text):
    """-> (scalars, recs): recs[kind] = list of (header ints, [group ints, ...])."""
    scal, recs = {}, {}
    for line in text.splitlines():
        line = line.strip()
        if not line:
            continue
        head, *groups = line.split('|')
        parts = head.split()
        kind, hdr = parts[0], [int(x) for x in parts[1:]]
        if kind in ('FRM', 'VLMAX', 'GUARD'):
            scal[kind] = hdr[0]
            continue
        recs.setdefault(kind, []).append((hdr, [[int(x) for x in g.split()] for g in groups]))
    return scal, recs


def coq_values(log):
    """All `Compute` results of a coqc log as flat integer lists, in order."""
    out = []
    for m in re.finditer(r'=\s*(.*?)\n\s*:\s', log, re.S):
        out.append([int(x) for x in re.findall(r'-?\d+', m.group(1))])
    return out


def is_nan(b):
    return (b >> 23) & 0xFF == 0xFF and (b & 0x7FFFFF) != 0


CHUNK = 40   # records per Compute (vm_compute / flat_map overflow the stack on long lists)


def coq_source(N, recs, mutants, lanes_import=''):
    """-> (coq text, groups): groups[i] = number of consecutive Compute outputs that form the i-th logical result."""
    P = [COQ_HEAD.replace('Require Import Flocq.IEEE754.BinarySingleNaN.', lanes_import + 'Require Import Flocq.IEEE754.BinarySingleNaN.')]
    # vsetvl_rel (relation): one proof per observed case, together with the other conjuncts of the contract postcondition
    for i, (h, _) in enumerate(recs['VSETVL']):
        avl, vl = h
        P.append('Lemma vsetvl_case_%d : vsetvl_rel %d %d %d /\\ (0 < %d -> 1 <= %d /\\ %d <= %d) /\\ %d <= %d.\n'
                 'Proof. unfold vsetvl_rel; lia. Qed.' % (i, N, avl, vl, avl, vl, vl, avl, vl, N))
    ev, groups = [], []
    chunks = {}   # data name -> number of chunks

    def data(name, typ, items):
        n = 0
        for i in range(0, len(items), CHUNK):
            P.append('Definition %s_%d : %s := [%s].' % (name, n, typ, '; '.join(items[i:i + CHUNK])))
            n += 1
        chunks[name] = n

    def comp(name, template):
        for n in range(chunks[name]):
            ev.append('Compute (%s).' % (template % ('%s_%d' % (name, n))))
        groups.append(chunks[name])

    data('vle', 'list (Z * (Z * list Z))', ['(%d, (%d, %s))' % (h[0], h[1], zl(g[0])) for h, g in recs['VLE']])
    data('vsub', 'list (Z * (list Z * list Z))', ['(%d, (%s, %s))' % (h[0], zl(g[0]), zl(g[1])) for h, g in recs['VSUB']])
    data('vadd', 'list (Z * (list Z * list Z))', ['(%d, (%s, %s))' % (h[0], zl(g[0]), zl(g[1])) for h, g in recs['VADD']])
    data('vmulf', 'list (Z * (Z * list Z))', ['(%d, (%d, %s))' % (h[0], h[1], zl(g[0])) for h, g in recs['VMULF']])
    data('vse', 'list (Z * (Z * (list Z * list Z)))', ['(%d, (%d, (%s, %s)))' % (h[0], h[1], zl(g[0]), zl(g[1])) for h, g in recs['VSE']])
    VLE = 'flat_map (fun c => %s (fst c) (fst (snd c)) (map fp32_of_bits (snd (snd c)))) %%s'
    VBIN = 'flat_map (fun c => %s (fst c) (fst (snd c)) (snd (snd c))) %%s'
    VMUL = 'flat_map (fun c => %s (fst c) (snd (snd c)) (fp32_of_bits (fst (snd c)))) %%s'
    VSE = ('flat_map (fun c => map bits_of_fp32 (%s (map fp32_of_bits (snd (snd (snd c)))) (fst (snd c))'
           ' (vse_vals (fst c) (fst (snd (snd c)))))) %%s')
    comp('vle', VLE % 'vle_lanes')
    comp('vsub', VBIN % 'vsub_lanes')
    comp('vadd', VBIN % 'vadd_lanes')
    comp('vmulf', VMUL % 'vmulf_lanes')
    comp('vse', VSE % 'ib_write')
    if mutants:
        P.append(COQ_MUTANTS)
        comp('vsub', VBIN % 'm_vsub_swap')
        comp('vadd', VBIN % 'm_vadd_rz')
        comp('vmulf', VMUL % 'm_vmulf_rz')
        comp('vle', VLE % 'm_vle_shift')
        comp('vse', VSE % 'm_vse_off')
        P.append('Definition vsl_c : list (Z * Z) := [%s].' % '; '.join('(%d, %d)' % tuple(h) for h, _ in recs['VSETVL']))
        ev.append('Compute (map (fun c => m_vsl_strict %d (fst c) (snd c)) vsl_c).' % N)
        groups.append(1)
        ev.append('Compute (map (fun c => m_vsl_ceil %d (fst c) (snd c)) vsl_c).' % N)
        groups.append(1)
    return '\n'.join(P) + '\n' + '\n'.join(ev) + '\n', groups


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


def expected_and_inputs(N, recs):
    """hardware lanes per case (the compared part only) and the Coq output lengths."""
    hw, lens = {}, {}
    hw['VLE'] = [g[1] for h, g in recs['VLE']]
    hw['VSUB'] = [g[2] for h, g in recs['VSUB']]
    hw['VADD'] = [g[2] for h, g in recs['VADD']]
    hw['VMULF'] = [g[1] for h, g in recs['VMULF']]
    hw['VSE'] = [g[2] for h, g in recs['VSE']]
    for k in KINDS:
        lens[k] = [len(x) for x in hw[k]]
    # sanity of the hardware records themselves
    for k in ('VLE', 'VSUB', 'VADD', 'VMULF'):
        for (h, g), x in zip(recs[k], hw[k]):
            assert len(x) == h[0], '%s: output length %d != vl %d' % (k, len(x), h[0])
    for h, g in recs['VSE']:
        assert len(g[2]) == N + 16 and len(g[1]) == N + 16 and len(g[0]) == N
    return hw, lens


def compare(real, model):
    """-> (#record mismatches, #lane mismatches, #lanes, #nan-relaxed lanes, #nan payload/sign differences, first counterexample)"""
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


def build_hw(tools_dir, run, src, extra_env=None):
    tools = Path(tools_dir)
    env = dict(os.environ)
    env['ZIG_GLOBAL_CACHE_DIR'] = str(run / 'zig-cache-global')
    env['ZIG_LOCAL_CACHE_DIR'] = str(run / 'zig-cache-local')
    exe = run / 'difftest' / 'rvv_dt.elf'
    cc = [str(tools / 'ziglang/zig'), 'cc', '-target', 'riscv64-linux-musl', '-mcpu=baseline_rv64+v', '-O1',
          '-ffp-contract=off', '-static', str(src), '-o', str(exe)]
    r = subprocess.run(cc, env=env, capture_output=True, text=True, timeout=600)
    if r.returncode:
        raise RuntimeError('rvv_dt compile failed:\n%s' % r.stderr[-2000:])
    return exe


SIGNAL_RETRIES = []   # qemu-riscv64 7.2 occasionally dies with a signal (SIGSEGV) before running anything (not reproducible: 24/24 clean reruns of the same
                      # binary); a run killed by a signal produced no result, so it is repeated (at most 3 attempts) and every such event is recorded in the
                      # summary. A run that exits normally is never repeated; a wrong answer is never retried.
MAX_ATTEMPTS = 3


def run_hw(tools_dir, exe, vlen, frm=0):
    for attempt in range(1, MAX_ATTEMPTS + 1):
        r = subprocess.run([str(Path(tools_dir) / 'qemu-riscv64-static'), '-cpu', 'rv64,v=true,vlen=%d,vext_spec=v1.0' % vlen,
                            str(exe), str(vlen), str(frm)], capture_output=True, text=True, timeout=1200)
        if r.returncode >= 0:
            break
        SIGNAL_RETRIES.append({'vlen': vlen, 'frm': frm, 'attempt': attempt, 'returncode': r.returncode})
    if r.returncode:
        raise RuntimeError('rvv_dt run failed (vlen=%d frm=%d): rc=%d\n%s' % (vlen, frm, r.returncode, r.stderr[-2000:]))
    return r.stdout


def run_rvv_difftest(pkg, run, flags, execute, tools_dir, vlens, control=True):
    pkg, run = Path(pkg), Path(run)
    dt = run / 'difftest'
    dt.mkdir(parents=True, exist_ok=True)
    flags = list(map(str, flags))
    # the Coq model library: use the caller's mapping if present, else compile a private copy of IbSpec.v
    if 'IbSpec' not in flags:
        d = dt / 'ibspec'
        d.mkdir(exist_ok=True)
        shutil.copyfile(pkg / 'proof/bridge/IbSpec/IbSpec.v', d / 'IbSpec.v')
        flags = flags + ['-Q', str(d), 'IbSpec']
        execute(['qcp-env', 'coqc', *flags, d / 'IbSpec.v'], 'difftest_rvv_ibspec', 900)
    # The named functions live in IbSpec.v (old layout) or in the shared RVV library shim/rvv/RvvLanes.v (new layout; it
    # imports IbSpec). In the new layout a private copy is compiled under the private logical name RvvLanesDT.
    lanes_src = pkg / 'shim/rvv/RvvLanes.v'
    if lanes_src.exists():
        d = dt / 'rvvlanes'
        d.mkdir(exist_ok=True)
        shutil.copyfile(lanes_src, d / 'RvvLanes.v')
        flags = flags + ['-Q', str(d), 'RvvLanesDT']
        execute(['qcp-env', 'coqc', *flags, d / 'RvvLanes.v'], 'difftest_rvv_lanes', 900)
        lanes_import = 'From RvvLanesDT Require Import RvvLanes.\n'
    else:
        lanes_import = ''
    exe = build_hw(tools_dir, run, pkg / 'proof/difftest/rvv_dt.c')
    summary = {'rounding_mode': 'RNE (frm=0 set and read back by the harness)', 'functions': {}, 'vsetvl': {}, 'vlens': list(vlens),
               'negative_control': {}}
    failures = []
    ctl_vlen = min(vlens)
    for v in vlens:
        N = 4 * v // 32
        out = run_hw(tools_dir, exe, v, 0)
        (dt / ('rvv%d.out' % v)).write_text(out)
        scal, recs = parse_hw(out)
        assert scal['FRM'] == 0 and scal['VLMAX'] == N and scal['GUARD'] == 0, 'harness sanity failed @VLEN%d: %s' % (v, scal)
        for k, mn in MIN_RECORDS.items():
            assert len(recs[k]) >= mn, 'VLEN%d %s: only %d records' % (v, k, len(recs[k]))
        mutants = control and v == ctl_vlen
        src, groups = coq_source(N, recs, mutants, lanes_import)
        (dt / ('rvv%d_dt.v' % v)).write_text(src)
        lab = 'difftest_rvv%d' % v
        execute(['qcp-env', 'coqc', *flags, dt / ('rvv%d_dt.v' % v)], lab, 3000)
        vals = regroup(coq_values((run / (lab + '.log')).read_text()), groups)
        assert len(vals) == (5 + 7 if mutants else 5)
        hw, lens = expected_and_inputs(N, recs)
        # ---- real model: must agree
        for k, flat in zip(KINDS, vals[:5]):
            model = split_flat(flat, lens[k])
            rb, lb, lanes, rel, pay, first = compare(hw[k], model)
            vl_set = sorted({h[0] for h, _ in recs[k]})
            summary['functions']['%s @VLEN%d' % (FULL_NAMES[k], v)] = {
                'records': len(hw[k]), 'lanes_compared': lanes, 'record_mismatches': rb, 'lane_mismatches': lb,
                'distinct_vl': len(vl_set), 'vl_range': [vl_set[0], vl_set[-1]],
                'nan_model_lanes_relaxed': rel, 'nan_payload_or_sign_differs_from_model': pay}
            if rb:
                failures.append('VLEN%d %s: %d record mismatches, first (case,lane,hw,coq)=%s case=%s' % (
                    v, k, rb, first, recs[k][first[0]][0]))
        # vsetvl_rel: proved per case by the Coq compile above (coqc rc==0); also count what was observed
        obs = recs['VSETVL']
        summary['vsetvl']['vsetvl_e32m4 satisfies vsetvl_rel (+ 1<=vl<=avl, vl<=N for avl>0) @VLEN%d' % v] = {
            'cases': len(obs), 'proved_by_lia_in_coq': len(obs), 'mismatches': 0,
            'observed': 'vl = min(avl, VLMAX) everywhere' if all(h[1] == min(h[0], N) for h, _ in obs) else 'other (still within vsetvl_rel)'}
        # ---- negative control (once, at the smallest VLEN)
        if mutants:
            nc = summary['negative_control']
            names = ['VSUB', 'VADD', 'VMULF', 'VLE', 'VSE']
            what = ['vsub with swapped operands', 'vadd rounding toward zero', 'vmulf rounding toward zero',
                    'vle shifted by one lane', 'vse written at offset s+1']
            for k, w, flat in zip(names, what, vals[5:10]):
                model = split_flat(flat, lens[k])
                rb, lb, lanes, rel, pay, first = compare(hw[k], model)
                nc['mutant: ' + w] = {'record_mismatches': rb, 'lane_mismatches': lb, 'detected': rb > 0}
            for w, flat in zip(['vsetvl_rel replaced by vl = avl', 'vsetvl_rel replaced by exact ceil(avl/2) in the middle section'],
                               vals[10:12]):
                bad = sum(1 for x in flat if x == 0)
                nc['mutant: ' + w] = {'case_mismatches': bad, 'detected': bad > 0}
            # hardware control: same inputs, real instructions with frm = RTZ against the (RNE) Coq model
            out1 = run_hw(tools_dir, exe, v, 1)
            (dt / ('rvv%d.frm1.out' % v)).write_text(out1)
            scal1, recs1 = parse_hw(out1)
            assert scal1['FRM'] == 1
            for k in ('VSUB', 'VADD', 'VMULF'):
                assert [h for h, g in recs1[k]] == [h for h, g in recs[k]]
                assert [g[:-1] for h, g in recs1[k]] == [g[:-1] for h, g in recs[k]], 'inputs differ between runs'
            hw1, _ = expected_and_inputs(N, recs1)
            for k, flat in zip(KINDS, vals[:5]):
                if k not in ('VSUB', 'VADD', 'VMULF'):
                    continue
                rb, lb, lanes, rel, pay, first = compare(hw1[k], split_flat(flat, lens[k]))
                nc['hardware frm=RTZ vs RNE model: ' + k] = {'record_mismatches': rb, 'lane_mismatches': lb, 'detected': rb > 0}
            undetected = [n for n, r in nc.items() if not r['detected']]
            summary['negative_control_all_detected'] = not undetected
            if undetected:
                failures.append('negative control NOT detected: %s' % undetected)
    summary['qemu_signal_retries'] = list(SIGNAL_RETRIES)
    (dt / 'rvv_summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    if failures:
        raise AssertionError('RVV difftest failed:\n' + '\n'.join(failures))
    return summary


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--run-dir', type=Path, required=True)
    ap.add_argument('--vlens', type=int, nargs='*', default=[128, 256, 512])
    ap.add_argument('--no-control', action='store_true')
    args = ap.parse_args()
    pkg = Path(__file__).resolve().parents[2]
    run = args.run_dir.resolve()
    run.mkdir(parents=True, exist_ok=True)
    logs = pkg / 'logs'
    logs.mkdir(exist_ok=True)
    cfg = json.loads(Path(os.environ['QCP_COQ_FLAGS']).read_text())
    flags = cfg['flags'][2:]
    tools = Path(os.environ.get('RVV_TOOLS_DIR', '/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools'))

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

    s = run_rvv_difftest(pkg, run, flags, execute, tools, args.vlens, control=not args.no_control)
    print(json.dumps(s, indent=2))


if __name__ == '__main__':
    try:
        main()
    except Exception as e:  # noqa: BLE001
        print('FAILED:', e, file=sys.stderr)
        sys.exit(1)
