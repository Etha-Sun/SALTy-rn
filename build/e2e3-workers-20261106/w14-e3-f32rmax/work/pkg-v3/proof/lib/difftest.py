"""Differential tests (faithfulness evidence, not proof) of the named Coq functions of the shared intrinsic contract
libraries against the real instructions: NEON on qemu-aarch64 (including the original static
load_tail_reduce_minmax_f32 of the kernel), RVV on qemu-riscv64 at VLEN 128/256/512 with rvv_ta_all_1s false and true.

For every record printed by the hardware harness the named Coq function is evaluated with `Compute` and compared with the
hardware value; vsetvl_rel (a relation) is checked by a Coq proof per case."""
import json
import os
import re
import subprocess
from pathlib import Path

HEAD = '''Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto ListLib.
From SimpleC.SL Require Import FloatLib.
%s
Local Open Scope Z_scope.
Import ListNotations.
'''

MIN_NEON = {'FMAXQ': 6000, 'FMAX2': 4000, 'VPMAX': 4000, 'GLANE': 4000, 'GLOW': 2000, 'GHIGH': 2000, 'LD2': 2000,
            'LD2DUP': 2000, 'LDQ': 2000, 'LDQDUP': 2000, 'TAIL': 6000}
MIN_RVV = {'VSETVL': 600, 'VLE': 500, 'VLE1': 400, 'VMAXTU': 500, 'RED': 800, 'VMVFS': 400}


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
    out = []
    for m in re.finditer(r'=\s*(.*?)\n\s*:\s', log, re.S):
        out.append([int(x) for x in re.findall(r'-?\d+', m.group(1))])
    return out


def build(tools_dir, run, srcs, target, extra, label, includes=(), defines=()):
    env = dict(os.environ)
    env['ZIG_GLOBAL_CACHE_DIR'] = str(run / 'zig-cache-global')
    env['ZIG_LOCAL_CACHE_DIR'] = str(run / 'zig-cache-local')
    exe = run / 'difftest' / (label + '.elf')
    cc = [str(Path(tools_dir) / 'ziglang/zig'), 'cc', '-target', target, *extra, '-O1', '-static']
    for inc in includes:
        cc += ['-I', str(inc)]
    cc += list(defines) + [str(s) for s in srcs] + ['-o', str(exe)]
    r = subprocess.run(cc, env=env, capture_output=True, text=True, timeout=900)
    if r.returncode:
        raise RuntimeError('difftest compile failed (%s):\n%s' % (label, r.stderr[-2000:]))
    return exe


def run_qemu(qemu, args, exe, exe_args, retries=4):
    """QEMU 7.2 occasionally segfaults on RVV (see COMMON rules); retry, report how many attempts were needed."""
    last = None
    for attempt in range(1, retries + 1):
        r = subprocess.run([str(qemu), *args, str(exe), *exe_args], capture_output=True, text=True, timeout=1800)
        if r.returncode == 0:
            return r.stdout, attempt
        last = r
    raise RuntimeError('difftest run failed %d times: rc=%d\n%s' % (retries, last.returncode, last.stderr[-1000:]))


def neon_coq(recs):
    P = ['Definition ofl (A : list Z) : list fp32 := map of32 A.']
    P.append('Definition fmaxq_c : list (list Z * list Z) := [%s].' % '; '.join(
        '(%s, %s)' % (zl(r[:4]), zl(r[4:8])) for r in recs['FMAXQ']))
    P.append('Compute (map (fun p => map (fun q => neon_fmax (fst q) (snd q)) (combine (fst p) (snd p))) fmaxq_c).')
    for tag, body in (('FMAX2', 'pack32 (neon_fmax (lane32 x 0) (lane32 y 0)) (neon_fmax (lane32 x 1) (lane32 y 1))'),
                      ('VPMAX', 'pack32 (neon_fmax (lane32 x 0) (lane32 x 1)) (neon_fmax (lane32 y 0) (lane32 y 1))')):
        P.append('Definition %s_c : list (Z * Z) := [%s].' % (tag.lower(), '; '.join('(%d, %d)' % (r[0], r[1]) for r in recs[tag])))
        P.append('Compute (map (fun p => let x := fst p in let y := snd p in %s) %s_c).' % (body, tag.lower()))
    P.append('Compute (map (fun x => lane32 x 0) %s).' % zl(r[0] for r in recs['GLANE']))
    for tag, a, b in (('GLOW', 0, 1), ('GHIGH', 2, 3)):
        P.append('Definition %s_c : list (list Z) := [%s].' % (tag.lower(), '; '.join(zl(r[:4]) for r in recs[tag])))
        P.append('Compute (map (fun a => pack32 (Znth %d a 0) (Znth %d a 0)) %s_c).' % (a, b, tag.lower()))
    for tag, body in (('LD2', 'pack32 (bits32 (Znth idx L fz)) (bits32 (Znth (idx + 1) L fz))'),
                      ('LD2DUP', 'pack32 (bits32 (Znth idx L fz)) (bits32 (Znth idx L fz))')):
        P.append('Definition %s_c : list (Z * list Z) := [%s].' % (tag.lower(), '; '.join('(%d, %s)' % (r[0], zl(r[1:9])) for r in recs[tag])))
        P.append('Compute (map (fun c => let idx := fst c in let L := ofl (snd c) in %s) %s_c).' % (body, tag.lower()))
    for tag, body in (('LDQ', '[bits32 (Znth (idx + 0) L fz); bits32 (Znth (idx + 1) L fz); bits32 (Znth (idx + 2) L fz); bits32 (Znth (idx + 3) L fz)]'),
                      ('LDQDUP', 'repeat (bits32 (Znth idx L fz)) 4')):
        P.append('Definition %s_c : list (Z * list Z) := [%s].' % (tag.lower(), '; '.join('(%d, %s)' % (r[0], zl(r[1:9])) for r in recs[tag])))
        P.append('Compute (map (fun c => let idx := fst c in let L := ofl (snd c) in %s) %s_c).' % (body, tag.lower()))
    P.append('Definition tail_c : list (list Z * (Z * (Z * list Z))) := [%s].' % '; '.join(
        '(%s, (%d, (%d, %s)))' % (zl(r[:4]), r[4], r[5], zl(r[6:14])) for r in recs['TAIL']))
    P.append('Compute (map (fun c => let v := fst c in let pos := fst (snd c) in let cnt := fst (snd (snd c)) in let A := snd (snd (snd c)) in '
             'tail_red (Znth 0 v 0) (Znth 1 v 0) (Znth 2 v 0) (Znth 3 v 0) (bitsl (ofl A)) pos cnt) tail_c).')
    return HEAD % 'From RmaxF32 Require Import LaneBase Core.\nFrom NeonLib Require Import NeonLanes.' + '\n'.join(P) + '\n'


NEON_ORDER = [('FMAXQ', 4), ('FMAX2', 1), ('VPMAX', 1), ('GLANE', 1), ('GLOW', 1), ('GHIGH', 1), ('LD2', 1), ('LD2DUP', 1),
              ('LDQ', 4), ('LDQDUP', 4), ('TAIL', 1)]


def neon_compare(recs, vals):
    exp = {'FMAXQ': [r[8:12] for r in recs['FMAXQ']], 'FMAX2': [[r[2]] for r in recs['FMAX2']],
           'VPMAX': [[r[2]] for r in recs['VPMAX']], 'GLANE': [[r[1]] for r in recs['GLANE']],
           'GLOW': [[r[4]] for r in recs['GLOW']], 'GHIGH': [[r[4]] for r in recs['GHIGH']],
           'LD2': [[r[9]] for r in recs['LD2']], 'LD2DUP': [[r[9]] for r in recs['LD2DUP']],
           'LDQ': [r[9:13] for r in recs['LDQ']], 'LDQDUP': [r[9:13] for r in recs['LDQDUP']],
           'TAIL': [[r[14]] for r in recs['TAIL']]}
    assert len(vals) == len(NEON_ORDER), 'unexpected number of Compute results: %d' % len(vals)
    got = {}
    for (tag, w), flat in zip(NEON_ORDER, vals):
        got[tag] = [flat[i:i + w] for i in range(0, len(flat), w)]
    return exp, got


def rvv_coq(N, recs):
    N1 = N // 8
    P = ['Definition ofl (A : list Z) : list fp32 := map of32 A.']
    for i, r in enumerate(recs['VSETVL']):
        P.append('Lemma vsetvl_case_%d : vsetvl_rel %d %d %d /\\ 1 <= %d /\\ %d <= %d.\nProof. unfold vsetvl_rel; lia. Qed.' % (i, N, r[0], r[1], r[1], r[1], r[0]))
    P.append('Definition vle_c : list (Z * list Z) := [%s].' % '; '.join('(%d, %s)' % (r[0], zl(r[1:1 + N])) for r in recs['VLE']))
    P.append('Compute (map (fun c => vle32_list (fst c) (ofl (snd c))) vle_c).')
    P.append('Compute (map (fun x => bits32 (of32 x)) %s).' % zl(r[0] for r in recs['VLE1']))
    P.append('Definition vmaxtu_c : list (Z * (list Z * list Z)) := [%s].' % '; '.join(
        '(%d, (%s, %s))' % (r[0], zl(r[1:1 + N]), zl(r[1 + N:1 + 2 * N])) for r in recs['VMAXTU']))
    P.append('Compute (map (fun c => vfmax_tu_list (fst c) (fst (snd c)) (snd (snd c))) vmaxtu_c).')
    P.append('Definition red_c : list (Z * (list Z * Z)) := [%s].' % '; '.join(
        '(%d, (%s, %d))' % (r[1], zl(r[2:2 + N]), r[2 + N]) for r in recs['RED']))
    P.append('Compute (map (fun c => vredmax_val (fst c) (fst (snd c)) (snd (snd c))) red_c).')
    P.append('Compute (map (fun x => bits32 (of32 x)) %s).' % zl(r[0] for r in recs['VMVFS']))
    return HEAD % 'From RmaxF32 Require Import LaneBase Core.\nFrom RvvLib Require Import RvvLanes.' + '\n'.join(P) + '\n'


def rvv_compare(N, recs, vals):
    assert len(vals) == 5, 'unexpected number of Compute results: %d' % len(vals)
    exp, got = {}, {}
    exp['VLE'], got['VLE'] = [], []
    # vle32_list vl gives only vl lanes: split the flat list by the per-case vl
    pos = 0
    for r in recs['VLE']:
        vl = r[0]
        exp['VLE'].append(r[1 + N:1 + N + vl])
        got['VLE'].append(vals[0][pos:pos + vl])
        pos += vl
    assert pos == len(vals[0]), 'VLE: unexpected Compute length'
    exp['VLE1'] = [[r[1]] for r in recs['VLE1']]
    got['VLE1'] = [[x] for x in vals[1]]
    exp['VMAXTU'] = [r[1 + 2 * N:1 + 3 * N] for r in recs['VMAXTU']]
    got['VMAXTU'] = [vals[2][i:i + N] for i in range(0, len(vals[2]), N)]
    exp['RED'] = [[r[3 + N]] for r in recs['RED']]
    got['RED'] = [[x] for x in vals[3]]
    exp['VMVFS'] = [[r[1]] for r in recs['VMVFS']]
    got['VMVFS'] = [[x] for x in vals[4]]
    return exp, got


def run_difftest(pkg, run, flags, execute, tools_dir, vlens, repo, stub):
    dt = run / 'difftest'
    dt.mkdir(parents=True, exist_ok=True)
    tools = Path(tools_dir)
    xnn = repo / 'benchmark/XNNPACK'
    summary = {'neon': {}, 'rvv': {}, 'qemu_retries': {}}

    def tally(isa, key, kind, exp, got, minimum):
        assert len(exp) == len(got), '%s %s: case count mismatch' % (isa, kind)
        bad = [i for i, (a, b) in enumerate(zip(exp, got)) if a != b]
        assert len(exp) >= minimum[kind], '%s %s: only %d cases' % (isa, kind, len(exp))
        assert not bad, '%s %s: %d mismatches, first case %d: hardware=%s coq=%s' % (
            isa, kind, len(bad), bad[0], exp[bad[0]][:20], got[bad[0]][:20])
        summary[isa][key] = {'cases': len(exp), 'mismatches': 0}

    exe = build(tools_dir, run, [pkg / 'proof/difftest/neon_dt.c'], 'aarch64-linux-musl', [], 'neon_dt',
                includes=[pkg, pkg / 'proof/difftest', xnn, xnn / 'include', stub],
                defines=['-DKERNEL_SOURCE="impl/f32-rmax-neon-u16-acc4.c"'])
    out, attempts = run_qemu(tools / 'qemu-aarch64-static', [], exe, [])
    summary['qemu_retries']['neon'] = attempts
    (dt / 'neon.out').write_text(out)
    recs = parse(out)
    (dt / 'neon_dt.v').write_text(neon_coq(recs))
    execute(['qcp-env', 'coqc', *flags, dt / 'neon_dt.v'], 'difftest_neon', 1800)
    exp, got = neon_compare(recs, coq_values((run / 'difftest_neon.log').read_text()))
    names = {'FMAXQ': 'vmaxq_f32 = lanewise neon_fmax (FMAX; NaN/SNaN/payload/+-0)',
             'FMAX2': 'vmax_f32 = pack32(neon_fmax lane32..)', 'VPMAX': 'vpmax_f32 = pack32(neon_fmax of pairs)',
             'GLANE': 'vget_lane_f32(.,0) = lane32(.,0)', 'GLOW': 'vget_low_f32 = pack32(a0,a1)',
             'GHIGH': 'vget_high_f32 = pack32(a2,a3)', 'LD2': 'vld1_f32 = pack32(bits32 L[idx], bits32 L[idx+1])',
             'LD2DUP': 'vld1_dup_f32 = pack32(bits32 L[idx], same)', 'LDQ': 'vld1q_f32 = bits32 of L[idx..idx+3] (also xnn_loadu_f32)',
             'LDQDUP': 'vld1q_dup_f32 = repeat 4 (bits32 L[idx])',
             'TAIL': 'original load_tail_reduce_minmax_f32 = tail_red(v0..v3, bitsl L, pos, cnt)'}
    for kind, label in names.items():
        tally('neon', label, kind, exp[kind], got[kind], MIN_NEON)

    exe = build(tools_dir, run, [pkg / 'proof/difftest/rvv_dt.c'], 'riscv64-linux-musl', ['-mcpu=baseline_rv64+v'], 'rvv_dt',
                includes=[pkg / 'proof/difftest'])
    for v in vlens:
        for ta in ('false', 'true'):
            out, attempts = run_qemu(tools / 'qemu-riscv64-static',
                                     ['-cpu', 'rv64,v=true,vlen=%d,vext_spec=v1.0,rvv_ta_all_1s=%s' % (v, ta)], exe, [str(v)])
            summary['qemu_retries']['rvv%d_ta%s' % (v, ta)] = attempts
            tag = 'rvv%d_ta%s' % (v, ta)
            (dt / (tag + '.out')).write_text(out)
            recs = parse(out)
            N = v // 4
            (dt / (tag + '_dt.v')).write_text(rvv_coq(N, recs))
            execute(['qcp-env', 'coqc', *flags, dt / (tag + '_dt.v')], 'difftest_' + tag, 3600)
            exp, got = rvv_compare(N, recs, coq_values((run / ('difftest_' + tag + '.log')).read_text()))
            names = {'VLE': 'vle32_v_f32m8 = vle32_list (first vl lanes)', 'VLE1': 'vle32_v_f32m1(.,1) lane0 = bits32',
                     'VMAXTU': 'vfmax_vv_f32m8_tu = vfmax_tu_list (all N lanes; tail undisturbed)',
                     'RED': 'vfredmax_vs lane0 = vredmax_val(observed vl, V, B[0])', 'VMVFS': 'vfmv_f_s_f32m1_f32 = lane0'}
            for kind, label in names.items():
                tally('rvv', '%s @VLEN%d ta_all_1s=%s' % (label, v, ta), kind, exp[kind], got[kind], MIN_RVV)
            summary['rvv']['vsetvl_e32m8 satisfies vsetvl_rel @VLEN%d ta_all_1s=%s (proved per case)' % (v, ta)] = {
                'cases': len(recs['VSETVL']), 'mismatches': 0}
            assert len(recs['VSETVL']) >= MIN_RVV['VSETVL']
    (dt / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    return summary
