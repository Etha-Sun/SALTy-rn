"""Differential tests (faithfulness evidence, not proof) of the named Coq functions of the shared intrinsic contract
libraries against the real instructions: NEON on qemu-aarch64 (including the original static
load_tail_reduce_minmax_f32 of the kernel), x86 AVX natively (the original f32-avx.h wrappers and the static
load_tail_reduce_minmax_f32 of the AVX kernel).

For every record printed by the hardware harness the named Coq function is evaluated with `Compute` and compared with the
hardware value."""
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
MIN_X86 = {'MAX256': 4000, 'MAX128': 2000, 'MAXSS': 2000, 'MOVEHL': 500, 'MOVEHDUP': 500, 'CAST': 500, 'EXTHI': 500, 'CVTSS': 500,
           'SET1': 500, 'LOADU': 1000, 'REDUCE': 2000, 'TAIL': 4000}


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


X86_ORDER = [('MAX256', 8), ('MAX128', 4), ('MAXSS', 4), ('MOVEHL', 4), ('MOVEHDUP', 4), ('CAST', 4), ('EXTHI', 4), ('CVTSS', 1),
             ('SET1', 8), ('LOADU', 8), ('REDUCE', 1), ('TAIL', 1)]


def x86_coq(recs):
    P = ['Definition ofl (A : list Z) : list fp32 := map of32 A.']

    def pairs(tag, fn, na, nb):
        P.append('Definition %s_c : list (list Z * list Z) := [%s].' % (tag.lower(), '; '.join(
            '(%s, %s)' % (zl(r[:na]), zl(r[na:na + nb])) for r in recs[tag])))
        P.append('Compute (map (fun p => %s (fst p) (snd p)) %s_c).' % (fn, tag.lower()))

    def single(tag, fn, na):
        P.append('Definition %s_c : list (list Z) := [%s].' % (tag.lower(), '; '.join(zl(r[:na]) for r in recs[tag])))
        P.append('Compute (map %s %s_c).' % (fn, tag.lower()))
    pairs('MAX256', 'avx_max256_list', 8, 8)
    pairs('MAX128', 'avx_max128_list', 4, 4)
    pairs('MAXSS', 'avx_max_ss_list', 4, 4)
    pairs('MOVEHL', 'avx_movehl_list', 4, 4)
    single('MOVEHDUP', 'avx_movehdup_list', 4)
    single('CAST', 'avx_cast256_128_list', 8)
    single('EXTHI', 'avx_extractf128_hi_list', 8)
    single('CVTSS', 'avx_cvtss_bits', 4)
    P.append('Compute (map (fun x => avx_set1_list (of32 x)) %s).' % zl(r[0] for r in recs['SET1']))
    P.append('Definition loadu_c : list (Z * list Z) := [%s].' % '; '.join('(%d, %s)' % (r[0], zl(r[1:17])) for r in recs['LOADU']))
    P.append('Compute (map (fun c => avx_loadu_ps_list (ofl (snd c)) (fst c)) loadu_c).')
    single('REDUCE', 'avx_reduce_list', 8)
    P.append('Definition tail_c : list (list Z * (Z * (Z * list Z))) := [%s].' % '; '.join(
        '(%s, (%d, (%d, %s)))' % (zl(r[:8]), r[8], r[9], zl(r[10:26])) for r in recs['TAIL']))
    P.append('Compute (map (fun c => avx_tail_red (fst c) (ofl (snd (snd (snd c)))) (fst (snd c)) (fst (snd (snd c)))) tail_c).')
    return HEAD % 'From RmaxF32 Require Import LaneBase Core.\nFrom X86Lanes Require Import AvxLists.' + '\n'.join(P) + '\n'


def x86_compare(recs, vals):
    exp = {'MAX256': [r[16:24] for r in recs['MAX256']], 'MAX128': [r[8:12] for r in recs['MAX128']],
           'MAXSS': [r[8:12] for r in recs['MAXSS']], 'MOVEHL': [r[8:12] for r in recs['MOVEHL']],
           'MOVEHDUP': [r[4:8] for r in recs['MOVEHDUP']], 'CAST': [r[8:12] for r in recs['CAST']],
           'EXTHI': [r[8:12] for r in recs['EXTHI']], 'CVTSS': [[r[4]] for r in recs['CVTSS']],
           'SET1': [r[1:9] for r in recs['SET1']], 'LOADU': [r[17:25] for r in recs['LOADU']],
           'REDUCE': [[r[8]] for r in recs['REDUCE']], 'TAIL': [[r[26]] for r in recs['TAIL']]}
    assert len(vals) == len(X86_ORDER), 'unexpected number of Compute results: %d' % len(vals)
    got = {}
    for (tag, w), flat in zip(X86_ORDER, vals):
        got[tag] = [flat[i:i + w] for i in range(0, len(flat), w)]
    return exp, got


def run_difftest(pkg, run, flags, execute, tools_dir, repo):
    dt = run / 'difftest'
    dt.mkdir(parents=True, exist_ok=True)
    tools = Path(tools_dir)
    xnn = repo / 'benchmark/XNNPACK'
    summary = {'neon': {}, 'x86': {}, 'qemu_retries': {}}

    def tally(isa, key, kind, exp, got, minimum):
        assert len(exp) == len(got), '%s %s: case count mismatch' % (isa, kind)
        bad = [i for i, (a, b) in enumerate(zip(exp, got)) if a != b]
        assert len(exp) >= minimum[kind], '%s %s: only %d cases' % (isa, kind, len(exp))
        assert not bad, '%s %s: %d mismatches, first case %d: hardware=%s coq=%s' % (
            isa, kind, len(bad), bad[0], exp[bad[0]][:20], got[bad[0]][:20])
        summary[isa][key] = {'cases': len(exp), 'mismatches': 0}

    exe = build(tools_dir, run, [pkg / 'proof/difftest/neon_dt.c'], 'aarch64-linux-musl', [], 'neon_dt',
                includes=[pkg, pkg / 'proof/difftest', xnn, xnn / 'include', repo / 'tools/rvv_ptr_lower/stub-include'],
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

    inc = dt / 'inc/src/xnnpack/simd'
    inc.mkdir(parents=True)
    for name in ('f32-avx.h', 'f32-avx-base.h'):
        (inc / name).write_bytes((pkg / 'impl' / name).read_bytes())
    exe = dt / 'x86_dt.elf'
    cc = ['gcc', '-O1', '-mavx', '-I', str(pkg), '-I', str(pkg / 'proof/difftest'), '-I', str(dt / 'inc'),
          '-I', str(repo / 'tools/rvv_ptr_lower/stub-include'), '-I', str(xnn), '-I', str(xnn / 'include'),
          '-DKERNEL_SOURCE="impl/f32-rmax-avx-u32-acc4.c"', str(pkg / 'proof/difftest/x86_dt.c'), '-o', str(exe)]
    r = subprocess.run(cc, capture_output=True, text=True, timeout=900)
    if r.returncode:
        raise RuntimeError('x86 difftest compile failed:\n' + r.stderr[-2000:])
    r = subprocess.run([str(exe)], capture_output=True, text=True, timeout=600)
    assert r.returncode == 0, 'x86 difftest run failed'
    out = r.stdout
    (dt / 'x86.out').write_text(out)
    recs = parse(out)
    (dt / 'x86_dt.v').write_text(x86_coq(recs))
    execute(['qcp-env', 'coqc', *flags, dt / 'x86_dt.v'], 'difftest_x86', 1800)
    exp, got = x86_compare(recs, coq_values((run / 'difftest_x86.log').read_text()))
    names = {'MAX256': 'xnn_max_f32 (_mm256_max_ps) = avx_max256_list (x86_maxps lanewise; NaN/+-0/denormals)',
             'MAX128': '_mm_max_ps = avx_max128_list', 'MAXSS': '_mm_max_ss = avx_max_ss_list',
             'MOVEHL': '_mm_movehl_ps = avx_movehl_list', 'MOVEHDUP': '_mm_movehdup_ps = avx_movehdup_list',
             'CAST': '_mm256_castps256_ps128 = avx_cast256_128_list', 'EXTHI': '_mm256_extractf128_ps(.,1) = avx_extractf128_hi_list',
             'CVTSS': '_mm_cvtss_f32 = avx_cvtss_bits', 'SET1': 'xnn_set1_f32 = avx_set1_list',
             'LOADU': 'xnn_loadu_f32 (_mm256_loadu_ps) = avx_loadu_ps_list',
             'REDUCE': 'original xnn_reduce_max_f32 = avx_reduce_list',
             'TAIL': 'original load_tail_reduce_minmax_f32 = avx_tail_red(v, L, pos, cnt)'}
    for kind, label in names.items():
        tally('x86', label, kind, exp[kind], got[kind], MIN_X86)
    (dt / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    return summary
