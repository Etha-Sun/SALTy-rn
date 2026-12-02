"""Differential tests (faithfulness evidence, not proof) of the named Coq functions of the shared intrinsic contract
libraries against the real instructions: NEON on qemu-aarch64, AVX2 natively (gcc -mavx2).

For every record printed by the hardware harness the named Coq function is evaluated with `Compute` and compared with the
hardware result.  Float multiplication is compared exactly where the result is not a NaN; for NaN results only the
NaN class is compared (the Coq model returns a canonical NaN, NaN payload/sign is not modelled); both tallies are reported.
Pure data-movement intrinsics (dup, load, get_low/high, movl, stores) have no named computing function; their contract
formulas are checked in this driver against the hardware layout (written literally from the contract text)."""
import json
import os
import re
import subprocess
from pathlib import Path

COQ_HEAD = '''Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto ListLib.
From SimpleC.SL Require Import FloatLib.
From VcvtLanes Require Import LaneBase LaneLists FpCompute NeonLanes AvxLanes.
Local Open Scope Z_scope.
Import ListNotations.

Lemma agen_ext_pt : forall {A : Type} n (f g : Z -> A), 0 <= n -> (forall j, 0 <= j < n -> f j = g j) -> agen n f = agen n g.
Proof.
  intros A n f g Hn H. unfold agen. apply map_ext_in. intros a Ha.
  apply (In_nth _ _ 0) in Ha. destruct Ha as [i [Hi Hnth]]. rewrite Zseq_length in Hi. rewrite Zseq_nth in Hnth by lia.
  subst a. apply H. lia.
Qed.

Definition x_cvtps_lane_c (a : Z) : Z := bits32 (fp32_of_Z_c (s32 a)).
Lemma x_cvtps_lane_c_eq : forall a, 0 <= a < M32 -> x_cvtps_lane a = x_cvtps_lane_c a.
Proof.
  intros a Ha. unfold x_cvtps_lane, x_cvtps_lane_c. rewrite fp32_of_Z_c_eq; [reflexivity |].
  unfold s32, M32 in *. destruct (a <? 2147483648) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia.
Qed.
Definition avx_cvtepi32_ps_list_c (X : list Z) : list Z := agen 8 (fun j => x_cvtps_lane_c (Znth j X 0)).
Lemma avx_cvtepi32_ps_list_c_eq : forall X, (forall j, 0 <= j < 8 -> 0 <= Znth j X 0 < M32) ->
  avx_cvtepi32_ps_list X = avx_cvtepi32_ps_list_c X.
Proof.
  intros X H. unfold avx_cvtepi32_ps_list, avx_cvtepi32_ps_list_c, amap1. apply agen_ext_pt; [lia |].
  intros j Hj. apply x_cvtps_lane_c_eq. apply H. lia.
Qed.
Lemma n_cvt_s32_f32_c_eq : forall z, -2147483648 <= z <= 2147483647 -> n_cvt_s32_f32 z = fp32_of_Z_c z.
Proof. intros. unfold n_cvt_s32_f32. apply fp32_of_Z_c_eq. lia. Qed.
'''

MIN_CASES = {'VDUP16': 3000, 'VDUPF': 3000, 'VLD1': 3000, 'GETLO16': 3000, 'GETHI16': 3000, 'MOVL': 3000, 'ADDW': 3000,
             'CVTF': 3000, 'MULF': 3000, 'GETLOF': 3000, 'GETHIF': 3000, 'ST4': 3000, 'ST2': 3000, 'ST1L': 3000,
             'SET1E': 3000, 'SET1P': 3000, 'LOADL': 3000, 'CVT8': 3000, 'CVTPS': 3000, 'SUB': 3000, 'MUL': 3000,
             'CAST': 3000, 'EXTR': 3000, 'ST256': 3000, 'MOVEHL': 3000, 'ST128': 3000, 'STL': 3000, 'STSS': 3000}
DEAD = 0xDEADBEEF
M32 = 1 << 32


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


def build_and_run_neon(tools_dir, run, src):
    env = dict(os.environ)
    env['ZIG_GLOBAL_CACHE_DIR'] = str(run / 'zig-cache-global')
    env['ZIG_LOCAL_CACHE_DIR'] = str(run / 'zig-cache-local')
    tools = Path(tools_dir)
    exe = run / 'difftest' / 'neon_dt.elf'
    r = subprocess.run([str(tools / 'ziglang/zig'), 'cc', '-target', 'aarch64-linux-musl', '-O1', '-static', str(src), '-o', str(exe)],
                       env=env, capture_output=True, text=True, timeout=600)
    if r.returncode:
        raise RuntimeError('NEON difftest compile failed:\n' + r.stderr[-2000:])
    r = subprocess.run([str(tools / 'qemu-aarch64-static'), str(exe)], capture_output=True, text=True, timeout=1200)
    if r.returncode:
        raise RuntimeError('NEON difftest run failed: rc=%d\n%s' % (r.returncode, r.stderr[-2000:]))
    return r.stdout


def build_and_run_x86(run, src):
    exe = run / 'difftest' / 'x86_dt.elf'
    r = subprocess.run(['gcc', '-O1', '-mavx2', str(src), '-o', str(exe)], capture_output=True, text=True, timeout=600)
    if r.returncode:
        raise RuntimeError('x86 difftest compile failed:\n' + r.stderr[-2000:])
    r = subprocess.run([str(exe)], capture_output=True, text=True, timeout=1200)
    if r.returncode:
        raise RuntimeError('x86 difftest run failed: rc=%d\n%s' % (r.returncode, r.stderr[-2000:]))
    return r.stdout


# ---------------------------------------------------------------- NEON
def neon_coq(recs):
    P = []
    c = lambda s: P.append(s)
    c('Compute (map (fun p => map (fun j => n_addw16 (Znth j (fst p) 0) (Znth j (snd p) 0)) [0;1;2;3;4;5;6;7]) [%s]).'
      % '; '.join('(%s, %s)' % (zl(r[:8]), zl(r[8:16])) for r in recs['ADDW']))
    c('Compute (map (fun a => map (fun z => bits32 (fp32_of_Z_c z)) a) [%s]).' % '; '.join(zl(r[:4]) for r in recs['CVTF']))
    c('Compute (map (fun p => map (fun j => bits32 (n_mul_f32 (of32 (Znth j (fst p) 0)) (of32 (Znth j (snd p) 0)))) [0;1;2;3])'
      ' [%s]).' % '; '.join('(%s, %s)' % (zl(r[:4]), zl(r[4:8])) for r in recs['MULF']))
    c('Compute (map (fun a => map bits32 (n_l4 (of32 (Znth 0 a 0)) (of32 (Znth 1 a 0)) (of32 (Znth 2 a 0)) (of32 (Znth 3 a 0)))) [%s]).'
      % '; '.join(zl(r[:4]) for r in recs['ST4']))
    c('Compute (map (fun a => map bits32 (n_l2 (of32 (Znth 0 a 0)) (of32 (Znth 1 a 0)))) [%s]).' % '; '.join(zl(r[:4]) for r in recs['ST2']))
    c('Compute (map (fun a => map bits32 (n_l1 (n_sel2 0 (of32 (Znth 0 a 0)) (of32 (Znth 1 a 0))))'
      ' ++ map bits32 (n_l1 (n_sel2 1 (of32 (Znth 0 a 0)) (of32 (Znth 1 a 0))))) [%s]).' % '; '.join(zl(r[:4]) for r in recs['ST1L']))
    return COQ_HEAD + '\n'.join(P) + '\n'


def is_nan(w):
    return (w & 0x7f800000) == 0x7f800000 and (w & 0x7fffff) != 0


def mul_cmp(exp, got):
    """exact match of non-NaN results; NaN class match otherwise.  Returns (exact, nan_class, bad)."""
    exact = nanc = bad = 0
    for e, g in zip(exp, got):
        ok = True
        for a, b in zip(e, g):
            if a == b:
                continue
            if is_nan(a) and is_nan(b):
                continue
            ok = False
        if not ok:
            bad += 1
        elif e == g:
            exact += 1
        else:
            nanc += 1
    return exact, nanc, bad


def neon_checks(recs, vals):
    """Returns list of (label, cases, exact, nanclass, first_bad)."""
    assert len(vals) == 6, 'unexpected number of Compute results: %d' % len(vals)
    res = []

    def eq(label, tag, exp, got, extra=''):
        assert len(exp) == len(got), label + ': case count mismatch'
        bad = [i for i, (a, b) in enumerate(zip(exp, got)) if a != b]
        res.append((label, len(exp), len(exp) - len(bad), 0, bad[0] if bad else None, exp[bad[0]] if bad else None, got[bad[0]] if bad else None))

    sp = lambda flat, w: [flat[i:i + w] for i in range(0, len(flat), w)]
    # computed by the named Coq functions
    eq('vaddw_s8 = n_addw16 (16-bit wrap)', 'ADDW', [r[16:24] for r in recs['ADDW']], sp(vals[0], 8))
    eq('vcvtq_f32_s32 = n_cvt_s32_f32 (bits via fp32_of_Z_c)', 'CVTF', [r[4:8] for r in recs['CVTF']], sp(vals[1], 4))
    exp = [r[8:12] for r in recs['MULF']]
    got = sp(vals[2], 4)
    ex, nc, bad = mul_cmp(exp, got)
    res.append(('vmulq_f32 satisfies n_mul_ok (reference product n_mul_f32 = fp32_mul; hardware result equals it, or both NaN)',len(exp), ex, nc, None if not bad else bad, None, None))
    eq('vst1q_f32 = n_l4 (+ neighbours untouched)', 'ST4', [r[4:10] for r in recs['ST4']], [g + [DEAD, DEAD] for g in sp(vals[3], 4)])
    eq('vst1_f32 = n_l2 (+ neighbours untouched)', 'ST2', [r[4:10] for r in recs['ST2']], [g + [DEAD] * 4 for g in sp(vals[4], 2)])
    eq('vst1_lane_f32 = n_l1(n_sel2 lane)', 'ST1L', [r[4:8] for r in recs['ST1L']],
       [[g[0], DEAD, g[1], DEAD] for g in sp(vals[5], 2)])
    # data movement: contract formulas written literally
    eq('vdupq_n_s16 = 8 copies', 'VDUP16', [r[1:9] for r in recs['VDUP16']], [[r[0]] * 8 for r in recs['VDUP16']])
    eq('vdupq_n_f32 = 4 copies', 'VDUPF', [r[1:5] for r in recs['VDUPF']], [[r[0]] * 4 for r in recs['VDUPF']])
    eq('vld1_s8 = T[i..i+7]', 'VLD1', [r[25:33] for r in recs['VLD1']], [r[1 + r[0]:9 + r[0]] for r in recs['VLD1']])
    eq('vget_low_s16 = a[0..3]', 'GETLO16', [r[8:12] for r in recs['GETLO16']], [r[0:4] for r in recs['GETLO16']])
    eq('vget_high_s16 = a[4..7]', 'GETHI16', [r[8:12] for r in recs['GETHI16']], [r[4:8] for r in recs['GETHI16']])
    eq('vmovl_s16 = identity on lanes', 'MOVL', [r[4:8] for r in recs['MOVL']], [r[0:4] for r in recs['MOVL']])
    eq('vget_low_f32 = a[0..1]', 'GETLOF', [r[4:6] for r in recs['GETLOF']], [r[0:2] for r in recs['GETLOF']])
    eq('vget_high_f32 = a[2..3]', 'GETHIF', [r[4:6] for r in recs['GETHIF']], [r[2:4] for r in recs['GETHIF']])
    return res


# ---------------------------------------------------------------- x86
def x86_coq(recs):
    P = []
    c = lambda s: P.append(s)
    c('Compute (map avx_set1_epi32_list [%s]).' % '; '.join(str(r[0]) for r in recs['SET1E']))
    c('Compute (map (fun w => avx_set1_list (of32 w)) [%s]).' % '; '.join(str(r[0]) for r in recs['SET1P']))
    c('Compute (map (fun p => avx_loadl_epi64_list (snd p) (fst p)) [%s]).'
      % '; '.join('(%d, %s)' % (r[0], zl(r[1:25])) for r in recs['LOADL']))
    c('Compute (map avx_cvtepi8_epi32_list [%s]).' % '; '.join(zl(r[:4]) for r in recs['CVT8']))
    c('Compute (map avx_cvtepi32_ps_list_c [%s]).' % '; '.join(zl(r[:8]) for r in recs['CVTPS']))
    c('Compute (map (fun p => avx_sub_epi32_list (fst p) (snd p)) [%s]).'
      % '; '.join('(%s, %s)' % (zl(r[:8]), zl(r[8:16])) for r in recs['SUB']))
    c('Compute (map (fun p => avx_mul_list (fst p) (snd p)) [%s]).'
      % '; '.join('(%s, %s)' % (zl(r[:8]), zl(r[8:16])) for r in recs['MUL']))
    c('Compute (map avx_cast256_128_list [%s]).' % '; '.join(zl(r[:8]) for r in recs['CAST']))
    c('Compute (map avx_extractf128_hi_list [%s]).' % '; '.join(zl(r[:8]) for r in recs['EXTR']))
    c('Compute (map (fun V => map bits32 (avx_storeu256_list V)) [%s]).' % '; '.join(zl(r[:8]) for r in recs['ST256']))
    c('Compute (map (fun p => avx_movehl_list (fst p) (snd p)) [%s]).'
      % '; '.join('(%s, %s)' % (zl(r[:4]), zl(r[4:8])) for r in recs['MOVEHL']))
    c('Compute (map (fun V => map bits32 (avx_storeu128_list V)) [%s]).' % '; '.join(zl(r[:4]) for r in recs['ST128']))
    c('Compute (map (fun V => map bits32 (avx_storel_pi_list V)) [%s]).' % '; '.join(zl(r[:4]) for r in recs['STL']))
    c('Compute (map (fun V => map bits32 (avx_store_ss_list V)) [%s]).' % '; '.join(zl(r[:4]) for r in recs['STSS']))
    # range hypotheses of avx_cvtepi32_ps_list_c_eq hold for every recorded input (patterns are unsigned 32-bit)
    return COQ_HEAD + '\n'.join(P) + '\n'


def x86_checks(recs, vals):
    assert len(vals) == 14, 'unexpected number of Compute results: %d' % len(vals)
    res = []
    sp = lambda flat, w: [flat[i:i + w] for i in range(0, len(flat), w)]

    def eq(label, exp, got):
        assert len(exp) == len(got), label + ': case count mismatch'
        bad = [i for i, (a, b) in enumerate(zip(exp, got)) if a != b]
        res.append((label, len(exp), len(exp) - len(bad), 0, bad[0] if bad else None, exp[bad[0]] if bad else None, got[bad[0]] if bad else None))

    for r in recs['CVTPS']:
        assert all(0 <= x < M32 for x in r[:8])
    eq('_mm256_set1_epi32 = avx_set1_epi32_list', [r[1:9] for r in recs['SET1E']], sp(vals[0], 8))
    eq('_mm256_set1_ps = avx_set1_list', [r[1:9] for r in recs['SET1P']], sp(vals[1], 8))
    eq('_mm_loadl_epi64 = avx_loadl_epi64_list', [r[25:29] for r in recs['LOADL']], sp(vals[2], 4))
    eq('_mm256_cvtepi8_epi32 = avx_cvtepi8_epi32_list', [r[4:12] for r in recs['CVT8']], sp(vals[3], 8))
    eq('_mm256_cvtepi32_ps = avx_cvtepi32_ps_list (via fp32_of_Z_c)', [r[8:16] for r in recs['CVTPS']], sp(vals[4], 8))
    eq('_mm256_sub_epi32 = avx_sub_epi32_list', [r[16:24] for r in recs['SUB']], sp(vals[5], 8))
    exp = [r[16:24] for r in recs['MUL']]
    got = sp(vals[6], 8)
    ex, nc, bad = mul_cmp(exp, got)
    res.append(('_mm256_mul_ps satisfies avx_mul_ok (reference product avx_mul_list; hardware lane equals it, or both NaN)',len(exp), ex, nc, None if not bad else bad, None, None))
    eq('_mm256_castps256_ps128 = avx_cast256_128_list', [r[8:12] for r in recs['CAST']], sp(vals[7], 4))
    eq('_mm256_extractf128_ps(.,1) = avx_extractf128_hi_list', [r[8:12] for r in recs['EXTR']], sp(vals[8], 4))
    eq('_mm256_storeu_ps = avx_storeu256_list', [r[8:16] for r in recs['ST256']], sp(vals[9], 8))
    eq('_mm_movehl_ps = avx_movehl_list', [r[8:12] for r in recs['MOVEHL']], sp(vals[10], 4))
    eq('_mm_storeu_ps = avx_storeu128_list', [r[4:8] for r in recs['ST128']], sp(vals[11], 4))
    eq('_mm_storel_pi = avx_storel_pi_list (+ neighbours untouched)', [r[4:8] for r in recs['STL']],
       [g + [DEAD] * 2 for g in sp(vals[12], 2)])
    eq('_mm_store_ss = avx_store_ss_list (+ neighbours untouched)', [r[4:8] for r in recs['STSS']],
       [g + [DEAD] * 3 for g in sp(vals[13], 1)])
    return res


def run_difftest(pkg, run, flags, execute, tools_dir):
    dt = run / 'difftest'
    dt.mkdir(parents=True, exist_ok=True)
    summary = {'neon': {}, 'x86': {}}

    def tally(isa, tag_of, results):
        for (label, n, exact, nanc, bad, e, g) in results:
            assert bad is None or (isinstance(bad, list) and not bad), '%s %s: mismatch (first %s: hardware=%s coq=%s)' % (isa, label, bad, e, g)
            assert n >= 3000, '%s %s: only %d cases' % (isa, label, n)
            ent = {'cases': n, 'exact_matches': exact, 'mismatches': 0}
            if nanc:
                ent['nan_class_only_matches'] = nanc
            summary[isa][label] = ent

    out = build_and_run_neon(tools_dir, run, pkg / 'proof/difftest/neon_dt.c')
    (dt / 'neon.out').write_text(out)
    recs = parse(out)
    for k in ('VDUP16', 'VDUPF', 'VLD1', 'GETLO16', 'GETHI16', 'MOVL', 'ADDW', 'CVTF', 'MULF', 'GETLOF', 'GETHIF', 'ST4', 'ST2', 'ST1L'):
        assert len(recs.get(k, [])) >= MIN_CASES[k], 'NEON record %s missing/too few' % k
    (dt / 'neon_dt.v').write_text(neon_coq(recs))
    execute(['qcp-env', 'coqc', *flags, dt / 'neon_dt.v'], 'difftest_neon', 1800)
    tally('neon', None, neon_checks(recs, coq_values((run / 'difftest_neon.log').read_text())))

    out = build_and_run_x86(run, pkg / 'proof/difftest/x86_dt.c')
    (dt / 'x86.out').write_text(out)
    recs = parse(out)
    for k in ('SET1E', 'SET1P', 'LOADL', 'CVT8', 'CVTPS', 'SUB', 'MUL', 'CAST', 'EXTR', 'ST256', 'MOVEHL', 'ST128', 'STL', 'STSS'):
        assert len(recs.get(k, [])) >= MIN_CASES[k], 'x86 record %s missing/too few' % k
    (dt / 'x86_dt.v').write_text(x86_coq(recs))
    execute(['qcp-env', 'coqc', *flags, dt / 'x86_dt.v'], 'difftest_x86', 1800)
    tally('x86', None, x86_checks(recs, coq_values((run / 'difftest_x86.log').read_text())))
    (dt / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    return summary
