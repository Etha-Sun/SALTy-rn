#!/usr/bin/env python3
"""Phase-1 integer/shuffle probe: evaluate the approved packages' OWN list-level contract functions (Coq vm_compute)
and compare with the real instruction (gcc -mavx2 on this host) on special + random vectors.
Usage: intprobe.py gen | run | cmp"""
import os, sys, re, json, random, subprocess, collections
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
D = os.path.join(HERE, 'scratch', 'intprobe')
os.makedirs(D, exist_ok=True)

SPECIAL = [0, 1, 0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x01020304, 0x80808080,
           0x7F7F7F7F, 0xFF00FF00, 0x00FF00FF, 0x0F0E0D0C, 0x80000001, 0xFFFFFF80, 0x0000007F]
rng = random.Random(20261109)


def vec(w):
    mode = rng.randrange(4)
    if mode == 0: return [rng.choice(SPECIAL) for _ in range(w)]
    if mode == 1: return [rng.getrandbits(32) for _ in range(w)]
    if mode == 2:  # byte-structured
        return [sum(rng.choice([0, 1, 0x7F, 0x80, 0xFF, rng.getrandbits(8)]) << (8 * k) for k in range(4)) for _ in range(w)]
    return [rng.choice(SPECIAL) if rng.random() < .5 else rng.getrandbits(32) for _ in range(w)]


IMMS_SHIFT = [0, 1, 7, 8, 16, 31, 32, 33, 63, 64, 200]
# test table: name -> dict(w_in list, w_out, imms, hw (C statement on A,B,C,R), pk {pkg: coq expr over X Y Z I})
T = []
def add(name, w_in, w_out, hw, pk, imms=None, scalar=False):
    T.append(dict(name=name, w_in=w_in, w_out=w_out, hw=hw, pk=pk, imms=imms, scalar=scalar))

M = '_mm256_'
# --- 256-bit integer ops
add('add_epi32', [8, 8], 8, 'R = _mm256_add_epi32(A, B);', {'W09': 'xv_add32 X Y'})
add('sub_epi32', [8, 8], 8, 'R = _mm256_sub_epi32(A, B);', {'W07': 'x86_sub_epi32_list X Y', 'W16': 'avx_sub_epi32_list X Y'})
add('mullo_epi32', [8, 8], 8, 'R = _mm256_mullo_epi32(A, B);', {'W07': 'x86_mullo_epi32_list X Y'})
add('cmpgt_epi32', [8, 8], 8, 'R = _mm256_cmpgt_epi32(A, B);', {'W07': 'x86_cmpgt_epi32_list X Y'})
add('blendv_epi8', [8, 8, 8], 8, 'R = _mm256_blendv_epi8(A, B, C);', {'W07': 'x86_blendv_epi8_list X Y Z'})
add('blendv_ps', [8, 8, 8], 8, 'R = _mm256_castps_si256(_mm256_blendv_ps(_mm256_castsi256_ps(A), _mm256_castsi256_ps(B), _mm256_castsi256_ps(C)));',
    {'W02': 'avx_blendv_list X Y Z', 'W07': 'x86_blendv_ps_list X Y Z', 'W09': 'xv_blendv X Y Z', 'W10': 'avx_blendv_list X Y Z'})
add('max_epu8_256', [8, 8], 8, 'R = _mm256_max_epu8(A, B);', {'W12': 'avx_max_epu8 X Y'})
add('min_epu8_256', [8, 8], 8, 'R = _mm256_min_epu8(A, B);', {'W12': 'avx_min_epu8 X Y'})
add('max_epi8_256', [8, 8], 8, 'R = _mm256_max_epi8(A, B);', {'W12': 'avx_max_epi8 X Y'})
add('min_epi8_256', [8, 8], 8, 'R = _mm256_min_epi8(A, B);', {'W12': 'avx_min_epi8 X Y'})
add('sub_epi8_256', [8, 8], 8, 'R = _mm256_sub_epi8(A, B);', {'W06': 'from64 (av_sub8_l (to64 X) (to64 Y))'})
add('subs_epi8_256', [8, 8], 8, 'R = _mm256_subs_epi8(A, B);', {'W06': 'from64 (av_subs8_l (to64 X) (to64 Y))'})
add('xor_si256', [8, 8], 8, 'R = _mm256_xor_si256(A, B);', {'W06': 'from64 (av_xor_l (to64 X) (to64 Y))'})
add('shuffle_epi8_256', [8, 8], 8, 'R = _mm256_shuffle_epi8(A, B);', {'W06': 'from64 (av_shuf256_l (to64 X) (to64 Y))'})
add('slli_epi32_256', [8], 8, 'R = _mm256_slli_epi32(A, @I@);', {'W09': 'xv_slli X I'}, imms=IMMS_SHIFT)
add('permutevar_ps', [8, 8], 8, 'R = _mm256_castps_si256(_mm256_permutevar_ps(_mm256_castsi256_ps(A), B));', {'W09': 'xv_permutevar X Y'})
add('castsi256_si128', [8], 4, 'R4 = _mm256_castsi256_si128(A);', {'W06': 'from64 (av_cast_l (to64 X))', 'W07': 'x86_castsi256_si128_list X',
    'W12': 'avx_cast256_128 X', 'W02': 'avx_cast256_128_list X', 'W10': 'avx_cast256_128_list X'})
add('extracti128', [8], 4, 'R4 = _mm256_extracti128_si256(A, @I@);', {'W07': 'x86_extracti128_list X I', 'W09': 'xv_extract128 I X'}, imms=[0, 1])
add('extractf128_hi', [8], 4, 'R4 = _mm_castps_si128(_mm256_extractf128_ps(_mm256_castsi256_ps(A), 1));',
    {'W02': 'avx_extractf128_hi_list X', 'W10': 'avx_extractf128_hi_list X'})
add('insertf128_hi', [8, 4], 8, 'R = _mm256_castps_si256(_mm256_insertf128_ps(_mm256_castsi256_ps(A), _mm_castsi128_ps(B4), 1));', {'W10': 'avx_insertf128_hi_list X Y'})
add('cvtepi8_epi32', [4], 8, 'R = _mm256_cvtepi8_epi32(A4);', {'W07': 'x86_cvtepi8_epi32_list X', 'W16': 'avx_cvtepi8_epi32_list X'})
add('broadcastsi128', [4], 8, 'R = _mm256_broadcastsi128_si256(A4);', {'W06': 'from64 (av_bcast_l (to64 X))'})
# --- 128-bit ops
add('packs_epi16', [4, 4], 4, 'R4 = _mm_packs_epi16(A4, B4);', {'W07': 'x86_packs_epi16_list X Y'})
add('packs_epi32', [4, 4], 4, 'R4 = _mm_packs_epi32(A4, B4);', {'W07': 'x86_packs_epi32_list X Y'})
add('max_epu8_128', [4, 4], 4, 'R4 = _mm_max_epu8(A4, B4);', {'W12': 'avx_max_epu8 X Y'})
add('min_epu8_128', [4, 4], 4, 'R4 = _mm_min_epu8(A4, B4);', {'W12': 'avx_min_epu8 X Y'})
add('max_epi8_128', [4, 4], 4, 'R4 = _mm_max_epi8(A4, B4);', {'W12': 'avx_max_epi8 X Y'})
add('min_epi8_128', [4, 4], 4, 'R4 = _mm_min_epi8(A4, B4);', {'W12': 'avx_min_epi8 X Y'})
add('srli_epi32_128', [4], 4, 'R4 = _mm_srli_epi32(A4, @I@);', {'W06': 'from64 (av_srli32_l (to64 X) I)', 'W07': 'x86_srli_epi32_list X I', 'W12': 'avx_srli_epi32 X I'}, imms=IMMS_SHIFT)
add('srli_epi64_128', [4], 4, 'R4 = _mm_srli_epi64(A4, @I@);', {'W06': 'from64 (av_srli64_l (to64 X) I)', 'W07': 'x86_srli_epi64_list X I', 'W12': 'avx_srli_epi64 X I'}, imms=IMMS_SHIFT)
add('slli_epi32_128', [4], 4, 'R4 = _mm_slli_epi32(A4, @I@);', {'W10': 'avx_slli128_list X I'}, imms=IMMS_SHIFT)
add('unpackhi_epi64', [4, 4], 4, 'R4 = _mm_unpackhi_epi64(A4, B4);', {'W06': 'from64 (av_unpackhi_l (to64 X) (to64 Y))', 'W12': 'avx_unpackhi_epi64 X Y'})
add('shuffle_epi8_128', [4, 4], 4, 'R4 = _mm_shuffle_epi8(A4, B4);', {'W06': 'from64 (av_shuf128_l (to64 X) (to64 Y))'})
add('sub_epi8_128', [4, 4], 4, 'R4 = _mm_sub_epi8(A4, B4);', {'W06': 'from64 (av_sub8_l (to64 X) (to64 Y))'})
add('subs_epi8_128', [4, 4], 4, 'R4 = _mm_subs_epi8(A4, B4);', {'W06': 'from64 (av_subs8_l (to64 X) (to64 Y))'})
add('xor_si128', [4, 4], 4, 'R4 = _mm_xor_si128(A4, B4);', {'W06': 'from64 (av_xor_l (to64 X) (to64 Y))'})
add('movehl', [4, 4], 4, 'R4 = _mm_castps_si128(_mm_movehl_ps(_mm_castsi128_ps(A4), _mm_castsi128_ps(B4)));',
    {'W02': 'avx_movehl_list X Y', 'W08': 'sse_movehl_lanes X Y', 'W09': 'xv_movehl X Y', 'W10': 'avx_movehl_list X Y', 'W15': 'avx_movehl_list X Y',
     'W16': 'avx_movehl_list X Y', 'W21': 'avx_movehl_list X Y', 'W24': 'avx_movehl_list X Y', 'W27': 'avx_movehl_list X Y'})
add('movehdup', [4], 4, 'R4 = _mm_castps_si128(_mm_movehdup_ps(_mm_castsi128_ps(A4)));', {'W21': 'avx_movehdup_list X'})
add('movelh', [4, 4], 4, 'R4 = _mm_castps_si128(_mm_movelh_ps(_mm_castsi128_ps(A4), _mm_castsi128_ps(B4)));', {'W08': 'sse_movelh_lanes X Y'})
add('unpacklo_ps', [4, 4], 4, 'R4 = _mm_castps_si128(_mm_unpacklo_ps(_mm_castsi128_ps(A4), _mm_castsi128_ps(B4)));', {'W08': 'sse_unpacklo_lanes X Y'})
add('extract_epi8', [4], 1, 'int v = _mm_extract_epi8(A4, @I@); R4 = _mm_cvtsi32_si128(v);', {'W06': 'let L := to64 X in [av_ext8 (Znth 0 L 0) (Znth 1 L 0) I]', 'W07': '[x86_extract_epi8_val X I]'},
    imms=list(range(16)))
add('cvtsi128_si32', [4], 1, 'R4 = _mm_cvtsi32_si128(_mm_cvtsi128_si32(A4));', {'W12': '[avx_cvtsi128_si32 X mod 4294967296]'})

PK = {
 'W02': (['X86Lanes'], 'From X86Lanes Require Import LaneBase AvxLanes AvxLists.'),
 'W06': (['AvxL'], 'From AvxL Require Import AvxModel AvxLists.'),
 'W07': (['PreluSpec', 'X86Contracts'], 'From X86Contracts Require Import X86Lanes X86Lists.'),
 'W08': (['IbSpec', 'IbSseLib'], 'From IbSseLib Require Import SseLanes.'),
 'W09': (['VektoAvx2'], 'From VektoAvx2 Require Import Lanes.'),
 'W10': (['SigLanes'], 'From SigLanes Require Import LaneBase AvxLanes AvxLists.'),
 'W12': (['VclampSpec', 'AvxM'], 'From AvxM Require Import AvxModel.'),
 'W15': (['AvxX'], 'From AvxX Require Import LaneBase AvxLanes AvxLists.'),
 'W16': (['VcvtLanes'], 'From VcvtLanes Require Import LaneBase LaneLists FpCompute AvxLanes.'),
 'W21': (['RmaxF32', 'X86Lanes'], 'From X86Lanes Require Import AvxLists.'),
 'W24': (['X86Lanes'], 'From X86Lanes Require Import LaneBase AvxLanes AvxLists.'),
 'W27': (['X86Lanes'], 'From X86Lanes Require Import LaneBase AvxLanes AvxLists.'),
}
N = 160


def cases_for(t):
    return [[vec(w) for w in t['w_in']] for _ in range(N)]


def gen():
    data = {}
    for t in T:
        data[t['name']] = cases_for(t)
    json.dump(data, open(os.path.join(D, 'cases.json'), 'w'))
    # ---- C harness
    c = ['#include <immintrin.h>', '#include <stdint.h>', '#include <stdio.h>', '#include <string.h>',
         'static __m256i L8(const uint32_t* p){return _mm256_loadu_si256((const __m256i*)p);}',
         'static __m128i L4(const uint32_t* p){return _mm_loadu_si128((const __m128i*)p);}',
         'static void P(const char* n,int imm,int k,const uint32_t* o,int w){printf("%s %d %d",n,imm,k);for(int i=0;i<w;i++)printf(" %u",o[i]);printf("\\n");}',
         'int main(void){ uint32_t o[8]; uint32_t a[8],b[8],c[8]; __m256i A,B,C,R; __m128i A4,B4,C4,R4; (void)A;(void)B;(void)C;(void)R;(void)A4;(void)B4;(void)C4;(void)R4;(void)a;(void)b;(void)c;']
    for t in T:
        cs = data[t['name']]
        imms = t['imms'] or [0]
        for imm in imms:
            for k, case in enumerate(cs):
                wi = t['w_in']
                regs = ['a', 'b', 'c']
                setup = []
                for i, w in enumerate(wi):
                    setup.append('%suint32_t t%d[%d] = {%s};' % ('{ ' if i == 0 else '', i, w, ','.join('%du' % x for x in case[i])))
                    if w == 8:
                        setup.append('%s = L8(t%d); %s4 = _mm256_castsi256_si128(%s);' % ('ABC'[i], i, 'ABC'[i], 'ABC'[i]))
                    else:
                        setup.append('%s4 = L4(t%d); %s = _mm256_castsi128_si256(%s4);' % ('ABC'[i], i, 'ABC'[i], 'ABC'[i]))
                hw = t['hw'].replace('@I@', str(imm))
                wo = t['w_out']
                if wo == 8:
                    store = '_mm256_storeu_si256((__m256i*)o, R);'
                else:
                    store = '_mm_storeu_si128((__m128i*)o, R4);'
                c.append('  ' + ' '.join(setup) + ' ' + hw + ' ' + store + ' P("%s",%d,%d,o,%d); }' % (t['name'], imm, k, wo))
    c.append('  return 0; }')
    open(os.path.join(D, 'hw_int.c'), 'w').write('\n'.join(c) + '\n')
    # ---- Coq probes
    for pk, (nss, imp) in PK.items():
        tests = [t for t in T if pk in t['pk']]
        v = ['From Coq Require Import ZArith List.', 'From AUXLib Require Import ListLib.', 'Import ListNotations.', imp, 'Local Open Scope Z_scope.',
             'Definition to64 (l : list Z) : list Z := match l with | [a;b;c;d] => [a + 4294967296 * b; c + 4294967296 * d] | [a;b;c;d;e;f;g;h] => [a + 4294967296 * b; c + 4294967296 * d; e + 4294967296 * f; g + 4294967296 * h] | _ => l end.',
             'Definition from64 (l : list Z) : list Z := flat_map (fun w => [w mod 4294967296; (w / 4294967296) mod 4294967296]) l.']
        for t in tests:
            e = re.sub(r'\bZ\b', 'Zc', t['pk'][pk])
            imms = t['imms'] or [None]
            for imm in imms:
                v.append('Compute 900000001.')
                lst = '[' + '; '.join('[' + '; '.join('[' + '; '.join(str(x) for x in vv) + ']' for vv in case) + ']' for case in data[t['name']]) + ']'
                body = 'let X := nth 0 cs [] in let Y := nth 1 cs [] in let Zc := nth 2 cs [] in let I := %s in %s' % (imm if imm is not None else 0, e)
                v.append('Compute (map (fun cs : list (list Z) => %s) %s).' % (body, lst))
        open(os.path.join(D, pk + '.v'), 'w').write('\n'.join(v) + '\n')
    print('generated', len(T), 'tests')


def run_one(pk):
    nss, imp = PK[pk]
    qs = []
    for ns in nss:
        qs += ['-Q', os.path.join(HERE, 'scratch', 'orig', pk, ns), ns]
    out = open(os.path.join(D, pk + '.raw'), 'w')
    r = subprocess.run([ENV] + FL + qs + [os.path.join(D, pk + '.v')], stdout=out, stderr=subprocess.STDOUT, timeout=3000)
    return pk, r.returncode


def run():
    if not os.path.exists(os.path.join(D, 'hw_int')):
        subprocess.run(['gcc', '-O1', '-mavx2', '-o', os.path.join(D, 'hw_int'), os.path.join(D, 'hw_int.c')], check=True)
    with open(os.path.join(D, 'hw_int.out'), 'w') as f:
        subprocess.run([os.path.join(D, 'hw_int')], stdout=f, check=True)
    with ThreadPoolExecutor(8) as ex:
        for r in ex.map(run_one, list(PK)):
            print(*r)


def cmp():
    hw = collections.defaultdict(dict)
    for l in open(os.environ.get('INTPROBE_HW', os.path.join(D, 'hw_int.out'))):
        p = l.split()
        hw[(p[0], int(p[1]))][int(p[2])] = [int(x) for x in p[3:]]
    data = json.load(open(os.path.join(D, 'cases.json')))
    summary = {}
    for pk in PK:
        raw = open(os.path.join(D, pk + '.raw')).read()
        segs = re.split(r'=\s*900000001\s*\n\s*:\s*Z', raw)[1:]
        tests = [t for t in T if pk in t['pk']]
        jobs = []
        for t in tests:
            for imm in (t['imms'] or [None]):
                jobs.append((t, imm))
        if len(segs) != len(jobs):
            print(pk, 'SEGMENT COUNT', len(segs), len(jobs), raw[-300:].replace('\n', ' '))
            continue
        for (t, imm), seg in zip(jobs, segs):
            m = re.search(r'=\s*\[(.*)\]\s*:\s*list', seg, re.S)
            if not m:
                print(pk, t['name'], 'NOPARSE', seg[:200].replace('\n', ' '))
                continue
            res = re.findall(r'\[([^\[\]]*)\]', m.group(1))
            res = [[int(x) for x in re.findall(r'-?\d+', r)] for r in res]
            h = hw[(t['name'], imm if imm is not None else 0)]
            bad = 0
            first = None
            for k, r in enumerate(res):
                want = h[k][:len(r)] if t['w_out'] != 1 else h[k][:1]
                r2 = [x % 4294967296 for x in r]
                if r2 != want[:len(r2)] or len(r2) != (t['w_out'] if t['w_out'] != 1 else 1):
                    bad += 1
                    if first is None: first = (k, data[t['name']][k], r2, want)
            key = '%s/%s%s' % (pk, t['name'], '' if imm is None else '@%d' % imm)
            summary[key] = (len(res), bad)
            if bad:
                print('MISMATCH', key, bad, '/', len(res), 'first:', first)
    ok = sum(1 for v in summary.values() if v[1] == 0)
    print('checked', len(summary), 'package-function(-imm) combinations;', ok, 'without any mismatch;', sum(v[1] for v in summary.values()), 'bad cases')
    json.dump(summary, open('logs/intprobe_summary.json', 'w'), indent=1)


if __name__ == '__main__':
    {'gen': gen, 'run': run, 'cmp': cmp}[sys.argv[1]]()
