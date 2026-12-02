#!/usr/bin/env python3
"""Differential test of the memory intrinsics of the x86 library: gen_mem.py <outdir> [--n N]
Loads/stores run on a buffer that ends exactly at a PROT_NONE page (an over-read/over-write faults, the harness dies);
stores also check that the bytes outside the written range are unchanged.  Coq check files DiffMem_*.v."""
import os, sys, random, subprocess, collections, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from gen import BUILDS, CFLAGS, FSPEC

R = random.Random(20261111)


def fw():
    m = R.randrange(3)
    return R.choice(FSPEC) if m == 0 else R.getrandbits(32)


def bytes_(n):
    return [R.choice([0, 1, 0x7F, 0x80, 0xFF, R.getrandbits(8), R.getrandbits(8)]) for _ in range(n)]


# ----- test descriptions: id, C kind, Coq function / check
TESTS = []


def add(**kw):
    TESTS.append(kw)


N = 120
cases = {}

# float loads: elements 4 bytes; region = (i + lanes) elements, load at element i
for tid, lanes, intr, al in (('loadu_ps8', 8, '_mm256_loadu_ps', 0), ('load_ps', 8, '_mm256_load_ps', 8), ('loadu_ps4', 4, '_mm_loadu_ps', 0)):
    cs = []
    for _ in range(N):
        i = R.randrange(0, 40) if not al else 8 * R.randrange(0, 5)
        T = [fw() for _ in range(i + lanes)]
        cs.append(dict(T=T, i=i))
    cases[tid] = cs

# maskload: region n floats, mask lanes beyond region have bit31 clear
cs = []
for _ in range(N * 2):
    n = R.randrange(1, 30)
    i = R.randrange(0, n)
    T = [fw() for _ in range(n)]
    M = []
    for j in range(8):
        inb = i + j < n
        m = R.choice([0, 0xFFFFFFFF, 0x80000000, 0x7FFFFFFF, R.getrandbits(32)])
        if not inb: m &= 0x7FFFFFFF
        M.append(m)
    cs.append(dict(T=T, i=i, M=M))
cases['maskload'] = cs
# loadl_pi
cs = []
for _ in range(N):
    n = R.randrange(2, 20)
    i = R.randrange(0, n - 1)
    cs.append(dict(T=[fw() for _ in range(n)], i=i, X=[fw() for _ in range(4)]))
cases['loadl_pi'] = cs
# byte loads
for tid, nb, al in (('loadu_si256_b', 32, 0), ('loadu_si128_b', 16, 0), ('load_si128_b', 16, 16), ('loadl_epi64_b', 8, 0), ('loadu_si64_b', 8, 0)):
    cs = []
    for _ in range(N):
        i = R.randrange(0, 40) if not al else al * R.randrange(0, 4)
        cs.append(dict(T=bytes_(i + nb), i=i))
    cases[tid] = cs
# int32 table
cs = []
for _ in range(N):
    i = R.randrange(0, 20)
    cs.append(dict(T=[R.choice([0, 0xFFFFFFFF, 0x80000000, R.getrandbits(32)]) for _ in range(i + 8)], i=i))
cases['loadu_si256_i32'] = cs
# float stores: V register, n floats
for tid, lanes, n in (('storeu_ps8', 8, 8), ('storeu_ps4', 4, 4), ('storel_pi', 4, 2), ('store_ss', 4, 1)):
    cases[tid] = [dict(V=[fw() for _ in range(lanes)], off=R.randrange(0, 5)) for _ in range(N)]
# byte stores
for tid, lanes, nb in (('storeu_si256_b', 8, 32), ('storeu_si128_b', 4, 16), ('storel_epi64_b', 4, 8), ('storeu_si64_b', 4, 8), ('storeu_si32_b', 4, 4), ('storeu_si16_b', 4, 2)):
    cases[tid] = [dict(V=[R.getrandbits(32) for _ in range(lanes)], off=R.randrange(0, 9)) for _ in range(N)]

# ===== v1.7.0 additions =====
# aligned 128-bit float load (element offset multiple of 4, so p + 4*i ends exactly 16 bytes before the guard page)
cases['load_ps4'] = []
for _ in range(N):
    i = 4 * R.randrange(0, 6)
    cases['load_ps4'].append(dict(T=[fw() for _ in range(i + 4)], i=i))
# pd stores (bytes)
for tid, lanes, nb in (('storeu_pd256_b', 8, 32), ('storeu_pd128_b', 4, 16), ('storel_pd_b', 4, 8)):
    cases[tid] = [dict(V=[R.getrandbits(32) for _ in range(lanes)], off=R.randrange(0, 9)) for _ in range(N)]
# word-view stores
for tid, lanes, nw in (('storeu_si128_w', 4, 4), ('storel_epi64_w', 4, 2)):
    cases[tid] = [dict(V=[R.getrandbits(32) for _ in range(lanes)], off=R.randrange(0, 6)) for _ in range(N)]
# masked 64-bit load over bytes: region n bytes, load at byte offset i; selected lanes must lie in the region
cases['maskload_pd_b'] = []
for _ in range(N * 2):
    n = R.randrange(8, 60)
    i = R.randrange(0, n - 7)
    T = bytes_(n)
    M = []
    for q in range(4):
        inb = i + 8 * q + 8 <= n
        hi = R.choice([0, 0xFFFFFFFF, 0x80000000, 0x7FFFFFFF, R.getrandbits(32)])
        if not inb: hi &= 0x7FFFFFFF
        M += [R.getrandbits(32) if R.random() < .3 else 0, hi]
    cases['maskload_pd_b'].append(dict(T=T, i=i, M=M))
# v1.7.2: uint32_t table view of _mm256_loadu_si256 (cells are unsigned words, including 0, 0xFFFFFFFF, 0x80000000)
cases['loadu_si256_u32'] = []
for _ in range(N):
    i = R.randrange(0, 20)
    cases['loadu_si256_u32'].append(dict(T=[R.choice([0, 0xFFFFFFFF, 0x80000000, 0x7FFFFFFF, 1, R.getrandbits(32), R.getrandbits(32)]) for _ in range(i + 8)], i=i))
# v1.7.3: int64_t table view of _mm256_loadu_si256: offsets 0..3 of an int64 buffer that ends at a guard page; values 0, -1, INT64_MIN/MAX, 1, random
I64V = [0, -1, -2**63, 2**63 - 1, 1, -2, 2**32, -2**32, 2**31, -2**31, 0xFFFFFFFF, -0xFFFFFFFF, 0x123456789ABCDEF0, -0x123456789ABCDEF0]
cases['loadu_si256_i64'] = []
for k in range(N):
    i = k % 4
    cases['loadu_si256_i64'].append(dict(T=[R.choice(I64V + [R.randrange(-2**63, 2**63), R.randrange(-2**63, 2**63)]) for _ in range(i + 4)], i=i))
# partially initialised 16-byte windows: the hardware reads real memory; bytes marked None carry random garbage in memory
for tid, al in (('loadu_si128_mix', 0), ('load_si128_mix', 16)):
    cs = []
    for _ in range(N * 2):
        i = R.randrange(0, 40) if not al else al * R.randrange(0, 4)
        Ln = i + 16
        T = bytes_(Ln)
        pre = R.randrange(0, 17)                       # prefix form: c valid bytes, rest garbage (the XNNPACK tail shape)
        use_prefix = R.random() < .6
        mask = [((1 if p < pre else 0) if use_prefix else (1 if R.random() < .5 else 0)) for p in range(16)]   # prefix or arbitrary holes
        full = [1] * Ln
        for p in range(16): full[i + p] = mask[p]
        cs.append(dict(T=T, i=i, S=full))
    cases[tid] = cs


def cstr(vals):
    return '{' + ','.join('%du' % v for v in vals) + '}'


def gen_c():
    L = ['#include <immintrin.h>', '#include <stdint.h>', '#include <stdio.h>', '#include <string.h>', '#include <stdlib.h>',
         '#include <sys/mman.h>', '#include <unistd.h>',
         'static unsigned char* GB; static size_t PG;',
         'static void ginit(void){ PG = (size_t)sysconf(_SC_PAGESIZE); GB = mmap(0, 3*PG, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0); if (GB==MAP_FAILED) exit(3); if (mprotect(GB+2*PG, PG, PROT_NONE)) exit(4); }',
         '/* region of L bytes that ends exactly at the guard page */',
         'static unsigned char* greg(size_t L){ return GB + 2*PG - L; }',
         'static void P(const char* id,int k,const uint32_t* w,int n,int ok){printf("%s %d %d %d",id,k,ok,n);for(int i=0;i<n;i++)printf(" %u",w[i]);printf("\\n");}',
         'static void PB(const char* id,int k,const unsigned char* w,int n,int ok){printf("%s %d %d %d",id,k,ok,n);for(int i=0;i<n;i++)printf(" %u",(unsigned)w[i]);printf("\\n");}']
    body = ['int main(void){ ginit(); uint32_t o[8]; (void)o;']
    for tid, lanes, intr, al in (('loadu_ps8', 8, '_mm256_loadu_ps', 0), ('load_ps', 8, '_mm256_load_ps', 8), ('loadu_ps4', 4, '_mm_loadu_ps', 0)):
        cs = cases[tid]
        for k, c in enumerate(cs):
            Ln = len(c['T'])
            st = '_mm256_storeu_ps((float*)o, v)' if lanes == 8 else '_mm_storeu_ps((float*)o, v)'
            body.append('  { unsigned char* p = greg(%d); const uint32_t d[%d]=%s; memcpy(p,d,%d); %s v = %s((const float*)(p+%d)); %s; P("%s",%d,o,%d,1); }' % (
                4 * Ln, Ln, cstr(c['T']), 4 * Ln, '__m256' if lanes == 8 else '__m128', intr, 4 * c['i'], st, tid, k, lanes))
    for k, c in enumerate(cases['maskload']):
        Ln = len(c['T'])
        body.append('  { unsigned char* p = greg(%d); const uint32_t d[%d]=%s; memcpy(p,d,%d); const uint32_t m[8]=%s; __m256 v = _mm256_maskload_ps((const float*)(p+%d), _mm256_loadu_si256((const __m256i*)m)); _mm256_storeu_ps((float*)o, v); P("maskload",%d,o,8,1); }' % (
            4 * Ln, Ln, cstr(c['T']), 4 * Ln, cstr(c['M']), 4 * c['i'], k))
    for k, c in enumerate(cases['loadl_pi']):
        Ln = len(c['T'])
        body.append('  { unsigned char* p = greg(%d); const uint32_t d[%d]=%s; memcpy(p,d,%d); const uint32_t x[4]=%s; __m128 v = _mm_loadl_pi(_mm_loadu_ps((const float*)x), (const __m64*)(p+%d)); _mm_storeu_ps((float*)o, v); P("loadl_pi",%d,o,4,1); }' % (
            4 * Ln, Ln, cstr(c['T']), 4 * Ln, cstr(c['X']), 4 * c['i'], k))
    byte_intr = {'loadu_si256_b': ('__m256i', '_mm256_loadu_si256((const __m256i_u*)(p+%d))', '_mm256_storeu_si256((__m256i*)o, v)', 8),
                 'loadu_si128_b': ('__m128i', '_mm_loadu_si128((const __m128i_u*)(p+%d))', '_mm_storeu_si128((__m128i*)o, v)', 4),
                 'load_si128_b': ('__m128i', '_mm_load_si128((const __m128i*)(p+%d))', '_mm_storeu_si128((__m128i*)o, v)', 4),
                 'loadl_epi64_b': ('__m128i', '_mm_loadl_epi64((const __m128i_u*)(p+%d))', '_mm_storeu_si128((__m128i*)o, v)', 4),
                 'loadu_si64_b': ('__m128i', '_mm_loadu_si64((const void*)(p+%d))', '_mm_storeu_si128((__m128i*)o, v)', 4)}
    for tid, (ty, ld, st, w) in byte_intr.items():
        for k, c in enumerate(cases[tid]):
            Ln = len(c['T'])
            body.append('  { unsigned char* p = greg(%d); const unsigned char d[%d]={%s}; memcpy(p,d,%d); %s v = %s; %s; P("%s",%d,o,%d,1); }' % (
                Ln, Ln, ','.join(str(x) for x in c['T']), Ln, ty, ld % c['i'], st, tid, k, w))
    for k, c in enumerate(cases['loadu_si256_i32']):
        Ln = len(c['T'])
        body.append('  { unsigned char* p = greg(%d); const uint32_t d[%d]=%s; memcpy(p,d,%d); __m256i v = _mm256_loadu_si256((const __m256i_u*)(p+%d)); _mm256_storeu_si256((__m256i*)o, v); P("loadu_si256_i32",%d,o,8,1); }' % (
            4 * Ln, Ln, cstr(c['T']), 4 * Ln, 4 * c['i'], k))
    fst = {'storeu_ps8': ('__m256', '_mm256_loadu_ps', '_mm256_storeu_ps((float*)(p+%d), v)', 8),
           'storeu_ps4': ('__m128', '_mm_loadu_ps', '_mm_storeu_ps((float*)(p+%d), v)', 4),
           'storel_pi': ('__m128', '_mm_loadu_ps', '_mm_storel_pi((__m64*)(p+%d), v)', 2),
           'store_ss': ('__m128', '_mm_loadu_ps', '_mm_store_ss((float*)(p+%d), v)', 1)}
    for tid, (ty, ld, st, n) in fst.items():
        for k, c in enumerate(cases[tid]):
            off = c['off']
            Ln = off + n          # floats in the region; the store ends exactly at the guard page
            body.append('  { unsigned char* p = greg(%d); memset(p, 0xA5, %d); unsigned char* q = p + %d; %s v = %s((const float*)%s); %s; '
                        'int ok = 1; for (int b = 0; b < %d; b++) if (p[b] != 0xA5) ok = 0; uint32_t w[%d]; memcpy(w, q, %d); P("%s",%d,w,%d,ok); }' % (
                            4 * Ln, 4 * Ln, 4 * off, ty, ld, '(uint32_t[%d])%s' % (8 if ty == '__m256' else 4, cstr(c['V'] + [0] * (8 - len(c['V'])) if ty == '__m256' else c['V'])),
                            st % (4 * off), 4 * off, n, 4 * n, tid, k, n))
    bst = {'storeu_si256_b': ('__m256i', '_mm256_loadu_si256((const __m256i*)%s)', '_mm256_storeu_si256((__m256i_u*)(p+%d), v)', 32),
           'storeu_si128_b': ('__m128i', '_mm_loadu_si128((const __m128i*)%s)', '_mm_storeu_si128((__m128i_u*)(p+%d), v)', 16),
           'storel_epi64_b': ('__m128i', '_mm_loadu_si128((const __m128i*)%s)', '_mm_storel_epi64((__m128i_u*)(p+%d), v)', 8),
           'storeu_si64_b': ('__m128i', '_mm_loadu_si128((const __m128i*)%s)', '_mm_storeu_si64((void*)(p+%d), v)', 8),
           'storeu_si32_b': ('__m128i', '_mm_loadu_si128((const __m128i*)%s)', '_mm_storeu_si32((void*)(p+%d), v)', 4),
           'storeu_si16_b': ('__m128i', '_mm_loadu_si128((const __m128i*)%s)', '_mm_storeu_si16((void*)(p+%d), v)', 2)}
    for tid, (ty, ld, st, nb) in bst.items():
        for k, c in enumerate(cases[tid]):
            off = c['off']
            Ln = off + nb
            body.append('  { unsigned char* p = greg(%d); memset(p, 0xA5, %d); const uint32_t vv[8]=%s; %s v = %s; %s; '
                        'int ok = 1; for (int b = 0; b < %d; b++) if (p[b] != 0xA5) ok = 0; PB("%s",%d,p+%d,%d,ok); }' % (
                            Ln, Ln, cstr(c['V'] + [0] * (8 - len(c['V']))), ty, ld % 'vv', st % off, off, tid, k, off, nb))
    # ===== v1.7.0 additions =====
    for k, c in enumerate(cases['load_ps4']):
        Ln = len(c['T'])
        body.append('  { unsigned char* p = greg(%d); const uint32_t d[%d]=%s; memcpy(p,d,%d); __m128 v = _mm_load_ps((const float*)(p+%d)); _mm_storeu_ps((float*)o, v); P("load_ps4",%d,o,4,1); }' % (
            4 * Ln, Ln, cstr(c['T']), 4 * Ln, 4 * c['i'], k))
    pst = {'storeu_pd256_b': ('__m256d', '_mm256_loadu_pd((const double*)%s)', '_mm256_storeu_pd((double*)(p+%d), v)', 32),
           'storeu_pd128_b': ('__m128d', '_mm_loadu_pd((const double*)%s)', '_mm_storeu_pd((double*)(p+%d), v)', 16),
           'storel_pd_b': ('__m128d', '_mm_loadu_pd((const double*)%s)', '_mm_storel_pd((double*)(p+%d), v)', 8)}
    for tid, (ty, ld, st, nb) in pst.items():
        for k, c in enumerate(cases[tid]):
            off = c['off']
            Ln = off + nb
            body.append('  { unsigned char* p = greg(%d); memset(p, 0xA5, %d); const uint32_t vv[8]=%s; %s v = %s; %s; '
                        'int ok = 1; for (int b = 0; b < %d; b++) if (p[b] != 0xA5) ok = 0; PB("%s",%d,p+%d,%d,ok); }' % (
                            Ln, Ln, cstr(c['V'] + [0] * (8 - len(c['V']))), ty, ld % 'vv', st % off, off, tid, k, off, nb))
    wst = {'storeu_si128_w': ('_mm_storeu_si128((__m128i_u*)(p+%d), v)', 4), 'storel_epi64_w': ('_mm_storel_epi64((__m128i_u*)(p+%d), v)', 2)}
    for tid, (st, nw) in wst.items():
        for k, c in enumerate(cases[tid]):
            off = c['off']
            Ln = off + nw                       # words in the region; the store ends exactly at the guard page
            body.append('  { unsigned char* p = greg(%d); memset(p, 0xA5, %d); const uint32_t vv[4]=%s; __m128i v = _mm_loadu_si128((const __m128i*)vv); %s; '
                        'int ok = 1; for (int b = 0; b < %d; b++) if (p[b] != 0xA5) ok = 0; uint32_t w[%d]; memcpy(w, p + %d, %d); P("%s",%d,w,%d,ok); }' % (
                            4 * Ln, 4 * Ln, cstr(c['V']), st % (4 * off), 4 * off, nw, 4 * off, 4 * nw, tid, k, nw))
    for k, c in enumerate(cases['maskload_pd_b']):
        Ln = len(c['T'])
        body.append('  { unsigned char* p = greg(%d); const unsigned char d[%d]={%s}; memcpy(p,d,%d); const uint32_t m[8]=%s; __m256d v = _mm256_maskload_pd((const double*)(p+%d), _mm256_loadu_si256((const __m256i*)m)); _mm256_storeu_pd((double*)o, v); P("maskload_pd_b",%d,o,8,1); }' % (
            Ln, Ln, ','.join(str(x) for x in c['T']), Ln, cstr(c['M']), c['i'], k))
    for k, c in enumerate(cases['loadu_si256_u32']):
        Ln = len(c['T'])
        body.append('  { unsigned char* p = greg(%d); const uint32_t d[%d]=%s; memcpy(p,d,%d); __m256i v = _mm256_loadu_si256((const __m256i_u*)(p+%d)); _mm256_storeu_si256((__m256i*)o, v); P("loadu_si256_u32",%d,o,8,1); }' % (
            4 * Ln, Ln, cstr(c['T']), 4 * Ln, 4 * c['i'], k))
    for k, c in enumerate(cases['loadu_si256_i64']):
        Ln = len(c['T'])
        body.append('  { unsigned char* p = greg(%d); const int64_t d[%d]={%s}; memcpy(p,d,%d); __m256i v = _mm256_loadu_si256((const __m256i_u*)(p+%d)); _mm256_storeu_si256((__m256i*)o, v); P("loadu_si256_i64",%d,o,8,1); }' % (
            8 * Ln, Ln, ','.join('%dLL' % v if v != -2**63 else '(-9223372036854775807LL-1)' for v in c['T']), 8 * Ln, 8 * c['i'], k))
    for tid, ld in (('loadu_si128_mix', '_mm_loadu_si128((const __m128i_u*)(p+%d))'), ('load_si128_mix', '_mm_load_si128((const __m128i*)(p+%d))')):
        for k, c in enumerate(cases[tid]):
            Ln = len(c['T'])
            body.append('  { unsigned char* p = greg(%d); const unsigned char d[%d]={%s}; memcpy(p,d,%d); __m128i v = %s; _mm_storeu_si128((__m128i*)o, v); P("%s",%d,o,4,1); }' % (
                Ln, Ln, ','.join(str(x) for x in c['T']), Ln, ld % c['i'], tid, k))
    body.append('  return 0; }')
    return '\n'.join(L + body) + '\n'


def sgn(b):
    return b - 256 if b >= 128 else b


def coq(outs, outdir):
    # parse outputs per build -> (tid,k) -> set of tuples ; also ok flags
    res = collections.defaultdict(set)
    okflag = collections.defaultdict(lambda: 1)
    for tag, txt in outs.items():
        for l in txt.splitlines():
            p = l.split()
            tid, k, ok, n = p[0], int(p[1]), int(p[2]), int(p[3])
            res[(tid, k)].add(tuple(int(x) for x in p[4:4 + n]))
            okflag[(tid, k)] &= ok
    bad = [k for k, v in okflag.items() if not v]
    inconsist = [k for k, v in res.items() if len(v) != 1]
    L = ['(* GENERATED by lib/x86/difftest/gen_mem.py: memory intrinsics vs the real instructions (guard-page harness). *)',
         'From Coq Require Import ZArith List Lia Bool.', 'From AUXLib Require Import ListLib.', 'From SimpleC.SL Require Import FloatLib.',
         'From X86Lib Require Import X86Base X86Lib.', 'From X86Lib Require Import DiffBase.', 'Import ListNotations.', 'Local Open Scope Z_scope.',
         'Fixpoint maskload_okb_aux (M : list Z) (i n : Z) (js : list Z) : bool := match js with [] => true | j :: js => (negb (Z.testbit (Znth j M 0) 31) || ((0 <=? i + j) && (i + j <? n))) && maskload_okb_aux M i n js end.',
         'Definition maskload_okb (M : list Z) (i n : Z) : bool := maskload_okb_aux M i n [0;1;2;3;4;5;6;7].',
         'Definition maskload_pd_okb (M : list Z) (i n : Z) : bool := forallb (fun q => negb (Z.testbit (Znth (2 * q + 1) M 0) 31) || ((0 <=? i + 8 * q) && (i + 8 * q + 8 <=? n))) [0;1;2;3].', '']
    fl = lambda l: '[' + '; '.join('(%d)' % x for x in l) + ']'
    def emit(tid, mk_row, chk, nm):
        rows = []
        for k, c in enumerate(cases[tid]):
            (o,) = list(res[(tid, k)]) if len(res[(tid, k)]) == 1 else (list(res[(tid, k)])[0],)
            rows.append(mk_row(c, list(o)))
        L.append('Definition dm_%s : list (list (list Z)) := [\n  %s].' % (nm, ';\n  '.join(rows)))
        L.append('Definition cm_%s (d : list (list (list Z))) : bool := forallb (fun c => %s) d.' % (nm, chk))
        L.append('Lemma okm_%s : cm_%s dm_%s = true.\nProof. vm_compute. reflexivity. Qed.\n' % (nm, nm, nm))
    for tid, nm_fn in (('loadu_ps8', 'x86_loadu_ps8'), ('load_ps', 'x86_loadu_ps8'), ('loadu_ps4', 'x86_loadu_ps4')):
        emit(tid, lambda c, o: '[%s; %s; %s]' % (fl(c['T']), fl([c['i']]), fl(o)),
             'leqb (nth 2 c []) (%s (map of32 (nth 0 c [])) (hd 0 (nth 1 c [])))' % nm_fn, tid)
    emit('maskload', lambda c, o: '[%s; %s; %s; %s]' % (fl(c['T']), fl([c['i']]), fl(c['M']), fl(o)),
         'leqb (nth 3 c []) (x86_mm256_maskload_ps (nth 2 c []) (map of32 (nth 0 c [])) (hd 0 (nth 1 c []))) && maskload_okb (nth 2 c []) (hd 0 (nth 1 c [])) (Zlength (nth 0 c []))', 'maskload')
    emit('loadl_pi', lambda c, o: '[%s; %s; %s; %s]' % (fl(c['T']), fl([c['i']]), fl(c['X']), fl(o)),
         'leqb (nth 3 c []) (x86_mm_loadl_pi (nth 2 c []) (map of32 (nth 0 c [])) (hd 0 (nth 1 c [])))', 'loadl_pi')
    for tid, fn in (('loadu_si256_b', 'x86_mm256_loadu_si256_b'), ('loadu_si128_b', 'x86_mm_loadu_si128_b'), ('load_si128_b', 'x86_mm_loadu_si128_b'),
                    ('loadl_epi64_b', 'x86_mm_loadl_epi64_b'), ('loadu_si64_b', 'x86_mm_loadl_epi64_b')):
        # the same bytes are given as unsigned (UChar array) and signed (Char array) cells; both must give the hardware result
        emit(tid, lambda c, o: '[%s; %s; %s; %s]' % (fl(c['T']), fl([c['i']]), fl(o), fl([sgn(b) for b in c['T']])),
             'leqb (nth 2 c []) (%s (nth 0 c []) (hd 0 (nth 1 c []))) && leqb (nth 2 c []) (%s (nth 3 c []) (hd 0 (nth 1 c [])))' % (fn, fn), tid)
    emit('loadu_si256_i32', lambda c, o: '[%s; %s; %s]' % (fl(c['T']), fl([c['i']]), fl(o)),
         'leqb (nth 2 c []) (x86_mm256_loadu_si256_i32 (nth 0 c []) (hd 0 (nth 1 c [])))', 'loadu_si256_i32')
    for tid, n in (('storeu_ps8', 8), ('storeu_ps4', 4), ('storel_pi', 2), ('store_ss', 1)):
        emit(tid, lambda c, o: '[%s; %s]' % (fl(c['V']), fl(o)),
             'leqb (nth 1 c []) (map bits32 (x86_store_ps (nth 0 c []) %d))' % n, tid)
    for tid, nb in (('storeu_si256_b', 32), ('storeu_si128_b', 16), ('storel_epi64_b', 8), ('storeu_si64_b', 8), ('storeu_si32_b', 4), ('storeu_si16_b', 2)):
        emit(tid, lambda c, o: '[%s; %s]' % (fl(c['V']), fl(o)),
             'leqb (nth 1 c []) (x86_store_bytes_u (nth 0 c []) %d) && leqb (map s8 (nth 1 c [])) (x86_store_bytes_s (nth 0 c []) %d)' % (nb, nb), tid)
    # ===== v1.7.0 additions =====
    emit('load_ps4', lambda c, o: '[%s; %s; %s]' % (fl(c['T']), fl([c['i']]), fl(o)),
         'leqb (nth 2 c []) (x86_loadu_ps4 (map of32 (nth 0 c [])) (hd 0 (nth 1 c [])))', 'load_ps4')
    for tid, nb in (('storeu_pd256_b', 32), ('storeu_pd128_b', 16), ('storel_pd_b', 8)):
        emit(tid, lambda c, o: '[%s; %s]' % (fl(c['V']), fl(o)),
             'leqb (nth 1 c []) (x86_store_bytes_u (nth 0 c []) %d) && leqb (map s8 (nth 1 c [])) (x86_store_bytes_s (nth 0 c []) %d)' % (nb, nb), tid)
    for tid, nw in (('storeu_si128_w', 4), ('storel_epi64_w', 2)):
        emit(tid, lambda c, o: '[%s; %s]' % (fl(c['V']), fl(o)),
             'leqb (nth 1 c []) (x86_store_words (nth 0 c []) %d)' % nw, tid)
    emit('maskload_pd_b', lambda c, o: '[%s; %s; %s; %s; %s]' % (fl(c['T']), fl([c['i']]), fl(c['M']), fl(o), fl([sgn(b) for b in c['T']])),
         'leqb (nth 3 c []) (x86_mm256_maskload_pd_b (nth 2 c []) (nth 0 c []) (hd 0 (nth 1 c []))) && leqb (nth 3 c []) (x86_mm256_maskload_pd_b (nth 2 c []) (nth 4 c []) (hd 0 (nth 1 c []))) && maskload_pd_okb (nth 2 c []) (hd 0 (nth 1 c [])) (Zlength (nth 0 c []))', 'maskload_pd_b')
    # mixed windows: S is given as a list of 0 (None) / 1 (Some) marks over the whole buffer; the relation must hold for the observed result
    emit('loadu_si256_u32', lambda c, o: '[%s; %s; %s]' % (fl(c['T']), fl([c['i']]), fl(o)),
         'leqb (nth 2 c []) (x86_mm256_loadu_si256_u32 (nth 0 c []) (hd 0 (nth 1 c [])))', 'loadu_si256_u32')
    emit('loadu_si256_i64', lambda c, o: '[%s; %s; %s]' % (fl(c['T']), fl([c['i']]), fl(o)),
         'leqb (nth 2 c []) (x86_mm256_loadu_si256_i64 (nth 0 c []) (hd 0 (nth 1 c [])))', 'loadu_si256_i64')
    for tid in ('loadu_si128_mix', 'load_si128_mix'):
        emit(tid, lambda c, o: '[%s; %s; %s; %s; %s]' % (fl(c['T']), fl([c['i']]), fl(c['S']), fl(o), fl([sgn(b) for b in c['T']])),
             'mixrelb (hd 0 (nth 1 c [])) (mk_mix (nth 0 c []) (nth 2 c [])) (nth 3 c []) && mixrelb (hd 0 (nth 1 c [])) (mk_mix (nth 4 c []) (nth 2 c [])) (nth 3 c [])', tid)
    open(os.path.join(outdir, 'DiffMem_0.v'), 'w').write('\n'.join(L) + '\n')
    return bad, inconsist


if __name__ == '__main__':
    outdir = sys.argv[1]
    os.makedirs(outdir, exist_ok=True)
    src = os.path.join(outdir, 'hw_mem.c')
    open(src, 'w').write(gen_c())
    outs = {}
    for name, cmd in BUILDS:
        tag = name + cmd[-1]
        exe = os.path.join(outdir, 'hw_mem_' + tag)
        r = subprocess.run(cmd + CFLAGS + ['-o', exe, src], capture_output=True, text=True)
        if r.returncode:
            sys.exit('build failed %s: %s' % (tag, r.stderr[:3000]))
        p = subprocess.run([exe], capture_output=True, text=True)
        if p.returncode:
            sys.exit('run failed %s rc=%d (guard page fault = over-read/over-write?)' % (tag, p.returncode))
        outs[tag] = p.stdout
        open(os.path.join(outdir, 'hw_mem_%s.out' % tag), 'w').write(p.stdout)
    bad, inc = coq(outs, outdir)
    print('memory cases', sum(len(v) for v in cases.values()), 'frame violations:', bad, 'build disagreements:', inc)
