#!/usr/bin/env python3
"""Generates the differential-test sources for the named Coq lane functions (contracts/avx, contracts/neon).
For every function the SAME xorshift64 stream builds the inputs on both sides (C harness with the real
intrinsics, Coq computation of the named function); a 64-bit FNV-1a hash over all outputs is compared.
usage: gen.py OUTDIR N     (writes hw_avx.c hw_neon.c D_<fn>.v funcs.json)"""
import json, sys, os

MASK = (1 << 64) - 1
SPECIALS = [0, 1, 2, 3, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff, 0x7fffffff, 0x80000000, 0xffffffff, 0xfffffffe,
            0xff80, 0x00ff00ff, 0x80008000, 0x7f7f7f7f, 0x80808080, 0xffffff80]

# ---- argument kinds: name -> (C declaration/generation code, Coq generator expression) ----
def kind_info(k):
    """returns (ctype_decl, gen_c(var), gen_coq(var)) pieces."""
    t = k.split(':')
    if t[0] == 'W':      # u32 words
        n = int(t[1]); return ('uint32_t %%s[%d];' % n, 'for(int i=0;i<%d;i++) %%s[i]=(uint32_t)gbits(32);' % n, 'gW %d' % n)
    if t[0] == 'CNT':
        return ('uint32_t %s[4];', 'gcnt(%s);', 'gCNT')
    if t[0] == 'S':      # signed scalar
        w = int(t[1]); return ({8: 'int8_t %s;', 16: 'int16_t %s;', 32: 'int32_t %s;', 64: 'int64_t %s;'}[w],
                               '%%s=(%s)gsgn(%d);' % ({8: 'int8_t', 16: 'int16_t', 32: 'int32_t', 64: 'int64_t'}[w], w), 'gS %d' % w)
    if t[0] == 'B':      # int8 bytes
        n = int(t[1]); return ('int8_t %%s[%d];' % n, 'for(int i=0;i<%d;i++) %%s[i]=(int8_t)gsgn(8);' % n, 'gL 8 %d' % n)
    if t[0] == 'L':      # signed lanes: L:w:n
        w, n = int(t[1]), int(t[2])
        ct = {8: 'int8_t', 16: 'int16_t', 32: 'int32_t'}[w]
        return (ct + ' %%s[%d];' % n, 'for(int i=0;i<%d;i++) %%s[i]=(%s)gsgn(%d);' % (n, ct, w), 'gL %d %d' % (w, n))
    if t[0] == 'LCNT':   # rshl counts, 4 x s32
        return ('int32_t %s[4];', 'for(int i=0;i<4;i++) %s[i]=(int32_t)gcnt32();', 'gLCNT')
    raise ValueError(k)

# ---- x86 table: (name, [arg kinds], coq expr over a0.., C statements (use a0.. arrays; end with OUTxxx), n_out words/bytes) ----
V256 = '_mm256_loadu_si256((const __m256i*)%s)'
V128 = '_mm_loadu_si128((const __m128i*)%s)'
AVX = [
 ('avx_set1_epi32',   ['S:32'], 'avx_set1_epi32 a0', 'OUT256(_mm256_set1_epi32((int)a0));'),
 ('avx_set1_epi16',   ['S:16'], 'avx_set1_epi16 a0', 'OUT256(_mm256_set1_epi16((short)a0));'),
 ('avx_set1_epi8',    ['S:8'],  'avx_set1_epi8 a0',  'OUT128(_mm_set1_epi8((char)a0));'),
 ('avx_set1_epi64x',  ['S:64'], 'avx_set1_epi64x a0', 'OUT128(_mm_set1_epi64x((long long)a0));'),
 ('avx_loadl_epi64',  ['B:8'],  'avx_loadl_epi64 a0', 'OUT128(_mm_loadl_epi64((const __m128i*)a0));'),
 ('avx_cvtepi8_epi32', ['W:4'], 'avx_cvtepi8_epi32 a0', 'OUT256(_mm256_cvtepi8_epi32(%s));' % (V128 % 'a0')),
 ('avx_mullo_epi32',  ['W:8', 'W:8'], 'avx_mullo_epi32 a0 a1', 'OUT256(_mm256_mullo_epi32(%s,%s));' % (V256 % 'a0', V256 % 'a1')),
 ('avx_add_epi32',    ['W:8', 'W:8'], 'avx_add_epi32 a0 a1', 'OUT256(_mm256_add_epi32(%s,%s));' % (V256 % 'a0', V256 % 'a1')),
 ('avx_sra_epi32',    ['W:8', 'CNT'], 'avx_sra_epi32 a0 a1', 'OUT256(_mm256_sra_epi32(%s,%s));' % (V256 % 'a0', V128 % 'a1')),
 ('avx_packs_epi32_256', ['W:8', 'W:8'], 'avx_packs_epi32_256 a0 a1', 'OUT256(_mm256_packs_epi32(%s,%s));' % (V256 % 'a0', V256 % 'a1')),
 ('avx_packs_epi32_128', ['W:4', 'W:4'], 'avx_packs_epi32_128 a0 a1', 'OUT128(_mm_packs_epi32(%s,%s));' % (V128 % 'a0', V128 % 'a1')),
 ('avx_adds_epi16_256', ['W:8', 'W:8'], 'avx_adds_epi16_256 a0 a1', 'OUT256(_mm256_adds_epi16(%s,%s));' % (V256 % 'a0', V256 % 'a1')),
 ('avx_adds_epi16_128', ['W:4', 'W:4'], 'avx_adds_epi16_128 a0 a1', 'OUT128(_mm_adds_epi16(%s,%s));' % (V128 % 'a0', V128 % 'a1')),
 ('avx_packs_epi16_128', ['W:4', 'W:4'], 'avx_packs_epi16_128 a0 a1', 'OUT128(_mm_packs_epi16(%s,%s));' % (V128 % 'a0', V128 % 'a1')),
 ('avx_cast256_128',  ['W:8'], 'avx_cast256_128 a0', 'OUT128(_mm256_castsi256_si128(%s));' % (V256 % 'a0')),
 ('avx_extracti128_hi', ['W:8'], 'avx_extracti128_hi a0', 'OUT128(_mm256_extracti128_si256(%s, 1));' % (V256 % 'a0')),
 ('avx_shuffle_epi32_216', ['W:4'], 'avx_shuffle_epi32 a0 216', 'OUT128(_mm_shuffle_epi32(%s, _MM_SHUFFLE(3, 1, 2, 0)));' % (V128 % 'a0')),
 ('avx_shuffle_epi32_27', ['W:4'], 'avx_shuffle_epi32 a0 27', 'OUT128(_mm_shuffle_epi32(%s, 27));' % (V128 % 'a0')),
 ('avx_shuffle_epi32_255', ['W:4'], 'avx_shuffle_epi32 a0 255', 'OUT128(_mm_shuffle_epi32(%s, 255));' % (V128 % 'a0')),
 ('avx_max_epi8',     ['W:4', 'W:4'], 'avx_max_epi8 a0 a1', 'OUT128(_mm_max_epi8(%s,%s));' % (V128 % 'a0', V128 % 'a1')),
 ('avx_min_epi8',     ['W:4', 'W:4'], 'avx_min_epi8 a0 a1', 'OUT128(_mm_min_epi8(%s,%s));' % (V128 % 'a0', V128 % 'a1')),
 ('avx_storeu_si128', ['W:4'], 'avx_storeu_si128 a0', 'int8_t m[16]; _mm_storeu_si128((__m128i*)m,%s); OUTB(m,16);' % (V128 % 'a0')),
 ('avx_storel_epi64', ['W:4'], 'avx_storel_epi64 a0', 'int8_t m[8]; _mm_storel_epi64((__m128i*)m,%s); OUTB(m,8);' % (V128 % 'a0')),
 ('avx_storeu_si32',  ['W:4'], 'avx_storeu_si32 a0', 'int8_t m[4]; _mm_storeu_si32(m,%s); OUTB(m,4);' % (V128 % 'a0')),
 ('avx_storeu_si16',  ['W:4'], 'avx_storeu_si16 a0', 'int8_t m[2]; _mm_storeu_si16(m,%s); OUTB(m,2);' % (V128 % 'a0')),
 ('avx_srli_epi64_32', ['W:4'], 'avx_srli_epi64 a0 32', 'OUT128(_mm_srli_epi64(%s, 32));' % (V128 % 'a0')),
 ('avx_srli_epi64_7',  ['W:4'], 'avx_srli_epi64 a0 7',  'OUT128(_mm_srli_epi64(%s, 7));' % (V128 % 'a0')),
 ('avx_srli_epi64_64', ['W:4'], 'avx_srli_epi64 a0 64', 'OUT128(_mm_srli_epi64(%s, 64));' % (V128 % 'a0')),
 ('avx_srli_epi32_16', ['W:4'], 'avx_srli_epi32 a0 16', 'OUT128(_mm_srli_epi32(%s, 16));' % (V128 % 'a0')),
 ('avx_srli_epi32_31', ['W:4'], 'avx_srli_epi32 a0 31', 'OUT128(_mm_srli_epi32(%s, 31));' % (V128 % 'a0')),
 ('avx_srli_epi32_32', ['W:4'], 'avx_srli_epi32 a0 32', 'OUT128(_mm_srli_epi32(%s, 32));' % (V128 % 'a0')),
 ('avx_extract_epi8_0', ['W:4'], '[avx_extract_epi8 a0 0]', 'OUT1((int64_t)_mm_extract_epi8(%s, 0));' % (V128 % 'a0')),
 ('avx_extract_epi8_5', ['W:4'], '[avx_extract_epi8 a0 5]', 'OUT1((int64_t)_mm_extract_epi8(%s, 5));' % (V128 % 'a0')),
]

NEON = [
 ('neon_dup_n_s8_8',  ['S:8'],  'neon_dup_n_s8_8 a0',  'int8_t o[8]; vst1_s8(o, vdup_n_s8(a0)); OUTN(o,8);'),
 ('neon_dup_n_s8_16', ['S:8'],  'neon_dup_n_s8_16 a0', 'int8_t o[16]; vst1q_s8(o, vdupq_n_s8(a0)); OUTN(o,16);'),
 ('neon_dup_n_s16_8', ['S:16'], 'neon_dup_n_s16_8 a0', 'int16_t o[8]; vst1q_s16(o, vdupq_n_s16(a0)); OUTN(o,8);'),
 ('neon_dup_n_s32_4', ['S:32'], 'neon_dup_n_s32_4 a0', 'int32_t o[4]; vst1q_s32(o, vdupq_n_s32(a0)); OUTN(o,4);'),
 ('neon_ld1_s8',      ['B:8'],  'neon_ld1_s8 a0',     'int8_t o[8]; vst1_s8(o, vld1_s8(a0)); OUTN(o,8);'),
 ('neon_subl_s8',     ['L:8:8', 'L:8:8'], 'neon_subl_s8 a0 a1', 'int16_t o[8]; vst1q_s16(o, vsubl_s8(vld1_s8(a0), vld1_s8(a1))); OUTN(o,8);'),
 ('neon_get_low_s16', ['L:16:8'], 'neon_get_low 4 a0', 'int16_t o[4]; vst1_s16(o, vget_low_s16(vld1q_s16(a0))); OUTN(o,4);'),
 ('neon_get_high_s16', ['L:16:8'], 'neon_get_high 4 a0', 'int16_t o[4]; vst1_s16(o, vget_high_s16(vld1q_s16(a0))); OUTN(o,4);'),
 ('neon_movl_s16',    ['L:16:4'], 'neon_movl_s16 a0', 'int32_t o[4]; vst1q_s32(o, vmovl_s16(vld1_s16(a0))); OUTN(o,4);'),
 ('neon_mulq_s32',    ['L:32:4', 'L:32:4'], 'neon_mulq_s32 a0 a1', 'int32_t o[4]; vst1q_s32(o, vmulq_s32(vld1q_s32(a0), vld1q_s32(a1))); OUTN(o,4);'),
 ('neon_mlaq_s32',    ['L:32:4', 'L:32:4', 'L:32:4'], 'neon_mlaq_s32 a0 a1 a2', 'int32_t o[4]; vst1q_s32(o, vmlaq_s32(vld1q_s32(a0), vld1q_s32(a1), vld1q_s32(a2))); OUTN(o,4);'),
 ('neon_rshlq_s32',   ['L:32:4', 'LCNT'], 'neon_rshlq_s32 a0 a1', 'int32_t o[4]; vst1q_s32(o, vrshlq_s32(vld1q_s32(a0), vld1q_s32(a1))); OUTN(o,4);'),
 ('neon_qmovn_s32',   ['L:32:4'], 'neon_qmovn_s32 a0', 'int16_t o[4]; vst1_s16(o, vqmovn_s32(vld1q_s32(a0))); OUTN(o,4);'),
 ('neon_qmovn_s16',   ['L:16:8'], 'neon_qmovn_s16 a0', 'int8_t o[8]; vst1_s8(o, vqmovn_s16(vld1q_s16(a0))); OUTN(o,8);'),
 ('neon_combine_s16', ['L:16:4', 'L:16:4'], 'neon_combine a0 a1', 'int16_t o[8]; vst1q_s16(o, vcombine_s16(vld1_s16(a0), vld1_s16(a1))); OUTN(o,8);'),
 ('neon_combine_s8',  ['L:8:8', 'L:8:8'], 'neon_combine a0 a1', 'int8_t o[16]; vst1q_s8(o, vcombine_s8(vld1_s8(a0), vld1_s8(a1))); OUTN(o,16);'),
 ('neon_qaddq_s16',   ['L:16:8', 'L:16:8'], 'neon_qaddq_s16 a0 a1', 'int16_t o[8]; vst1q_s16(o, vqaddq_s16(vld1q_s16(a0), vld1q_s16(a1))); OUTN(o,8);'),
 ('neon_maxq_s8',     ['L:8:16', 'L:8:16'], 'neon_max_s8 a0 a1', 'int8_t o[16]; vst1q_s8(o, vmaxq_s8(vld1q_s8(a0), vld1q_s8(a1))); OUTN(o,16);'),
 ('neon_minq_s8',     ['L:8:16', 'L:8:16'], 'neon_min_s8 a0 a1', 'int8_t o[16]; vst1q_s8(o, vminq_s8(vld1q_s8(a0), vld1q_s8(a1))); OUTN(o,16);'),
 ('neon_max_s8',      ['L:8:8', 'L:8:8'], 'neon_max_s8 a0 a1', 'int8_t o[8]; vst1_s8(o, vmax_s8(vld1_s8(a0), vld1_s8(a1))); OUTN(o,8);'),
 ('neon_min_s8',      ['L:8:8', 'L:8:8'], 'neon_min_s8 a0 a1', 'int8_t o[8]; vst1_s8(o, vmin_s8(vld1_s8(a0), vld1_s8(a1))); OUTN(o,8);'),
 ('neon_get_low_s8',  ['L:8:16'], 'neon_get_low 8 a0', 'int8_t o[8]; vst1_s8(o, vget_low_s8(vld1q_s8(a0))); OUTN(o,8);'),
 ('neon_st1q_s8',     ['L:8:16'], 'neon_st1_s8 a0', 'int8_t o[16]; vst1q_s8(o, vld1q_s8(a0)); OUTN(o,16);'),
 ('neon_st1_s8',      ['L:8:8'], 'neon_st1_s8 a0', 'int8_t o[8]; vst1_s8(o, vld1_s8(a0)); OUTN(o,8);'),
 ('neon_reinterpret_u32_s8', ['L:8:8'], 'neon_reinterpret_u32_s8 a0', 'uint32_t o[2]; vst1_u32(o, vreinterpret_u32_s8(vld1_s8(a0))); OUTU(o,2);'),
 ('neon_reinterpret_u16_s8', ['L:8:8'], 'neon_reinterpret_u16_s8 a0', 'uint16_t o[4]; vst1_u16(o, vreinterpret_u16_s8(vld1_s8(a0))); OUTU(o,4);'),
 ('neon_st1_lane_u32', ['L:8:8'], 'neon_st1_lane_u32 (neon_reinterpret_u32_s8 a0) 0%nat', 'int8_t o[4]; vst1_lane_u32((void*) o, vreinterpret_u32_s8(vld1_s8(a0)), 0); OUTN(o,4);'),
 ('neon_st1_lane_u16', ['L:8:8'], 'neon_st1_lane_u16 (neon_reinterpret_u16_s8 a0) 0%nat', 'int8_t o[2]; vst1_lane_u16((void*) o, vreinterpret_u16_s8(vld1_s8(a0)), 0); OUTN(o,2);'),
 ('neon_st1_lane_s8', ['L:8:8'], 'neon_st1_lane_s8 a0 0%nat', 'int8_t o[1]; vst1_lane_s8(o, vld1_s8(a0), 0); OUTN(o,1);'),
 ('neon_ext_s8_4',    ['L:8:8', 'L:8:8'], 'neon_ext_s8 a0 a1 4%nat', 'int8_t o[8]; vst1_s8(o, vext_s8(vld1_s8(a0), vld1_s8(a1), 4)); OUTN(o,8);'),
 ('neon_ext_s8_2',    ['L:8:8', 'L:8:8'], 'neon_ext_s8 a0 a1 2%nat', 'int8_t o[8]; vst1_s8(o, vext_s8(vld1_s8(a0), vld1_s8(a1), 2)); OUTN(o,8);'),
 ('neon_ext_s8_1',    ['L:8:8', 'L:8:8'], 'neon_ext_s8 a0 a1 1%nat', 'int8_t o[8]; vst1_s8(o, vext_s8(vld1_s8(a0), vld1_s8(a1), 1)); OUTN(o,8);'),
 ('neon_ext_s8_7',    ['L:8:8', 'L:8:8'], 'neon_ext_s8 a0 a1 7%nat', 'int8_t o[8]; vst1_s8(o, vext_s8(vld1_s8(a0), vld1_s8(a1), 7)); OUTN(o,8);'),
 # same-variable form used by the kernel: vext(v, v, n)
 ('neon_ext_s8_vv4',  ['L:8:8'], 'neon_ext_s8 a0 a0 4%nat', 'int8_t o[8]; int8x8_t v = vld1_s8(a0); vst1_s8(o, vext_s8(v, v, 4)); OUTN(o,8);'),
 ('neon_ext_s8_vv2',  ['L:8:8'], 'neon_ext_s8 a0 a0 2%nat', 'int8_t o[8]; int8x8_t v = vld1_s8(a0); vst1_s8(o, vext_s8(v, v, 2)); OUTN(o,8);'),
]

C_COMMON = r'''#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
%s
static uint64_t st;
static uint64_t nxt(void){ st ^= st<<13; st ^= st>>7; st ^= st<<17; return st; }
static const uint64_t SP[20] = {0,1,2,3,0x7f,0x80,0xff,0x7fff,0x8000,0xffff,0x7fffffff,0x80000000ULL,0xffffffffULL,0xfffffffeULL,0xff80,0x00ff00ff,0x80008000ULL,0x7f7f7f7f,0x80808080ULL,0xffffff80ULL};
static uint64_t gbits32(void){ uint64_t r = nxt(); uint64_t v = ((r&3)==0) ? SP[(r>>8)%%20] : (r>>16); return v & 0xffffffffULL; }
static uint64_t gbits(int w){
  if (w == 64) { uint64_t hi = gbits32(); uint64_t lo = gbits32(); return (hi<<32)|lo; }
  return gbits32() & ((1ULL<<w)-1);
}
static int64_t gsgn(int w){ uint64_t v = gbits(w); if (w == 64) return (int64_t)v; return (int64_t)((v ^ (1ULL<<(w-1))) - (1ULL<<(w-1))); }
static void gcnt(uint32_t* a){
  uint64_t r = nxt();
  a[0] = ((r&7) < 6) ? (uint32_t)((r>>8)%%48) : (uint32_t)gbits32();
  a[1] = (((r>>3)&7) == 0) ? (uint32_t)gbits32() : 0;
  a[2] = (uint32_t)gbits32(); a[3] = (uint32_t)gbits32();
}
static int32_t gcnt32(void){
  uint64_t r = nxt();
  if ((r&3) != 0) { uint32_t lo = (uint32_t)((int64_t)((r>>8)%%80) - 40) & 0xff; uint32_t up = (uint32_t)((r>>16) %% (1u<<24)); return (int32_t)((up<<8)|lo); }
  return (int32_t)gbits32();
}
static uint64_t H;
static void hx(int64_t x){ H ^= (uint64_t)x; H *= 0x100000001b3ULL; }
#define OUTB(m,n) do { for(int i_=0;i_<(n);i_++) hx((int64_t)(m)[i_]); } while(0)
#define OUTN(m,n) OUTB(m,n)
#define OUTU(m,n) do { for(int i_=0;i_<(n);i_++) hx((int64_t)(uint64_t)(m)[i_]); } while(0)
#define OUT1(x) hx(x)
'''
C_AVX_EXTRA = r'''#define OUT256(v) do { uint32_t t_[8]; _mm256_storeu_si256((__m256i*)t_, (v)); for(int i_=0;i_<8;i_++) hx((int64_t)t_[i_]); } while(0)
#define OUT128(v) do { uint32_t t_[4]; _mm_storeu_si128((__m128i*)t_, (v)); for(int i_=0;i_<4;i_++) hx((int64_t)t_[i_]); } while(0)
'''

def seed_of(i):
    return ((88172645463325252 + (i + 1) * 0x9E3779B97F4A7C15) & MASK) or 1

def gen_c(table, hdr, extra, n):
    out = [C_COMMON % hdr, extra, 'int main(int argc, char** argv){ long N = argc > 1 ? atol(argv[1]) : %d;' % n]
    for i, (name, kinds, coq, ccode) in enumerate(table):
        out.append('  { st = %sULL; H = 0xcbf29ce484222325ULL;' % seed_of(i))
        out.append('    for (long c = 0; c < N; c++) {')
        for j, k in enumerate(kinds):
            decl, gen, _ = kind_info(k)
            out.append('      ' + decl % ('a%d' % j) + ' ' + gen % ('a%d' % j))
        out.append('      { ' + ccode + ' }')
        out.append('    }')
        out.append('    printf("%s %%llu\\n", (unsigned long long)H); }' % name)
    out.append('  return 0; }')
    return '\n'.join(out) + '\n'

COQ_HEAD = r'''Require Import ZArith List.
Require Import LaneBase.
Require Import %s.
Import ListNotations.
Open Scope Z_scope.

Definition xs (s : Z) : Z :=
  let s1 := Z.lxor s ((Z.shiftl s 13) mod 2^64) in
  let s2 := Z.lxor s1 (Z.shiftr s1 7) in
  Z.lxor s2 ((Z.shiftl s2 17) mod 2^64).
Definition specials : list Z := [0;1;2;3;127;128;255;32767;32768;65535;2147483647;2147483648;4294967295;4294967294;
  65408;16711935;2147516416;2139062143;2155905152;4294967168].
Definition gbits32 (s : Z) : Z * Z :=
  let r := xs s in
  ((if (r mod 4 =? 0) then nth (Z.to_nat ((r / 2^8) mod 20)) specials 0 else (r / 2^16)) mod 2^32, r).
Definition gbits (w : Z) (s : Z) : Z * Z :=
  if Z.eqb w 64 then
    let '(hi, s1) := gbits32 s in let '(lo, s2) := gbits32 s1 in (hi * 2^32 + lo, s2)
  else let '(v, s1) := gbits32 s in (v mod 2^w, s1).
Definition gsgn (w : Z) (s : Z) : Z * Z := let '(v, s1) := gbits w s in (swrap w v, s1).
Fixpoint gW_aux (n : nat) (s : Z) : list Z * Z :=
  match n with O => ([], s) | S m => let '(v, s1) := gbits 32 s in let '(l, s2) := gW_aux m s1 in (v :: l, s2) end.
Definition gW (n : nat) (s : Z) : list Z * Z := gW_aux n s.
Fixpoint gL_aux (w : Z) (n : nat) (s : Z) : list Z * Z :=
  match n with O => ([], s) | S m => let '(v, s1) := gsgn w s in let '(l, s2) := gL_aux w m s1 in (v :: l, s2) end.
Definition gL (w : Z) (n : nat) (s : Z) : list Z * Z := gL_aux w n s.
Definition gS (w : Z) (s : Z) : Z * Z := gsgn w s.
Definition gCNT (s : Z) : list Z * Z :=
  let r := xs s in
  let w0 := if (r mod 8) <? 6 then (r / 2^8) mod 48 else fst (gbits32 r) in
  let s1 := if (r mod 8) <? 6 then r else snd (gbits32 r) in
  let '(w1, s2) := if ((r / 2^3) mod 8 =? 0) then gbits32 s1 else (0, s1) in
  let '(w2, s3) := gbits32 s2 in let '(w3, s4) := gbits32 s3 in ([w0; w1; w2; w3], s4).
Definition gcnt32 (s : Z) : Z * Z :=
  let r := xs s in
  if (r mod 4 =? 0) then let '(v, s1) := gbits32 r in (swrap 32 v, s1)
  else let lo := ((r / 2^8) mod 80 - 40) mod 256 in let up := (r / 2^16) mod 2^24 in (swrap 32 (up * 256 + lo), r).
Fixpoint gLCNT_aux (n : nat) (s : Z) : list Z * Z :=
  match n with O => ([], s) | S m => let '(v, s1) := gcnt32 s in let '(l, s2) := gLCNT_aux m s1 in (v :: l, s2) end.
Definition gLCNT (s : Z) : list Z * Z := gLCNT_aux 4 s.

Definition hstep (h x : Z) : Z := (Z.lxor h (x mod 2^64) * 1099511628211) mod 2^64.
Definition hlist (h : Z) (l : list Z) : Z := fold_left hstep l h.

Fixpoint loop (n : nat) (f : Z -> list Z * Z) (s h : Z) : Z :=
  match n with O => h | S m => let '(o, s1) := f s in loop m f s1 (hlist h o) end.
Definition h0 : Z := 14695981039346656037.
'''

def gen_coq_one(i, entry, lib, n):
    name, kinds, coq, ccode = entry
    body = []
    for j, k in enumerate(kinds):
        body.append("  let '(a%d, s) := %s s in" % (j, kind_info(k)[2]))
    body.append('  (%s, s).' % coq)
    return (COQ_HEAD % lib + 'Definition case_%s (s : Z) : list Z * Z :=\n' % name + '\n'.join(body) + '\n' +
            'Definition res := loop %d%%nat case_%s %d h0.\nCompute res.\n' % (n, name, seed_of(i)))

def main():
    od, n = sys.argv[1], int(sys.argv[2])
    os.makedirs(od, exist_ok=True)
    open(od + '/hw_avx.c', 'w').write(gen_c(AVX, '#include <immintrin.h>', C_AVX_EXTRA, n))
    open(od + '/hw_neon.c', 'w').write(gen_c(NEON, '#include <arm_neon.h>', '', n))
    for tab, lib, tag in ((AVX, 'AvxLists', 'avx'), (NEON, 'NeonLists', 'neon')):
        for i, entry in enumerate(tab):
            open(od + '/D_%s.v' % entry[0], 'w').write(gen_coq_one(i, entry, lib, n))
    json.dump({'avx': [t[0] for t in AVX], 'neon': [t[0] for t in NEON], 'N': n}, open(od + '/funcs.json', 'w'))

if __name__ == '__main__':
    main()
