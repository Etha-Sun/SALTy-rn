#!/usr/bin/env python3
"""Generate lib/x86/X86Lib.v (vector-level definitions, relations, memory functions, length lemmas),
lib/x86/x86_contracts.h (typedefs + Extern Coq + one contract per intrinsic) and lib/x86/ops.json."""
import json, os, sys, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ops import OPS, W, IMM_MAX, UNDEF

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, 'lib/x86')
CT = {'m256': '__m256', 'm256i': '__m256i', 'm128': '__m128', 'm128i': '__m128i', 'm256d': '__m256d', 'm128d': '__m128d'}
SC = {'int': 'int', 'char': 'char', 'short': 'short', 'll': 'long long', 'float': 'float'}


def cn(c):          # Coq name of an intrinsic
    return 'x86' + c


def coq_params(o):
    ps, n = [], 0
    for p in o['params']:
        if p in W:
            ps.append(('X%d' % n, 'list Z')); n += 1
        elif p == 'imm':
            ps.append(('I', 'Z'))
        elif p == 'float':
            ps.append(('I', 'fp32'))
        else:
            ps.append(('I', 'Z'))
    return ps


def coq_ret(o):
    return 'list Z' if o['ret'] in W else 'Z'


# ------------------------------------------------------------------ memory intrinsics (hand-described)
MEM = []   # dict(cname, sig, with, require, ensure, variant, coq=[(name, type)])


def mem(cname, sig, wth, req, ens, variant='', coq=()):
    MEM.append(dict(cname=cname, sig=sig, wth=wth, req=req, ens=ens, variant=variant, coq=list(coq)))


def loadf(cname, outT, n, align=0):
    a = (' && a0 %% %d == 0' % align) if align else ''
    mem(cname, 'void qcpo_%s(%s *qcp_r, const float *a0)' % (cname, outT),
        '(b : Z) (i : Z) (n : Z) (L : list fp32)',
        'a0 == pointer_offset(b, i, float) && 0 <= i && i + %d <= n%s && FloatArray::full(b, n, L) * UIntArray::undef_full(qcp_r->s, %d)' % (n, a, n),
        'FloatArray::full(b, n, L) * UIntArray::full(qcp_r@pre->s, %d, x86_loadu_ps%d(L, i))' % (n, n),
        coq=[('x86_loadu_ps%d' % n, 'list fp32 -> Z -> list Z')])


loadf('_mm256_loadu_ps', '__m256', 8)
loadf('_mm256_load_ps', '__m256', 8, 32)
loadf('_mm_loadu_ps', '__m128', 4)
mem('_mm256_maskload_ps', 'void qcpo__mm256_maskload_ps(__m256 *qcp_r, const float *a0, const __m256i *a1)',
    '(b : Z) (i : Z) (n : Z) (L : list fp32) (M : list Z)',
    'a0 == pointer_offset(b, i, float) && 0 <= i && x86_maskload_ok(M, i, n) && FloatArray::full(b, n, L) * UIntArray::full(a1->s, 8, M) * UIntArray::undef_full(qcp_r->s, 8)',
    'FloatArray::full(b, n, L) * UIntArray::full(a1@pre->s, 8, M) * UIntArray::full(qcp_r@pre->s, 8, x86_mm256_maskload_ps(M, L, i))',
    coq=[('x86_mm256_maskload_ps', 'list Z -> list fp32 -> Z -> list Z'), ('x86_maskload_ok', 'list Z -> Z -> Z -> Prop')])
mem('_mm_loadl_pi', 'void qcpo__mm_loadl_pi(__m128 *qcp_r, const __m128 *a0, const __m64 *a1)',
    '(X : list Z) (b : Z) (i : Z) (n : Z) (L : list fp32)',
    'a1 == pointer_offset(b, i, float) && 0 <= i && i + 2 <= n && FloatArray::full(b, n, L) * UIntArray::full(a0->s, 4, X) * UIntArray::undef_full(qcp_r->s, 4)',
    'FloatArray::full(b, n, L) * UIntArray::full(a0@pre->s, 4, X) * UIntArray::full(qcp_r@pre->s, 4, x86_mm_loadl_pi(X, L, i))',
    coq=[('x86_mm_loadl_pi', 'list Z -> list fp32 -> Z -> list Z')])


def storef(cname, inT, n, ptrT):
    mem(cname, 'void qcpo_%s(%s *a0, const %s *a1)' % (cname, ptrT, inT),
        '(m : Z) (V : list Z)',
        '%d <= m && FloatArray::undef_full(a0, m) * UIntArray::full(a1->s, %d, V)' % (n, 4 if inT == '__m128' else 8),
        'FloatArray::full(a0@pre, %d, x86_store_ps(V, %d)) * FloatArray::undef_full(a0@pre + %d * sizeof(float), m - %d) * UIntArray::full(a1@pre->s, %d, V)' % (n, n, n, n, 4 if inT == '__m128' else 8),
        coq=[('x86_store_ps', 'list Z -> Z -> list fp32')])


storef('_mm256_storeu_ps', '__m256', 8, 'float')
storef('_mm_storeu_ps', '__m128', 4, 'float')
storef('_mm_storel_pi', '__m128', 2, '__m64')
storef('_mm_store_ss', '__m128', 1, 'float')

# integer loads over bytes (variants CHAR / UCHAR) and the int32-table variant of loadu_si256
BYTE_LOAD = [('_mm256_loadu_si256', '__m256i', 'const __m256i_u *a0', 32, 8, 'x86_mm256_loadu_si256_b'),
             ('_mm_loadu_si128', '__m128i', 'const __m128i_u *a0', 16, 4, 'x86_mm_loadu_si128_b'),
             ('_mm_load_si128', '__m128i', 'const __m128i *a0', 16, 4, 'x86_mm_loadu_si128_b'),
             ('_mm_loadl_epi64', '__m128i', 'const __m128i_u *a0', 8, 4, 'x86_mm_loadl_epi64_b'),
             ('_mm_loadu_si64', '__m128i', 'const void *a0', 8, 4, 'x86_mm_loadl_epi64_b')]
for cname, outT, ptr, nb, lanes, fn in BYTE_LOAD:
    for var, arr in (('CHAR', 'CharArray'), ('UCHAR', 'UCharArray')):
        al = ' && a0 %% %d == 0' % 16 if cname == '_mm_load_si128' else ''
        mem(cname, 'void qcpo_%s(%s *qcp_r, %s)' % (cname, outT, ptr), '(b : Z) (i : Z) (n : Z) (T : list Z)',
            'a0 == pointer_offset(b, i, %s) && 0 <= i && i + %d <= n%s && %s::full(b, n, T) * UIntArray::undef_full(qcp_r->s, %d)' %
            ('char' if var == 'CHAR' else 'unsigned char', nb, al, arr, lanes),
            '%s::full(b, n, T) * UIntArray::full(qcp_r@pre->s, %d, %s(T, i))' % (arr, lanes, fn),
            variant='BYTES_' + var, coq=[(fn, 'list Z -> Z -> list Z')])
mem('_mm256_loadu_si256', 'void qcpo__mm256_loadu_si256(__m256i *qcp_r, const __m256i_u *a0)', '(b : Z) (i : Z) (n : Z) (T : list Z)',
    'a0 == pointer_offset(b, i, int) && 0 <= i && i + 8 <= n && IntArray::full(b, n, T) * UIntArray::undef_full(qcp_r->s, 8)',
    'IntArray::full(b, n, T) * UIntArray::full(qcp_r@pre->s, 8, x86_mm256_loadu_si256_i32(T, i))',
    variant='LOADU_SI256_I32', coq=[('x86_mm256_loadu_si256_i32', 'list Z -> Z -> list Z')])
BYTE_STORE = [('_mm256_storeu_si256', '__m256i', '__m256i_u *a0', 32, 8), ('_mm_storeu_si128', '__m128i', '__m128i_u *a0', 16, 4),
              ('_mm_storel_epi64', '__m128i', '__m128i_u *a0', 8, 4), ('_mm_storeu_si64', '__m128i', 'void *a0', 8, 4),
              ('_mm_storeu_si32', '__m128i', 'void *a0', 4, 4), ('_mm_storeu_si16', '__m128i', 'void *a0', 2, 4)]
for cname, inT, ptr, nb, lanes in BYTE_STORE:
    for var, arr, fn, ety in (('CHAR', 'CharArray', 'x86_store_bytes_s', 'char'), ('UCHAR', 'UCharArray', 'x86_store_bytes_u', 'unsigned char')):
        mem(cname, 'void qcpo_%s(%s, const %s *a1)' % (cname, ptr, inT), '(m : Z) (V : list Z)',
            '%d <= m && %s::undef_full(a0, m) * UIntArray::full(a1->s, %d, V)' % (nb, arr, lanes),
            '%s::full(a0@pre, %d, %s(V, %d)) * %s::undef_full(pointer_offset(a0@pre, %d, %s), m - %d) * UIntArray::full(a1@pre->s, %d, V)' %
            (arr, nb, fn, nb, arr, nb, ety, nb, lanes),
            variant='BYTES_' + var, coq=[(fn, 'list Z -> Z -> list Z')])

# ---------------------------------------------------------------- v1.7.0 memory additions (appended; old entries unchanged)
# w38: aligned 128-bit float load
loadf('_mm_load_ps', '__m128', 4, 16)
# w36: pd stores over bytes (variants CHAR / UCHAR, same named functions as the integer byte stores)
for cname, inT, ptr, nb, lanes in (('_mm256_storeu_pd', '__m256d', 'double *a0', 32, 8), ('_mm_storeu_pd', '__m128d', 'double *a0', 16, 4),
                                   ('_mm_storel_pd', '__m128d', 'double *a0', 8, 4)):
    for var, arr, fn, ety in (('CHAR', 'CharArray', 'x86_store_bytes_s', 'char'), ('UCHAR', 'UCharArray', 'x86_store_bytes_u', 'unsigned char')):
        mem(cname, 'void qcpo_%s(%s, const %s *a1)' % (cname, ptr, inT), '(m : Z) (V : list Z)',
            '%d <= m && %s::undef_full(a0, m) * UIntArray::full(a1->s, %d, V)' % (nb, arr, lanes),
            '%s::full(a0@pre, %d, %s(V, %d)) * %s::undef_full(pointer_offset(a0@pre, %d, %s), m - %d) * UIntArray::full(a1@pre->s, %d, V)' %
            (arr, nb, fn, nb, arr, nb, ety, nb, lanes),
            variant='BYTES_' + var, coq=[(fn, 'list Z -> Z -> list Z')])
# w36: masked 64-bit load over bytes; only the selected 64-bit lanes (top bit of the 64-bit mask lane) are read
for var, arr, ety in (('CHAR', 'CharArray', 'char'), ('UCHAR', 'UCharArray', 'unsigned char')):
    mem('_mm256_maskload_pd', 'void qcpo__mm256_maskload_pd(__m256d *qcp_r, const double *a0, const __m256i *a1)',
        '(b : Z) (i : Z) (n : Z) (T : list Z) (M : list Z)',
        'a0 == pointer_offset(b, i, %s) && 0 <= i && x86_maskload_pd_ok(M, i, n) && %s::full(b, n, T) * UIntArray::full(a1->s, 8, M) * UIntArray::undef_full(qcp_r->s, 8)' % (ety, arr),
        '%s::full(b, n, T) * UIntArray::full(a1@pre->s, 8, M) * UIntArray::full(qcp_r@pre->s, 8, x86_mm256_maskload_pd_b(M, T, i))' % arr,
        variant='BYTES_' + var, coq=[('x86_mm256_maskload_pd_b', 'list Z -> list Z -> Z -> list Z'), ('x86_maskload_pd_ok', 'list Z -> Z -> Z -> Prop')])
# w33: 32-bit-word view of the 128-bit stores (flag VEKTO_X86_STORE_WORDS replaces the byte variants of exactly these two contracts)
for cname, nw in (('_mm_storeu_si128', 4), ('_mm_storel_epi64', 2)):
    mem(cname, 'void qcpo_%s(__m128i_u *a0, const __m128i *a1)' % cname, '(m : Z) (V : list Z)',
        '%d <= m && UIntArray::undef_full(a0, m) * UIntArray::full(a1->s, 4, V)' % nw,
        'UIntArray::full(a0@pre, %d, x86_store_words(V, %d)) * UIntArray::undef_full(pointer_offset(a0@pre, %d, unsigned int), m - %d) * UIntArray::full(a1@pre->s, 4, V)' % (nw, nw, nw, nw),
        variant='STORE_WORDS', coq=[('x86_store_words', 'list Z -> Z -> list Z')])
# v1.7.2 (w37 L1): uint32_t-table view of _mm256_loadu_si256 (UIntArray), flag VEKTO_X86_LOADU_SI256_U32 (exclusive like the I32 flag) and the
# named spec `u32` of x86_named_contracts.h (coexists with the byte view in one unit, selected per call site)
mem('_mm256_loadu_si256', 'void qcpo__mm256_loadu_si256(__m256i *qcp_r, const __m256i_u *a0)', '(b : Z) (i : Z) (n : Z) (T : list Z)',
    'a0 == pointer_offset(b, i, unsigned int) && 0 <= i && i + 8 <= n && UIntArray::full(b, n, T) * UIntArray::undef_full(qcp_r->s, 8)',
    'UIntArray::full(b, n, T) * UIntArray::full(qcp_r@pre->s, 8, x86_mm256_loadu_si256_u32(T, i))',
    variant='LOADU_SI256_U32', coq=[('x86_mm256_loadu_si256_u32', 'list Z -> Z -> list Z')])
# v1.7.3 (w36 L3): int64_t-table view of _mm256_loadu_si256 (Int64Array, 4 cells = 4 lanes), flag VEKTO_X86_LOADU_SI256_I64 (exclusive with the byte, I32 and U32 views)
mem('_mm256_loadu_si256', 'void qcpo__mm256_loadu_si256(__m256i *qcp_r, const __m256i_u *a0)', '(b : Z) (i : Z) (n : Z) (T : list Z)',
    'a0 == pointer_offset(b, i, long long) && 0 <= i && i + 4 <= n && Int64Array::full(b, n, T) * UIntArray::undef_full(qcp_r->s, 8)',
    'Int64Array::full(b, n, T) * UIntArray::full(qcp_r@pre->s, 8, x86_mm256_loadu_si256_i64(T, i))',
    variant='LOADU_SI256_I64', coq=[('x86_mm256_loadu_si256_i64', 'list Z -> Z -> list Z')])
# w35: partially initialised 16-byte windows (flag VEKTO_X86_MIXED_FULL replaces the full-form byte variants of exactly these two loads);
# Some byte positions are exact, None positions are arbitrary (same convention as the NEON library v1.5 mixed_full loads)
for cname, ptr, al in (('_mm_loadu_si128', 'const __m128i_u *a0', ''), ('_mm_load_si128', 'const __m128i *a0', ' && a0 % 16 == 0')):
    for var, arr, ety in (('CHAR', 'CharArray', 'char'), ('UCHAR', 'UCharArray', 'unsigned char')):
        mem(cname, 'void qcpo_%s(__m128i *qcp_r, %s)' % (cname, ptr), '(b : Z) (i : Z) (n : Z) (S : list (option Z))',
            'a0 == pointer_offset(b, i, %s) && 0 <= i && i + 16 <= n%s && %s::mixed_full(b, n, S) * UIntArray::undef_full(qcp_r->s, 4)' % (ety, al, arr),
            'exists R, x86_mm_loadu_si128_mix_rel(i, S, R) && %s::mixed_full(b, n, S) * UIntArray::full(qcp_r@pre->s, 4, R)' % arr,
            variant='MIXED_' + var, coq=[('x86_mm_loadu_si128_mix_rel', 'Z -> list (option Z) -> list Z -> Prop')])

MEM_COQ_DEFS = '''
(* view lemma support: a list of 64-bit lanes (UInt64Array form of W06) as 32-bit lanes, little endian *)
Definition split64 (l : list Z) : list Z := flat_map (fun w => [w mod M32; (w / M32) mod M32]) l.
(* ---------------- memory <-> register ---------------- *)
(* float memory: lane j = bit pattern of the float at element i + j (loadu_ps / load_ps) *)
Definition x86_loadu_ps8 (L : list fp32) (i : Z) : list Z := agen 8 (fun j => bits32 (Znth (i + j) L (of32 0))).
Definition x86_loadu_ps4 (L : list fp32) (i : Z) : list Z := agen 4 (fun j => bits32 (Znth (i + j) L (of32 0))).
(* maskload: a lane is read only when the sign bit of its mask lane is set, otherwise it is +0 (and memory is not touched) *)
Definition x86_maskload_ok (M : list Z) (i n : Z) : Prop :=
  forall j, 0 <= j < 8 -> Z.testbit (Znth j M 0) 31 = true -> 0 <= i + j < n.
Definition x86_mm256_maskload_ps (M : list Z) (L : list fp32) (i : Z) : list Z :=
  agen 8 (fun j => if Z.testbit (Znth j M 0) 31 then bits32 (Znth (i + j) L (of32 0)) else 0).
Definition x86_mm_loadl_pi (X : list Z) (L : list fp32) (i : Z) : list Z :=
  agen 4 (fun j => if j <? 2 then bits32 (Znth (i + j) L (of32 0)) else Znth j X 0).
(* byte memory (Char or UChar arrays: only the low 8 bits of every cell are used): lane j = little-endian word of 4 bytes *)
Definition x86_word_b (T : list Z) (k : Z) : Z := pk4 (Znth k T 0) (Znth (k + 1) T 0) (Znth (k + 2) T 0) (Znth (k + 3) T 0).
Definition x86_mm256_loadu_si256_b (T : list Z) (i : Z) : list Z := agen 8 (fun j => x86_word_b T (i + 4 * j)).
Definition x86_mm_loadu_si128_b (T : list Z) (i : Z) : list Z := agen 4 (fun j => x86_word_b T (i + 4 * j)).
Definition x86_mm_loadl_epi64_b (T : list Z) (i : Z) : list Z := agen 4 (fun j => if j <? 2 then x86_word_b T (i + 4 * j) else 0).
Definition x86_mm256_loadu_si256_i32 (T : list Z) (i : Z) : list Z := agen 8 (fun j => u32 (Znth (i + j) T 0)).
(* stores *)
Definition x86_store_ps (V : list Z) (n : Z) : list fp32 := agen n (fun j => of32 (Znth j V 0)).
Definition x86_store_bytes_u (V : list Z) (n : Z) : list Z := agen n (fun k => byte (Znth (k / 4) V 0) (k mod 4)).
Definition x86_store_bytes_s (V : list Z) (n : Z) : list Z := agen n (fun k => s8 (byte (Znth (k / 4) V 0) (k mod 4))).
(* ---------------- v1.7.0 additions ---------------- *)
(* vmaskmovpd over bytes: 64-bit lane q is read iff bit 31 of mask word 2q+1 (the top bit of the 64-bit mask lane) is set, otherwise 0 *)
Definition x86_maskload_pd_ok (M : list Z) (i n : Z) : Prop :=
  forall q, 0 <= q < 4 -> Z.testbit (Znth (2 * q + 1) M 0) 31 = true -> 0 <= i + 8 * q /\\ i + 8 * q + 8 <= n.
Definition x86_mm256_maskload_pd_b (M T : list Z) (i : Z) : list Z :=
  agen 8 (fun j => if Z.testbit (Znth (2 * (j / 2) + 1) M 0) 31 then x86_word_b T (i + 8 * (j / 2) + 4 * (j mod 2)) else 0).
(* v1.7.3: int64_t table view of _mm256_loadu_si256: lane j = cell i + j of an Int64Array (two's complement value), little endian: word 2j = low 32 bits,
   word 2j + 1 = high 32 bits (floor division, so negative cells give their two's complement halves) *)
Definition x86_mm256_loadu_si256_i64 (T : list Z) (i : Z) : list Z :=
  agen 8 (fun j => if j mod 2 =? 0 then Znth (i + j / 2) T 0 mod M32 else (Znth (i + j / 2) T 0 / M32) mod M32).
(* v1.7.2: uint32_t table view of _mm256_loadu_si256: lane j = cell i + j of a UIntArray (cells are unsigned 32-bit values) *)
Definition x86_mm256_loadu_si256_u32 (T : list Z) (i : Z) : list Z := agen 8 (fun j => Znth (i + j) T 0).
(* 32-bit word memory view of a register store: cell j = lane j *)
Definition x86_store_words (V : list Z) (n : Z) : list Z := agen n (fun j => Znth j V 0).
(* partially initialised 16-byte window (cells are bytes; Some v: the byte is v mod 256, None: any value): lane j byte t is byte i + 4j + t *)
Definition x86_mixb_ok (S : list (option Z)) (k : Z) (b : Z) : Prop :=
  match Znth k S None with Some v => b = v mod 256 | None => True end.
Definition x86_mm_loadu_si128_mix_rel (i : Z) (S : list (option Z)) (R : list Z) : Prop :=
  Zlength R = 4 /\\ forall j t, 0 <= j < 4 -> 0 <= t < 4 -> 0 <= Znth j R 0 < M32 /\\ x86_mixb_ok S (i + 4 * j + t) (byte (Znth j R 0) t).
'''


def emit_coq():
    out = ['(* X86Lib: vector-level definitions of the Vekto x86 unified contract library (GENERATED by tools/gen_lib.py;',
           '   do not edit).  Lane semantics: X86Base.v.  A register is a list of 8 / 4 lanes (Z in [0, 2^32)). *)',
           'From Coq Require Import ZArith List Lia Bool.', 'From AUXLib Require Import ListLib.',
           'From SimpleC.SL Require Import FloatLib.', 'From X86Lib Require Import X86Base.',
           'Import ListNotations.', 'Local Open Scope Z_scope.', '']
    lemmas = []
    for o in OPS:
        if o['cname'] in UNDEF:
            continue
        n = cn(o['cname'])
        ps = coq_params(o)
        args = ' '.join('(%s : %s)' % p for p in ps)
        out.append('Definition %s %s : %s := %s.' % (n, args, coq_ret(o), o['coq']))
        if o['ret'] in W:
            w = W[o['ret']]
            if o['cls'] == 'ex':
                w = W[o['params'][0]]
            hyp = ''
            lemmas.append('Lemma Zlength_%s %s : Zlength (%s %s) = %d.\nProof. intros. unfold %s%s. repeat (apply Zlength_agen; try lia). Qed.' % (
                n, ' '.join('(%s : %s)' % p for p in ps if True), n, ' '.join(p[0] for p in ps), w, n,
                ', lw1, lw2, lw3' if True else ''))
        if o['cls'] == 'rel':
            regs = [p[0] for p in ps if p[0].startswith('X')]
            w = W[o['ret']]
            okn = {'_add_ps': 'ok_add_ps', '_mul_ps': 'ok_mul_ps', '_fmadd_ps': 'ok_fmadd_ps', '_fmsub_ps': 'ok_fmsub_ps', '_fnmadd_ps': 'ok_fnmadd_ps'}
            ok = [v for k, v in okn.items() if o['cname'].endswith(k)][0]
            out.append('Definition R%s (%s) (R : list Z) : Prop :=\n  Zlength R = %d /\\ forall j, 0 <= j < %d -> %s %s (Znth j R 0).' % (
                o['cname'], ' '.join(r for r in regs) + ' : list Z', w, w, ok, ' '.join('(Znth j %s 0)' % r for r in regs)))
    out.append(MEM_COQ_DEFS)
    out.append('(* ---------------- length lemmas ---------------- *)')
    out.extend(lemmas)
    out.append('''
Lemma Zlength_x86_loadu_ps8 : forall L i, Zlength (x86_loadu_ps8 L i) = 8. Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_loadu_ps4 : forall L i, Zlength (x86_loadu_ps4 L i) = 4. Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_mm256_maskload_ps : forall M L i, Zlength (x86_mm256_maskload_ps M L i) = 8. Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_mm_loadl_pi : forall X L i, Zlength (x86_mm_loadl_pi X L i) = 4. Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_mm256_loadu_si256_b : forall T i, Zlength (x86_mm256_loadu_si256_b T i) = 8. Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_mm_loadu_si128_b : forall T i, Zlength (x86_mm_loadu_si128_b T i) = 4. Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_mm_loadl_epi64_b : forall T i, Zlength (x86_mm_loadl_epi64_b T i) = 4. Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_mm256_loadu_si256_i32 : forall T i, Zlength (x86_mm256_loadu_si256_i32 T i) = 8. Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_store_ps : forall V n, 0 <= n -> Zlength (x86_store_ps V n) = n. Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_store_bytes_u : forall V n, 0 <= n -> Zlength (x86_store_bytes_u V n) = n. Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_store_bytes_s : forall V n, 0 <= n -> Zlength (x86_store_bytes_s V n) = n. Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_mm256_maskload_pd_b : forall M T i, Zlength (x86_mm256_maskload_pd_b M T i) = 8. Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_store_words : forall V n, 0 <= n -> Zlength (x86_store_words V n) = n. Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_mm256_loadu_si256_i64 : forall T i, Zlength (x86_mm256_loadu_si256_i64 T i) = 8. Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_mm256_loadu_si256_u32 : forall T i, Zlength (x86_mm256_loadu_si256_u32 T i) = 8. Proof. intros. apply Zlength_agen; lia. Qed.
''')
    # aliases: loadu_si64 = loadl_epi64 byte function (same Coq function name is used by both contracts)
    out.append(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'x86lib_facts_v170.v')).read())
    open(os.path.join(OUT, 'X86Lib.v'), 'w').write('\n'.join(out) + '\n')


# ------------------------------------------------------------------ header
def reg_ptr(p, i):
    return 'const %s *a%d' % (CT[p], i)


def emit_header():
    coqnames = {}
    for o in OPS:
        if o['cname'] in UNDEF:
            continue
        ps = coq_params(o)
        ty = ' -> '.join([t for _, t in ps] + [coq_ret(o)]) if ps else coq_ret(o)
        coqnames[cn(o['cname'])] = ty
        if o['cls'] == 'rel':
            n = len([p for p in ps if p[0].startswith('X')])
            coqnames['R' + o['cname']] = ' -> '.join(['list Z'] * (n + 1) + ['Prop'])
    for m in MEM:
        for n, t in m['coq']:
            coqnames[n] = t
    h = ['/* Vekto x86 unified intrinsic contract library (GENERATED by tools/gen_lib.py -- do not edit).',
         '   Registers: struct with one unsigned-int array field s (8 lanes for __m256/__m256i, 4 for __m128/__m128i; lane = 32-bit pattern).',
         '   Every contract is functional (result lanes = a named Coq function of X86Lib.v of the operand lanes), except the 7 NaN-relation',
         '   contracts (exists R, R_<intrinsic>(...)) and the 3 undefined-bits contracts.  Bodyless: faithfulness is evidenced by lib/x86/difftest.',
         '   Memory variants: define exactly one of VEKTO_X86_BYTES_CHAR / VEKTO_X86_BYTES_UCHAR for the byte-memory intrinsics, and',
         '   VEKTO_X86_LOADU_SI256_I32 to get the int32-table form of _mm256_loadu_si256 (instead of the byte form).',
         '   Environment: x86-64 little endian, MXCSR RNE / DAZ=0 / FTZ=0, no -ffp-contract fusion of separate mul/add intrinsics. */',
         '#ifndef VEKTO_X86_CONTRACTS_H', '#define VEKTO_X86_CONTRACTS_H',
         '/*@ Import Coq Require Import X86Lib.X86Base */', '/*@ Import Coq Require Import X86Lib.X86Lib */',
         '/*@ Extern Coq (FloatArray::full : Z -> Z -> list fp32 -> Assertion)',
         '               (FloatArray::undef_full : Z -> Z -> Assertion)',
         '               (UIntArray::full : Z -> Z -> list Z -> Assertion)',
         '               (UIntArray::undef_full : Z -> Z -> Assertion)',
         '               (IntArray::full : Z -> Z -> list Z -> Assertion)',
         '               (CharArray::full : Z -> Z -> list Z -> Assertion)',
         '               (Int64Array::full : Z -> Z -> list Z -> Assertion)',
         '               (CharArray::undef_full : Z -> Z -> Assertion)',
         '               (UCharArray::full : Z -> Z -> list Z -> Assertion)',
         '               (UCharArray::undef_full : Z -> Z -> Assertion)',
         '               (CharArray::mixed_full : Z -> Z -> list (option Z) -> Assertion)',
         '               (UCharArray::mixed_full : Z -> Z -> list (option Z) -> Assertion)',
         '               (app : {A} -> list A -> list A -> list A)',
         '               (bits32 : fp32 -> Z)']
    items = sorted(coqnames.items())
    for i, (n, t) in enumerate(items):
        h.append('               (%s : %s)%s' % (n, t, ' */' if i == len(items) - 1 else ''))
    h += ['typedef unsigned long long size_t;', 'typedef unsigned long long uintptr_t;',
          'typedef struct __m256 { unsigned int s[8]; } __m256;', 'typedef struct __m256i { unsigned int s[8]; } __m256i;',
          'typedef struct __m128 { unsigned int s[4]; } __m128;', 'typedef struct __m128i { unsigned int s[4]; } __m128i;',
          'typedef __m256i __m256i_u;', 'typedef __m128i __m128i_u;', 'typedef float __m64;',
          'typedef struct __m256d { unsigned int s[8]; } __m256d;', 'typedef struct __m128d { unsigned int s[4]; } __m128d;', '']
    for c in ('__m128', '__m256', '__m128i', '__m256i', '__m256d', '__m128d'):
        n = 4 if '128' in c else 8
        h.append('void qcp_copy_%s(%s *dst, const %s *src)\n/*@ With (V : list Z)\n    Require UIntArray::undef_full(dst->s, %d) * UIntArray::full(src->s, %d, V)\n'
                 '    Ensure UIntArray::full(src@pre->s, %d, V) * UIntArray::full(dst@pre->s, %d, V) */;' % (c, c, c, n, n, n, n))
    h.append('')
    for o in OPS:
        c = o['cname']
        ps = o['params']
        sig_args, binders, req, ens_in, cargs, regs = [], [], [], [], [], []
        ri = 0
        for i, p in enumerate(ps):
            if p in W:
                sig_args.append('const %s *a%d' % (CT[p], i))
                binders.append('(X%d : list Z)' % ri)
                req.append('UIntArray::full(a%d->s, %d, X%d)' % (i, W[p], ri))
                ens_in.append('UIntArray::full(a%d@pre->s, %d, X%d)' % (i, W[p], ri))
                cargs.append('X%d' % ri); regs.append('X%d' % ri); ri += 1
            elif p == 'imm':
                sig_args.append('int a%d' % i)
                cargs.append('a%d@pre' % i)
                imm_pre = '0 <= a%d && a%d < %d' % (i, i, IMM_MAX.get(c, 256))
            else:
                sig_args.append('%s a%d' % (SC[p], i)); cargs.append('a%d@pre' % i)
        pre = [x for x in req]
        pure = []
        if 'imm' in ps:
            pure.append(imm_pre)
        if c == '_mm256_cmp_ps': pass
        wth = ('With ' + ' '.join(binders) + '\n    ') if binders else ''
        fn = cn(c)
        if o['ret'] in W:
            w = W[o['ret']]
            sig = 'void qcpo_%s(%s *qcp_r%s)' % (c, CT[o['ret']], ''.join(', ' + a for a in sig_args))
            undef = 'UIntArray::undef_full(qcp_r->s, %d)' % w
            if o['cls'] == 'det':
                outv = 'UIntArray::full(qcp_r@pre->s, %d, %s(%s))' % (w, fn, ', '.join(cargs))
                ens = ' * '.join(ens_in + [outv])
                if not binders: wth = ''
            elif o['cls'] == 'rel':
                outv = 'UIntArray::full(qcp_r@pre->s, %d, R)' % w
                ens = 'exists R, R%s(%s, R) && ' % (c, ', '.join(regs)) + ' * '.join(ens_in + [outv])
            else:  # ex
                if c in UNDEF:
                    sig = 'void qcpo_%s(%s *qcp_r)' % (c, CT[o['ret']])
                    ens = 'exists U, Zlength(U) == %d && UIntArray::full(qcp_r@pre->s, %d, U)' % (w, w)
                else:
                    lo = 'app(%s(%s), T)' % (fn, ', '.join(cargs))
                    ens = 'exists T, Zlength(T) == 4 && ' + ' * '.join(ens_in + ['UIntArray::full(qcp_r@pre->s, 8, %s)' % lo])
            body = ' && '.join(pure + [' * '.join(pre + [undef])]) if True else ''
            h.append('%s\n/*@ %sRequire %s\n    Ensure %s */;' % (sig, wth, body, ens))
        else:
            rt = {'int': 'int', 'float': 'float'}[o['ret']]
            sig = '%s qcpo_%s(%s)' % (rt, c, ', '.join(sig_args))
            retv = '__return == %s(%s)' % (fn, ', '.join(cargs)) if o['ret'] == 'int' else 'bits32(__return) == %s(%s)' % (fn, ', '.join(cargs))
            body = ' && '.join(pure + [' * '.join(pre)]) if (pure or pre) else 'emp'
            h.append('%s\n/*@ %sRequire %s\n    Ensure %s && %s */;' % (sig, wth, body, retv, ' * '.join(ens_in)))
    h.append('')
    # memory
    cur = None
    for m in MEM:
        v = m['variant']
        if v.startswith('BYTES_'):
            guard = '#if defined(VEKTO_X86_%s)' % v
        elif v == 'LOADU_SI256_I32':
            guard = '#if defined(VEKTO_X86_LOADU_SI256_I32)'
        elif v == 'LOADU_SI256_U32':
            guard = '#if defined(VEKTO_X86_LOADU_SI256_U32)'
        elif v == 'LOADU_SI256_I64':
            guard = '#if defined(VEKTO_X86_LOADU_SI256_I64)'
        elif v == 'STORE_WORDS':
            guard = '#if defined(VEKTO_X86_STORE_WORDS)'
        elif v.startswith('MIXED_'):
            guard = '#if defined(VEKTO_X86_BYTES_%s) && defined(VEKTO_X86_MIXED_FULL)' % v[6:]
        else:
            guard = None
        txt = '%s\n/*@ With %s\n    Require %s\n    Ensure %s */;' % (m['sig'], m['wth'], m['req'], m['ens'])
        if guard:
            if m['cname'] == '_mm256_loadu_si256' and v == 'LOADU_SI256_I64':
                h.append('#if defined(VEKTO_X86_LOADU_SI256_I64) && (defined(VEKTO_X86_LOADU_SI256_I32) || defined(VEKTO_X86_LOADU_SI256_U32))\n#error "VEKTO_X86_LOADU_SI256_I64 is exclusive with VEKTO_X86_LOADU_SI256_I32 and VEKTO_X86_LOADU_SI256_U32"\n#endif')
            if m['cname'] == '_mm256_loadu_si256' and v == 'LOADU_SI256_U32':
                h.append('#if defined(VEKTO_X86_LOADU_SI256_I32) && defined(VEKTO_X86_LOADU_SI256_U32)\n#error "VEKTO_X86_LOADU_SI256_I32 and VEKTO_X86_LOADU_SI256_U32 are mutually exclusive (use the named specs of x86_named_contracts.h to mix views in one unit)"\n#endif')
            if m['cname'] == '_mm256_loadu_si256' and v.startswith('BYTES_'):
                guard = '#if defined(VEKTO_X86_%s) && !defined(VEKTO_X86_LOADU_SI256_I32) && !defined(VEKTO_X86_LOADU_SI256_U32) && !defined(VEKTO_X86_LOADU_SI256_I64)' % v
            elif m['cname'] in ('_mm_storeu_si128', '_mm_storel_epi64') and v.startswith('BYTES_'):
                guard = '#if defined(VEKTO_X86_%s) && !defined(VEKTO_X86_STORE_WORDS)' % v
            elif m['cname'] in ('_mm_loadu_si128', '_mm_load_si128') and v.startswith('BYTES_'):
                guard = '#if defined(VEKTO_X86_%s) && !defined(VEKTO_X86_MIXED_FULL)' % v
            h.append(guard + '\n' + txt + '\n#endif')
        else:
            h.append(txt)
    h.append('')
    h.append('#endif')
    open(os.path.join(OUT, 'x86_contracts.h'), 'w').write('\n'.join(h) + '\n')
    meta = dict(ops=OPS, mem=MEM)
    json.dump(meta, open(os.path.join(OUT, 'ops.json'), 'w'), indent=1)


def emit_named():
    """x86_named_contracts.h: named specs of _mm256_loadu_si256 so that several memory views coexist in ONE unit, chosen per call site with
    `/*@ where(<name>) ... */`.  `bytes` is the byte-view spec (the default one of the BYTES_CHAR / BYTES_UCHAR configuration under a name; QCP requires an
    explicit name for every spec once a named spec exists), `u32` the UIntArray view.  Include AFTER x86_contracts.h."""
    spec = {}
    for m in MEM:
        if m['cname'] == '_mm256_loadu_si256':
            spec[m['variant']] = m
    h = ['/* Vekto x86 library v1.7.2: optional NAMED specs of _mm256_loadu_si256 (GENERATED by tools/gen_lib.py -- do not edit).',
         '   Include after x86_contracts.h (which declares the unnamed default spec of the selected configuration).  Lets one unit use the byte view and the',
         '   uint32_t view at different call sites:  the call `qcpo__mm256_loadu_si256(r, p)` followed by the QCP annotation `where(bytes) b = ..., i = ..., n = ..., T = ...` (or `where(u32)`).',
         '   `bytes` needs VEKTO_X86_BYTES_CHAR or VEKTO_X86_BYTES_UCHAR (its text is the byte-variant text under the name `bytes`); `u32` is always available.',
         '   Once this header is included EVERY call site of _mm256_loadu_si256 in the unit must name its spec (QCP does not pick among several specs by itself).',
         '   Ghost variables must be bound at the call site (b, i, n, T).  Do not combine with VEKTO_X86_LOADU_SI256_I32 / _U32 (those replace the default spec). */',
         '#ifndef VEKTO_X86_NAMED_CONTRACTS_H', '#define VEKTO_X86_NAMED_CONTRACTS_H']
    for var, cond in (('BYTES_CHAR', 'defined(VEKTO_X86_BYTES_CHAR)'), ('BYTES_UCHAR', 'defined(VEKTO_X86_BYTES_UCHAR)')):
        m = spec[var]
        h.append('#if %s' % cond)
        h.append('%s\n/*@ bytes With %s\n    Require %s\n    Ensure %s */;' % (m['sig'], m['wth'], m['req'], m['ens']))
        h.append('#endif')
    m = spec['LOADU_SI256_U32']
    h.append('%s\n/*@ u32 With %s\n    Require %s\n    Ensure %s */;' % (m['sig'], m['wth'], m['req'], m['ens']))
    h.append('#endif')
    open(os.path.join(OUT, 'x86_named_contracts.h'), 'w').write('\n'.join(h) + '\n')


if __name__ == '__main__':
    os.makedirs(OUT, exist_ok=True)
    emit_coq()
    emit_header()
    emit_named()
    print('ok', len(OPS), 'register ops;', len(MEM), 'memory contracts')
