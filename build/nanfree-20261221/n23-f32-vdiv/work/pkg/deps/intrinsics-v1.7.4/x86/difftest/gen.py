#!/usr/bin/env python3
"""Differential test of the x86 unified library against the real instructions.
  gen.py <outdir> [--n N]   generate cases, C harness, build with gcc/clang x -O0/-O2/-O3, run, write Coq DiffReg_*.v / DiffMem_*.v
Every Coq file proves, by vm_compute, that the named library function agrees with ALL observed hardware outputs
(deterministic ops: bit for bit, in every build and call context; relational ops: the output satisfies the relation).
Cases are deterministic (fixed seed); hardware = this host's CPU, MXCSR default (RNE, DAZ/FTZ off)."""
import os, sys, json, random, subprocess, collections, re
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'tools'))
from ops import OPS, W, imm_values, UNDEF, NCAP

ZIG = '/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools/ziglang/zig'
BUILDS = [('gcc', ['gcc', '-O0']), ('gcc', ['gcc', '-O2']), ('gcc', ['gcc', '-O3']),
          ('clang', [ZIG, 'cc', '-target', 'x86_64-linux-gnu', '-O0']), ('clang', [ZIG, 'cc', '-target', 'x86_64-linux-gnu', '-O2']),
          ('clang', [ZIG, 'cc', '-target', 'x86_64-linux-gnu', '-O3'])]
CFLAGS = ['-mavx2', '-mfma']
FSPEC = [0x00000000, 0x80000000, 0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC00000, 0x7F800001, 0xFF800001, 0x7FFFFFFF, 0xFFFFFFFF,
         0x7FC12345, 0xFFC12345, 0x7F812345, 0xFF812345, 0x7FA00000, 0xFFA00000, 0x7FBFFFFF, 0xFFBFFFFF, 0x00000001, 0x80000001,
         0x007FFFFF, 0x807FFFFF, 0x00400000, 0x80400000, 0x00800000, 0x80800000, 0x7F7FFFFF, 0xFF7FFFFF, 0x3F800000, 0xBF800000,
         0x40000000, 0xC0000000, 0x3F000000, 0x40400000, 0x4B000000, 0x4B800000, 0x3F7FFFFF, 0x3F800001, 0x7F000000, 0x1F800000]
ISPEC = [0, 1, 0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x01020304, 0x80808080, 0x7F7F7F7F,
         0xFF00FF00, 0x00FF00FF, 0x0F0E0D0C, 0x80000001, 0xFFFFFF80, 0x0000007F, 0x00010000, 0x8000FFFF]
CT = {'m256': ('__m256', 8, '_mm256_loadu_ps((const float*)(%s))', '_mm256_storeu_ps((float*)(%s), %s)'),
      'm256i': ('__m256i', 8, '_mm256_loadu_si256((const __m256i*)(%s))', '_mm256_storeu_si256((__m256i*)(%s), %s)'),
      'm128': ('__m128', 4, '_mm_loadu_ps((const float*)(%s))', '_mm_storeu_ps((float*)(%s), %s)'),
      'm128i': ('__m128i', 4, '_mm_loadu_si128((const __m128i*)(%s))', '_mm_storeu_si128((__m128i*)(%s), %s)'),
      'm256d': ('__m256d', 8, '_mm256_loadu_pd((const double*)(%s))', '_mm256_storeu_pd((double*)(%s), %s)'),
      'm128d': ('__m128d', 4, '_mm_loadu_pd((const double*)(%s))', '_mm_storeu_pd((double*)(%s), %s)')}
FLOATREG = {'m256', 'm128'}


def sid(c):
    return c.lstrip('_')


class Gen:
    def __init__(self, seed=20261110):
        self.r = random.Random(seed)

    def fword(self, mode):
        r = self.r
        if mode == 0: return r.choice(FSPEC)
        if mode == 1: return r.getrandbits(32)
        if mode == 2: return ((r.getrandbits(1) << 31) | ((r.randrange(100, 160)) << 23) | r.getrandbits(23))   # moderate exponents
        if mode == 3: return r.choice([0x7F800000, 0xFF800000, 0, 0x80000000, 0x7F7FFFFF, 0x00800000])
        return ((r.getrandbits(1) << 31) | (0xFF << 23) | r.getrandbits(23))                                     # NaN / Inf patterns

    def iword(self):
        r = self.r
        m = r.randrange(4)
        if m == 0: return r.choice(ISPEC)
        if m == 1: return r.getrandbits(32)
        if m == 2: return sum(r.choice([0, 1, 0x7F, 0x80, 0xFF, r.getrandbits(8)]) << (8 * k) for k in range(4))
        return r.choice(ISPEC) if r.random() < .5 else r.getrandbits(32)

    def vec(self, t, nan_heavy):
        n = W[t]
        if t in FLOATREG:
            if nan_heavy:
                return [self.fword(self.r.choice([0, 0, 3, 4, 4])) for _ in range(n)]
            return [self.fword(self.r.choice([0, 1, 2, 3, 4])) for _ in range(n)]
        return [self.iword() for _ in range(n)]


def op_cases(g, o, n):
    """list of cases; a case = list of per-parameter values (lists of words for regs, ints for scalars)."""
    out = []
    heavy = o['cls'] == 'rel' or any(k in o['cname'] for k in ('add', 'sub', 'mul', 'div', 'max', 'min', 'sqrt', 'cmp', 'cvt'))
    for i in range(n):
        c = []
        for p in o['params']:
            if p in W: c.append(g.vec(p, heavy))
            elif p == 'imm': c.append(0)
            elif p == 'float': c.append(g.fword(g.r.randrange(5)))
            elif p in ('int',): c.append(g.iword())
            elif p == 'char': c.append(g.iword() & 0xFF)
            elif p == 'short': c.append(g.iword() & 0xFFFF)
            elif p == 'll': c.append((g.iword() << 32) | g.iword())
        out.append(c)
    return out


def c_expr(o, args, imm):
    return '%s(%s)' % (o['cname'], ', '.join(args))


def gen_c(tests, n):
    L = ['#include <immintrin.h>', '#include <stdint.h>', '#include <stdio.h>', '#include <string.h>',
         '#define NOINL __attribute__((noinline))',
         'static inline float bitsf(uint32_t u){float f; memcpy(&f,&u,4); return f;}',
         'static inline uint32_t fbits(float f){uint32_t u; memcpy(&u,&f,4); return u;}',
         'static void PR(const char* id,const char* ctx,int imm,int k,const uint32_t* o,int w){printf("%s %s %d %d",id,ctx,imm,k);for(int i=0;i<w;i++)printf(" %u",o[i]);printf("\\n");}',
         'static void PI(const char* id,const char* ctx,int imm,int k,int v){printf("%s %s %d %d %u\\n",id,ctx,imm,k,(unsigned)v);}']
    mains = []
    for t in tests:
        o = t['op']
        i = t['id']
        K = t['K']
        rows = ','.join('{' + ','.join('%du' % x for x in row) + '}' for row in t['flat'])
        L.append('static const uint32_t D_%s[%d][%d] = {%s};' % (i, len(t['flat']), max(K, 1), rows))
        regs = [(j, p) for j, p in enumerate(o['params']) if p in W]
        # per-parameter offset in a row
        offs, off = {}, 0
        for j, p in enumerate(o['params']):
            offs[j] = off
            off += W[p] if p in W else (2 if p == 'll' else (0 if p == 'imm' else 1))
        def arg_expr(j, p, row, imm_lit):
            if p in W: return CT[p][2] % ('&D_%s[%s][%d]' % (i, row, offs[j]))
            if p == 'imm': return imm_lit
            if p == 'float': return 'bitsf(D_%s[%s][%d])' % (i, row, offs[j])
            if p == 'int': return '(int)D_%s[%s][%d]' % (i, row, offs[j])
            if p == 'char': return '(char)D_%s[%s][%d]' % (i, row, offs[j])
            if p == 'short': return '(short)D_%s[%s][%d]' % (i, row, offs[j])
            if p == 'll': return '(long long)(((uint64_t)D_%s[%s][%d] << 32) | D_%s[%s][%d])' % (i, row, offs[j] + 1, i, row, offs[j])
        body = []
        ctxs = t['ctxs']
        for imm in t['imms']:
            for ctx in ctxs:
                loop = ['  for (int k = 0; k < %d; k++) {' % len(t['flat'])]
                args = [arg_expr(j, p, 'k', str(imm if imm is not None else 0)) for j, p in enumerate(o['params'])]
                if ctx == 'loop':
                    call = '%s(%s)' % (o['cname'], ', '.join(args))
                else:
                    # NOINL wrapper taking registers/pointers
                    fn = 'W_%s_%s_%s' % (i, ctx, imm if imm is not None else 0)
                    ps, cargs, wargs = [], [], []
                    for j, p in enumerate(o['params']):
                        if p in W:
                            ty = CT[p][0]
                            if ctx == 'mem%d' % (sum(1 for q in o['params'][:j + 1] if q in W)):
                                ps.append('const uint32_t* q%d' % j); cargs.append(CT[p][2] % ('q%d' % j)); wargs.append('&D_%s[k][%d]' % (i, offs[j]))
                            else:
                                ps.append('%s q%d' % (ty, j)); cargs.append('q%d' % j); wargs.append(CT[p][2] % ('&D_%s[k][%d]' % (i, offs[j])))
                        elif p == 'imm':
                            cargs.append(str(imm))
                    rty = CT[o['ret']][0] if o['ret'] in W else ('int' if o['ret'] == 'int' else 'float')
                    L.append('NOINL static %s %s(%s) { return %s(%s); }' % (rty, fn, ', '.join(ps), o['cname'], ', '.join(cargs)))
                    call = '%s(%s)' % (fn, ', '.join(wargs))
                if o['ret'] in W:
                    nout = W[o['ret']]
                    loop.append('    %s r = %s; uint32_t ob[8]; %s;' % (CT[o['ret']][0], call, CT[o['ret']][3] % ('ob', 'r')))
                    loop.append('    PR("%s","%s",%d,k,ob,%d);' % (i, ctx, imm if imm is not None else 0, nout))
                elif o['ret'] == 'int':
                    loop.append('    int r = %s; PI("%s","%s",%d,k,r);' % (call, i, ctx, imm if imm is not None else 0))
                else:
                    loop.append('    float r = %s; PI("%s","%s",%d,k,(int)fbits(r));' % (call, i, ctx, imm if imm is not None else 0))
                loop.append('  }')
                body.append('  { /* %s %s imm %s */\n%s\n  }' % (i, ctx, imm, '\n'.join(loop)))
        mains.append('static void T_%s(void) {\n%s\n}' % (i, '\n'.join(body)))
    L += mains
    L.append('int main(void) {')
    for t in tests:
        L.append('  T_%s();' % t['id'])
    L.append('  return 0; }')
    return '\n'.join(L) + '\n'


def build_tests(n):
    g = Gen()
    tests = []
    for o in OPS:
        if o['cname'] in UNDEF:
            continue
        nn = n * 2 if o['cls'] == 'rel' else n
        nn = min(nn, NCAP.get(o['cname'], nn))
        cs = op_cases(g, o, nn)
        has_imm = 'imm' in o['params']
        imms = imm_values(o['cname']) if has_imm else [None]
        flat = []
        for c in cs:
            row = []
            for p, v in zip(o['params'], c):
                if p in W: row += v
                elif p == 'll': row += [v & 0xFFFFFFFF, v >> 32]
                elif p == 'imm': pass
                else: row.append(v)
            flat.append(row)
        regs = [p for p in o['params'] if p in W]
        ctxs = ['loop']
        arith = any(k in o['cname'] for k in ('add_ps', 'sub_ps', 'mul_ps', 'div_ps', 'max_ps', 'min_ps', 'fmadd', 'fmsub', 'fnmadd')) and not has_imm
        if arith and len(regs) >= 2:
            ctxs += ['reg'] + ['mem%d' % k for k in range(1, len(regs) + 1)]
        tests.append(dict(op=o, id=sid(o['cname']), cases=cs, flat=flat, K=len(flat[0]) if flat else 0, imms=imms, ctxs=ctxs))
    return tests


def run_builds(tests, n, outdir):
    src = os.path.join(outdir, 'hw_lib.c')
    open(src, 'w').write(gen_c(tests, n))
    outs = {}
    for name, cmd in BUILDS:
        tag = name + cmd[-1]
        exe = os.path.join(outdir, 'hw_lib_' + tag)
        r = subprocess.run(cmd + CFLAGS + ['-o', exe, src], capture_output=True, text=True)
        if r.returncode:
            sys.exit('build failed %s: %s' % (tag, r.stderr[:2000]))
        txt = subprocess.run([exe], capture_output=True, text=True, check=True).stdout
        outs[tag] = txt
        open(os.path.join(outdir, 'hw_lib_%s.out' % tag), 'w').write(txt)
    return outs


def collect(outs):
    """(id, imm, k) -> set of output tuples ; and bookkeeping for det-consistency"""
    res = collections.defaultdict(lambda: collections.defaultdict(set))
    for tag, txt in outs.items():
        for l in txt.splitlines():
            p = l.split()
            key = (p[0], int(p[2]), int(p[3]))
            res[key][tuple(int(x) for x in p[4:])].add((tag, p[1]))
    return res


def coq_files(tests, res, outdir, nfiles=8):
    groups = [[] for _ in range(nfiles)]
    for i, t in enumerate(tests):
        groups[i % nfiles].append(t)
    names = []
    summary = {}
    for gi, grp in enumerate(groups):
        L = ['(* GENERATED by lib/x86/difftest/gen.py: differential data (inputs, observed hardware outputs) and vm_compute checks. *)',
             'From Coq Require Import ZArith List Lia Bool.', 'From AUXLib Require Import ListLib.', 'From SimpleC.SL Require Import FloatLib.',
             'From X86Lib Require Import X86Base X86Lib.', 'From X86Lib Require Import DiffBase.', 'Import ListNotations.', 'Local Open Scope Z_scope.', '']
        for t in grp:
            o = t['op']
            i = t['id']
            data = []
            ndet_bad = 0
            nobs = 0
            for imm in t['imms']:
                for k, c in enumerate(t['cases']):
                    outs = res[(i, imm if imm is not None else 0, k)]
                    if o['cls'] == 'det' and len(outs) != 1:
                        ndet_bad += 1
                    nobs += sum(len(v) for v in outs.values())
                    ins = []
                    for p, v in zip(o['params'], c):
                        if p in W: ins.append(v)
                        elif p == 'imm': ins.append(imm)
                        elif p == 'll': ins.append(v)
                        else: ins.append(v)
                    # signed value of scalar int results
                    ol = []
                    for ot in outs:
                        if o['ret'] == 'int':
                            x = ot[0]
                            ol.append([x - (1 << 32) if x >= (1 << 31) else x])
                        else:
                            ol.append(list(ot))
                    data.append((ins, ol))
            summary[i] = dict(cases=len(data), observations=nobs, det_inconsistent=ndet_bad, builds=len(BUILDS), contexts=t['ctxs'], imms=len(t['imms']))
            fmt = lambda l: '[' + '; '.join(str(x) for x in l) + ']'
            rows = []
            for ins, ol in data:
                rows.append('(%s, %s)' % (fmt([fmt(v) if isinstance(v, list) else str(v) for v in ins]).replace("'", ''),
                                            fmt([fmt(x) for x in ol])))
            # inputs as list (list Z): scalars wrapped
            rows = []
            for ins, ol in data:
                iv = '[' + '; '.join(('[' + '; '.join('(%d)' % x for x in v) + ']') if isinstance(v, list) else '[(%d)]' % v for v in ins) + ']'
                ov = '[' + '; '.join('[' + '; '.join('(%d)' % x for x in x_) + ']' for x_ in ol) + ']'
                rows.append('(%s, %s)' % (iv, ov))
            L.append('Definition d_%s : list (list (list Z) * list (list Z)) := [\n  %s].' % (i, ';\n  '.join(rows)))
            # check expression
            regs = [j for j, p in enumerate(o['params']) if p in W]
            args, ri = [], 0
            for j, p in enumerate(o['params']):
                if p in W:
                    args.append('X%d' % ri); ri += 1
                elif p == 'float':
                    args.append('(of32 I)')
                else:
                    args.append('I')
            ncoq = 'x86' + o['cname']
            call = '%s %s' % (ncoq, ' '.join(args)) if args else ncoq
            pre = 'let ins := fst c in '
            for q in range(len(regs)):
                pre += 'let X%d := nth %d ins [] in ' % (q, q)
            if any(p not in W for p in o['params']):
                pre += 'let I := hd 0 (nth %d ins []) in ' % (len(o['params']) - 1)
            w = W.get(o['ret'], 0)
            if o['cls'] == 'rel':
                okb = {'_add_ps': 'okb_add_ps', '_mul_ps': 'okb_mul_ps', '_fmadd_ps': 'okb_fmadd_ps', '_fmsub_ps': 'okb_fmsub_ps', '_fnmadd_ps': 'okb_fnmadd_ps'}
                okb = [v for k, v in okb.items() if o['cname'].endswith(k)][0]
                rb = 'relb2' if len(regs) == 2 else 'relb3'
                chk = 'forallb (fun r => %s %s %d %s r) (snd c)' % (rb, okb, w, ' '.join('X%d' % q for q in range(len(regs))))
            elif o['cls'] == 'ex':
                chk = 'forallb (fun r => leqb (firstn 4 r) (%s)) (snd c)' % call
            elif o['ret'] in W:
                chk = 'forallb (fun r => leqb r (%s)) (snd c)' % call
            else:
                chk = 'forallb (fun r => hd 0 r =? (%s)) (snd c)' % call
            L.append('Definition chk_%s (d : list (list (list Z) * list (list Z))) : bool := forallb (fun c => %s%s) d.' % (i, pre, chk))
            L.append('Lemma ok_%s : chk_%s d_%s = true.\nProof. vm_compute. reflexivity. Qed.\n' % (i, i, i))
        fn = 'DiffReg_%d.v' % gi
        open(os.path.join(outdir, fn), 'w').write('\n'.join(L) + '\n')
        names.append(fn)
    json.dump(summary, open(os.path.join(outdir, 'diff_summary.json'), 'w'), indent=1)
    return names, summary


if __name__ == '__main__':
    outdir = sys.argv[1]
    n = int(sys.argv[sys.argv.index('--n') + 1]) if '--n' in sys.argv else 200
    os.makedirs(outdir, exist_ok=True)
    tests = build_tests(n)
    outs = run_builds(tests, n, outdir)
    res = collect(outs)
    names, summary = coq_files(tests, res, outdir)
    bad = {k: v['det_inconsistent'] for k, v in summary.items() if v['det_inconsistent']}
    print('tests', len(tests), 'cases', sum(v['cases'] for v in summary.values()), 'observations', sum(v['observations'] for v in summary.values()))
    print('deterministic ops with build/context disagreement:', bad)
    print('coq files', names)
