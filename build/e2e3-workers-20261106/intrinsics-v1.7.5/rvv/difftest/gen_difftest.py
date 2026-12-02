#!/usr/bin/env python3
"""Differential-test generator for the unified RVV library.

  gen_difftest.py c   <outdir>                 -> <outdir>/rvv_dt.c   (one C program for all operations; VLEN taken at run time)
  gen_difftest.py cases <vlen> <seed> <outdir> -> <outdir>/cases.txt, <outdir>/cases.json (inputs; same file is fed to the C program)
  gen_difftest.py coq <vlen> <outdir> <cases.json> <out.txt> -> one Coq data+checker file per operation

Cases are generated in Python, executed by the real intrinsics (qemu-riscv64), and the observed results are turned into Coq data;
Coq (vm_compute) then evaluates the NAMED list function of RvvModel.v on the same inputs and compares bit for bit
(lanes [0, vl) of every tail-agnostic operation, all lanes of tail-undisturbed / whole-register operations).
"""
import json, os, random, re, sys, hashlib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
GEN = os.path.join(HERE, '..', 'gen_rvv.py')

# import generator tables without running its main()
src = open(GEN).read().replace('\nmain()\n', '\n')
G = {}
exec(compile(src, GEN, 'exec'), G)
OPS, parse_sig, reg_info, load_sigs, is_reg, MEM = G['OPS'], G['parse_sig'], G['reg_info'], G['load_sigs'], G['is_reg'], G['MEM']
SIGS = load_sigs(os.path.join(HERE, '..', '..', '..', 'inventory.json'))

COPY_SOURCES = json.load(open(os.path.join(HERE,'copy_sources.json')))

def copy_bodies():
    out=[]
    for n,e in sorted(COPY_SOURCES.items()):
        data=open(os.path.join(HERE,e['path']),'rb').read()
        assert hashlib.sha256(data).hexdigest()==e['sha256']
        assert e['body'] in data.decode().splitlines()
        out.append(e['body'])
    return '\n'.join(out)

SPECIAL_F32 = [0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x40000000, 0xc0000000, 0x3f000000, 0xbf000000,
               0x7f800000, 0xff800000, 0x7fc00000, 0xffc00000, 0x7f800001, 0xff800001, 0x7fa00000, 0xffa00000,
               0x7fc00001, 0xffc12345, 0x7fffffff, 0xffffffff, 0x7fbfffff, 0x00000001, 0x80000001, 0x007fffff, 0x807fffff,
               0x00800000, 0x80800000, 0x7f7fffff, 0xff7fffff, 0x00400000, 0x34000000, 0x33800000, 0x4b000000, 0x4b000001,
               0x4b7fffff, 0x4b400000, 0xcb400000, 0x3f800001, 0x3f7fffff, 0x40490fdb, 0x42c80000, 0xc2c80000, 0x7e800000,
               0x1f800000, 0x3dcccccd, 0x4effffff, 0x4f000000, 0xcf000000, 0xcf000001, 0x477fff00, 0x3effffff, 0x3f000001,
               0x3fc00000, 0x40200000, 0x7f000000, 0x00000003, 0x80000003, 0x2f800000, 0x5f000000, 0xdf000000]
SPECIAL_I = {8: [0, 1, 2, 3, 63, 64, 126, 127, 128, 129, 130, 253, 254, 255],
             16: [0, 1, 2, 127, 128, 255, 256, 32766, 32767, 32768, 32769, 65534, 65535],
             32: [0, 1, 2, 3, 127, 128, 255, 256, 32767, 32768, 65535, 65536, 0x7ffffffe, 0x7fffffff, 0x80000000, 0x80000001,
                  0xfffffffe, 0xffffffff, 0x4b400000, 0xcb400000, 0x00800000]}


def N_of(ctype, vlen):
    return reg_info(ctype, vlen)[2]


def sew_of(ctype):
    m = re.match(r'^v(?:int|uint|float)(8|16|32|64)m', ctype)
    if m:
        return int(m.group(1))
    return 8     # masks use unsigned char lanes in the contract model


def tinfo(ctype):
    """C-level info of a register type: (vle, vse, elem ctype, sew) ; masks handled separately"""
    m = re.match(r'^v(int|uint|float)(8|16|32|64)(m1|m2|m4|m8|mf2)_t$', ctype)
    k, sew, lm = m.group(1), int(m.group(2)), m.group(3)
    suf = {'int': 'i', 'uint': 'u', 'float': 'f'}[k] + str(sew) + lm
    el = {'int': 'int%d_t' % sew, 'uint': 'uint%d_t' % sew, 'float': 'float'}[k]
    return '__riscv_vle%d_v_%s' % (sew, suf), '__riscv_vse%d_v_%s' % (sew, suf), el, sew, suf


MASKS = {'vbool2_t': ('u16m8', 'vbool2_t', 16), 'vbool16_t': ('u32m2', 'vbool16_t', 32), 'vbool8_t': ('u32m4', 'vbool8_t', 32),
         'vbool32_t': ('u32m1', 'vbool32_t', 32), 'vbool4_t': ('u32m8', 'vbool4_t', 32)}


def intrinsic_name(n):
    if n.endswith('_bytes'): n = n[:-6]
    if n.endswith("_ustride"): n = n[:-8]
    special = {'qcp_p_vredmax': '__riscv_vredmax_vs_i8m8_i8m1', 'qcp_p_vredmin': '__riscv_vredmin_vs_i8m8_i8m1',
               'qcp_p_vredmaxu': '__riscv_vredmaxu_vs_u8m8_u8m1', 'qcp_p_vredminu': '__riscv_vredminu_vs_u8m8_u8m1'}
    if n in special:
        return special[n]
    if n.startswith('__riscv'):
        return n
    return '__riscv_' + n[len('qcp_p_'):]


# ---------------------------------------------------------------------------------------------- C generation
def lm_of(ctype):
    return re.search(r'(m1|m2|m4|m8|mf2)_t$', ctype).group(1)


TUPRE = re.compile(r'^vuint(8|16|32|64)m([12])x(\d+)_t$')


def lanes_expr(ctype):
    mt = TUPRE.match(ctype)
    if mt: return '%d * LANES(%s,m%s)' % (int(mt[3]), mt[1], mt[2])
    if ctype in MASKS:
        return 'LANES(%d,%s)' % (MASKS[ctype][2], lm_of_suf(MASKS[ctype][0]))
    return 'LANES(%d,%s)' % (sew_of(ctype), lm_of(ctype))


def lm_of_suf(suf):
    return re.search(r'(m1|m2|m4|m8|mf2)$', suf).group(1)


def c_load(var, ctype, buf):
    mt = TUPRE.match(ctype)
    if mt:
        S,L,nf=mt[1],mt[2],int(mt[3]); out=[f'{ctype} {var} = __riscv_vundefined_u{S}m{L}x{nf}();']
        for k in range(nf): out.append(f'{var} = __riscv_vset_v_u{S}m{L}_u{S}m{L}x{nf}({var}, {k}, __riscv_vle{S}_v_u{S}m{L}((const uint{S}_t*){buf}+{k}*LANES({S},m{L}), LANES({S},m{L})));')
        return ' '.join(out)
    if ctype in MASKS:
        suf, mt, sew = MASKS[ctype]
        return (f'{mt} {var}; {{ uint{sew}_t mb[MAXN]; for(size_t j=0;j<{lanes_expr(ctype)};j++) mb[j]=((uint32_t*){buf})[j]; '
                f'{var}=__riscv_vmsne_vx_{suf}_b{ctype[5:-2]}(__riscv_vle{sew}_v_{suf}(mb, {lanes_expr(ctype)}),0,{lanes_expr(ctype)}); }}')
    vle, vse, el, sew, suf = tinfo(ctype)
    return '%s %s = %s((const %s*)%s, %s);' % (ctype, var, vle, el, buf, lanes_expr(ctype))


def c_store(var, ctype, buf):
    mt = TUPRE.match(ctype)
    if mt:
        S,L,nf=mt[1],mt[2],int(mt[3])
        return ' '.join(f'__riscv_vse{S}_v_u{S}m{L}((uint{S}_t*){buf}+{k}*LANES({S},m{L}),__riscv_vget_v_u{S}m{L}x{nf}_u{S}m{L}({var},{k}),LANES({S},m{L}));' for k in range(nf))
    if ctype in MASKS:
        suf, mt, sew = MASKS[ctype]
        return (f'{{ vuint{sew}{lm_of_suf(suf)}_t z=__riscv_vmv_v_x_{suf}(0,{lanes_expr(ctype)}); '
                f'vuint{sew}{lm_of_suf(suf)}_t o=__riscv_vmerge_vxm_{suf}(z,1,{var},{lanes_expr(ctype)}); '
                f'uint{sew}_t mb[MAXN]; __riscv_vse{sew}_v_{suf}(mb,o,{lanes_expr(ctype)}); '
                f'for(size_t j=0;j<{lanes_expr(ctype)};j++) ((uint32_t*){buf})[j]=mb[j]; }}')
    vle, vse, el, sew, suf = tinfo(ctype)
    return '%s((%s*)%s, %s, %s);' % (vse, el, buf, var, lanes_expr(ctype))


def lane_fmt(ctype):
    if ctype in MASKS:
        return 32
    return sew_of(ctype)


C_HEAD = r'''/* GENERATED by lib/rvv/difftest/gen_difftest.py -- differential test of the RVV contract library against the real instructions.
 * Reads cases (stdin) and prints the observed results.  Build: zig cc -target riscv64-linux-musl -mcpu=generic_rv64+m+a+f+d+c+v. */
#include <riscv_vector.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define VLENB ((size_t)__riscv_vsetvlmax_e8m1())
#define LANES(sew, lm) (LM_##lm(VLENB * 8 / (sew)))
#define LM_m1(x) (x)
#define LM_m2(x) (2 * (x))
#define LM_m4(x) (4 * (x))
#define LM_m8(x) (8 * (x))
#define LM_mf2(x) ((x) / 2)
#define MAXN 1024
static uint32_t RB[6][MAXN];
static uint32_t OB[MAXN];
static unsigned long long rd(void) { unsigned long long x; if (scanf("%llu", &x) != 1) exit(3); return x; }
static long long rds(void) { long long x; if (scanf("%lld", &x) != 1) exit(3); return x; }
static float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static void fill(uint32_t* buf, int sew, size_t n) {
  for (size_t i = 0; i < n; i++) {
    unsigned long long v = rd();
    if (sew == 8) ((uint8_t*)buf)[i] = (uint8_t)v; else if (sew == 16) ((uint16_t*)buf)[i] = (uint16_t)v; else if (sew == 64) ((uint64_t*)buf)[i] = (uint64_t)v; else buf[i] = (uint32_t)v;
  }
}
static void emit(const char* op, uint32_t* buf, int sew, size_t n) {
  printf("%s", op);
  for (size_t i = 0; i < n; i++) {
    unsigned long long v = sew == 8 ? ((uint8_t*)buf)[i] : sew == 16 ? ((uint16_t*)buf)[i] : sew == 64 ? ((uint64_t*)buf)[i] : buf[i];
    printf(" %llu", v);
  }
  printf("\n");
}
'''



def gen_v16_mem_c(n,spec,ps):
    sh=spec['shape']; iname=intrinsic_name(n)
    out=[f'static void run_{n}(void) {{', 'size_t vl=rd();']
    if sh=='sstore':
        out += [('size_t k=rd(); uint64_t stride=rd(); size_t m=rd();' if spec.get('unsigned_stride') else 'size_t k=rd(); long stride=rds(); size_t m=rd();'),
                'static uint32_t mb[MAXN*8]; fill(mb,32,m); fill(RB[0],32,LANES(32,m2));',
                c_load('d','vuint32m2_t','RB[0]'),
                f'{iname}((uint32_t*)((char*)mb+k),stride,d,vl);',f'emit("{n}",mb,32,m);']
    elif sh=='strided':
        nf=spec['nf']; ty=ps[0]['ctype']
        out += [('size_t k=rd(); uint64_t stride=rd(); size_t m=rd();' if spec.get('unsigned_stride') else 'size_t k=rd(); long stride=rds(); size_t m=rd();'),
                'static uint32_t mb[MAXN*8]; fill(mb,32,m);',
                f'{ty} d={iname}((const uint32_t*)((const char*)mb+k),stride,vl);',c_store('d',ty,'OB'),f'emit("{n}",OB,32,{nf}*LANES(32,m2));']
    elif sh=='sseg':
        ty=ps[1]['ctype']
        out += ['size_t m=rd();',f'fill(RB[0],32,2*LANES(32,m2));',c_load('d',ty,'RB[0]'),
                'static uint32_t mb[MAXN*8]; memset(mb,0xA5,sizeof mb);',f'{iname}(mb,d,vl);',f'emit("{n}",mb,32,m);']
    else:
        out += ['fill(RB[0],32,2*LANES(32,m2));','vuint32m2x2_t d=__riscv_vundefined_u32m2x2();']
        for k in range(2):out += [f'd=__riscv_vset_v_u32m2_u32m2x2(d,{k},__riscv_vle32_v_u32m2(RB[0]+{k}*LANES(32,m2),LANES(32,m2)));']
        out += [c_store('d','vuint32m2x2_t','OB'), f'emit("{n}",OB,32,2*LANES(32,m2));']
    return '\n'.join(out+['}'])

def make_v16_mem_cases(n,spec,ps,vlen,g):
    r=g.r; N=vlen//16; sh=spec['shape']; rows=[]
    for c in range(700):
        vl=c%(N+1) if c<=N else r.randrange(N+1)
        if sh=='sstore':
            # First sweep every VL with stride=8, then negative/zero/unaligned/overlapping strides.
            stride=8 if c<=N else r.choice([0,1,-1,3,-3,4,-4,8,-8,12,-12])
            k=abs(stride)*max(vl-1,0)+(0 if c<=N else r.randrange(8))
            end=k+max(0,(vl-1)*stride)+4
            m=(end+3)//4+2
            rows.append(dict(op=n,vl=vl,k=k,stride=(stride%(1<<64) if spec.get('unsigned_stride') else stride),N=N,
                             mem=[r.getrandbits(32)|1 for _ in range(m)],regs=[[r.getrandbits(32) for _ in range(N)]]))
        elif sh=='strided':
            nf=spec['nf']; stride=r.choice([0,1,-1,3,-3,4,-4,8,-8,4*nf,-4*nf,4*nf+1,-4*nf-1])
            k=abs(stride)*max(vl-1,0)+r.randrange(8)
            end=k+max(0,(vl-1)*stride)+4*nf
            m=(end+3)//4+r.randrange(4)
            rows.append(dict(op=n,vl=vl,k=k,stride=(stride % (1 << 64) if spec.get('unsigned_stride') else stride),N=N,mem=[r.getrandbits(32) for _ in range(m)]))
        else:
            rows.append(dict(op=n,vl=vl,N=N,m=2*vl+r.randrange(6),regs=[[r.getrandbits(32) for _ in range(2*N)]],scalars=[]))
    if sh=='sstore':
        # Paired calls: identical active lanes/window, different inactive source lanes.
        for i in range(N+1):
            original=rows[i]; original['tail_pair']=i
            variant=dict(original, regs=[original['regs'][0][:original['vl']]+[x^0xFFFFFFFF for x in original['regs'][0][original['vl']:]]])
            rows.append(variant)
    return rows

def v16_mem_line(c):
    n=c['op']; sh=OPS[n]['shape']
    if sh=='sstore':return f"{n} {c['vl']} {c['k']} {c['stride']} {len(c['mem'])} "+' '.join(map(str,c['mem']+c['regs'][0]))
    if sh=='strided':return f"{n} {c['vl']} {c['k']} {c['stride']} {len(c['mem'])} "+' '.join(map(str,c['mem']))
    if sh=='sseg':return f"{n} {c['vl']} {c['m']} "+' '.join(map(str,c['regs'][0]))
    return f"{n} {c['vl']} "+' '.join(map(str,c['regs'][0]))

V17 = ('stridedE', 'lsegU', 'ssegE', 'vstoreB', 'sliced', 'tuload')


def gen_v17_c(n, spec, ps):
    sh = spec['shape']; iname = intrinsic_name(n); out = [f'static void run_{n}(void) {{', 'size_t vl=rd();']
    if sh in ('stridedE', 'lsegU'):
        ty = ps[0]['ctype']; E, C, nf = spec['E'], spec['C'], spec['nf']; S = 8 * E
        ety = {8: 'uint8_t', 16: 'uint16_t', 64: 'uint64_t'}[S]
        if sh == 'stridedE':
            rd_s = 'uint64_t stride=rd();' if spec.get('unsigned_stride') else 'long stride=rds();'
            out += ['size_t k=rd(); ' + rd_s + ' size_t m=rd();', 'static uint32_t mb[MAXN*8]; fill(mb,%d,m);' % (8 * C),
                    f'{ty} d={iname}((const {ety}*)((const char*)mb+k),stride,vl);']
        else:
            out += ['size_t k=rd(); size_t m=rd();', 'static uint32_t mb[MAXN*8]; fill(mb,8,m);',
                    f'{ty} d={iname}((const {ety}*)((const char*)mb+k),vl);']
        out += [c_store('d', ty, 'OB'), f'emit("{n}",OB,{S},{lanes_expr(ty)});']
    elif sh == 'ssegE':
        ty = ps[1]['ctype']
        out += ['size_t m=rd();', f'fill(RB[0],8,{lanes_expr(ty)});', c_load('d', ty, 'RB[0]'),
                'static uint32_t mb[MAXN*8]; memset(mb,0xA5,sizeof mb);', f'{iname}((uint8_t*)mb,d,vl);', f'emit("{n}",mb,8,m);']
    elif sh == 'vstoreB':
        reg = ps[1]['ctype']; E = spec['E']; S = 8 * E
        ety = {16: 'uint16_t', 64: 'uint64_t'}[S]
        out += ['size_t m=rd();', f'fill(RB[0],{S},{lanes_expr(reg)});', c_load('v0', reg, 'RB[0]'),
                'static uint32_t mb[MAXN*8]; memset(mb,0xA5,sizeof mb);', f'{iname}(({ety}*)mb,v0,vl);', f'emit("{n}",mb,8,m);']
    elif sh == 'sliced':
        ty = ps[2]['ctype']
        out += ['size_t k=rd(); long stride=rds(); size_t m=rd();', 'static uint32_t mb[MAXN*8]; fill(mb,8,m);',
                f'fill(RB[0],8,{lanes_expr(ty)});', c_load('d', ty, 'RB[0]'),
                f'{iname}((uint8_t*)((char*)mb+k),stride,d,vl);', f'emit("{n}",mb,8,m);']
    else:   # tuload
        ty = ps[0]['ctype']
        out += ['size_t k=rd(); size_t m=rd();', 'static uint32_t mb[MAXN*8]; fill(mb,8,m);', f'fill(RB[0],8,{lanes_expr(ty)});',
                c_load('v0', ty, 'RB[0]'), f'{ty} d={iname}(v0,(const uint8_t*)((const char*)mb+k),vl);',
                c_store('d', ty, 'OB'), f'emit("{n}",OB,8,{lanes_expr(ty)});']
    return '\n'.join(out + ['}'])


def make_v17_cases(n, spec, ps, vlen, g):
    r = g.r; sh = spec['shape']; rows = []
    if sh in ('stridedE', 'lsegU'):
        E, C, nf = spec['E'], spec['C'], spec['nf']; N = reg_info(ps[0]['ctype'], vlen)[2] // nf
    elif sh == 'ssegE':
        nf = spec['nf']; N = reg_info(ps[1]['ctype'], vlen)[2] // nf
    elif sh == 'vstoreB':
        E = spec['E']; N = reg_info(ps[1]['ctype'], vlen)[2]
    elif sh == 'sliced':
        nf = spec['nf']; N = reg_info(ps[2]['ctype'], vlen)[2] // nf
    else:
        N = reg_info(ps[0]['ctype'], vlen)[2]
    for c in range(700):
        vl = c % (N + 1) if c <= N else r.randrange(N + 1)
        case = dict(op=n, vl=vl, N=N)
        if sh == 'stridedE':
            w = E * nf
            stride = r.choice([0, 1, -1, 3, -3, w, -w, w + 1, -w - 1, 2 * w, -2 * w, w - 1 if w > 1 else 2])
            k = abs(stride) * max(vl - 1, 0) + r.randrange(8)
            end = k + max(0, (vl - 1) * stride) + w
            case.update(k=k, stride=(stride % (1 << 64) if spec.get('unsigned_stride') else stride), stride_signed=stride,
                        mem=[r.getrandbits(8 * C) for _ in range((end + C - 1) // C + r.randrange(4))])
        elif sh == 'lsegU':
            k = r.randrange(8)
            case.update(k=k, mem=[r.getrandbits(8) for _ in range(k + E * nf * vl + r.randrange(4))])
        elif sh == 'ssegE':
            case.update(m=nf * vl + r.randrange(6), regs=[[r.getrandbits(8) for _ in range(nf * N)]])
        elif sh == 'vstoreB':
            case.update(m=E * vl + r.randrange(6), regs=[[r.getrandbits(8 * E) if r.random() < .7 else r.choice([0, (1 << (8 * E)) - 1, 1 << (8 * E - 1)]) for _ in range(N)]])
        elif sh == 'sliced':
            stride = 8 if c <= N else r.choice([8, -8, 9, -9, 16, -16, 24, 64, -64, 100])
            k = abs(stride) * max(vl - 1, 0) + r.randrange(8)
            end = k + max(0, (vl - 1) * stride) + nf
            case.update(k=k, stride=stride, mem=[r.getrandbits(8) for _ in range(end + r.randrange(4))],
                        regs=[[r.getrandbits(8) for _ in range(nf * N)]])
        else:
            k = r.randrange(8)
            case.update(k=k, mem=[r.getrandbits(8) for _ in range(k + vl + r.randrange(4))], regs=[[r.getrandbits(8) for _ in range(N)]])
        rows.append(case)
    if sh == 'sliced':      # paired calls: identical active slices, different inactive source lanes (inactive lanes must not matter)
        for i in range(N + 1):
            o = rows[i]; o['tail_pair'] = i
            rows.append(dict(o, regs=[[x if (j % N) < o['vl'] else x ^ 0xFF for j, x in enumerate(o['regs'][0])]]))
    return rows


def v17_line(c):
    n = c['op']; sh = OPS[n]['shape']
    if sh == 'stridedE': return f"{n} {c['vl']} {c['k']} {c['stride']} {len(c['mem'])} " + ' '.join(map(str, c['mem']))
    if sh == 'lsegU': return f"{n} {c['vl']} {c['k']} {len(c['mem'])} " + ' '.join(map(str, c['mem']))
    if sh in ('ssegE', 'vstoreB'): return f"{n} {c['vl']} {c['m']} " + ' '.join(map(str, c['regs'][0]))
    if sh == 'sliced': return f"{n} {c['vl']} {c['k']} {c['stride']} {len(c['mem'])} " + ' '.join(map(str, c['mem'] + c['regs'][0]))
    return f"{n} {c['vl']} {c['k']} {len(c['mem'])} " + ' '.join(map(str, c['mem'] + c['regs'][0]))


def gen_op_c(n):
    spec = OPS[n]
    sh = spec['shape']
    ret, nm, ps = parse_sig(SIGS[n])
    iname = intrinsic_name(n)
    if sh == 'vsetvl':
        return ('static void run_%s(void) {\n  unsigned long long avl = rd();\n'
                '  printf("%s %%llu %%llu\\n", avl, (unsigned long long)%s(avl));\n}' % (n, n, iname))
    if sh == 'vsetvlmax':
        return 'static void run_%s(void) {\n  printf("%s %%llu\\n", (unsigned long long)%s());\n}' % (n, n, iname)
    if sh in ('sstore','strided','sseg','undefined'): return gen_v16_mem_c(n,spec,ps)
    if sh in V17: return gen_v17_c(n, spec, ps)
    if sh in ('load', 'gather', 'store', 'lseg6'):
        return gen_mem_c(n, spec, ret, ps, iname)
    dest = ps[0] if ret == 'void' and ps[0]['ptr'] and is_reg(ps[0]['ctype']) else None
    out = ['static void run_%s(void) {' % n, '  unsigned long long vl = rd();']
    ri = 0
    names = []
    for p in ps[(1 if dest else 0):]:
        if p['ptr'] and is_reg(p['ctype']):
            out.append('  fill(RB[%d], %d, %s);' % (ri, lane_fmt(p['ctype']), lanes_expr(p['ctype'])))
            out.append('  ' + c_load('v%d' % ri, p['ctype'], 'RB[%d]' % ri))
            names.append('v%d' % ri)
            ri += 1
        elif p is ps[-1] and p['ctype'] == 'size_t' and sh != 'vget':
            names.append('(size_t)vl')
        else:
            ct, a = p['ctype'], p['name']
            rdx = {'float': 'float %s = u2f((uint32_t)rd());', 'int': 'int %s = (int)rds();', 'signed char': 'signed char %s = (signed char)rds();',
                   'unsigned int': 'unsigned int %s = (unsigned int)rd();', 'short': 'short %s = (short)rds();', 'unsigned short': 'unsigned short %s = (unsigned short)rd();', 'unsigned char': 'unsigned char %s = (unsigned char)rd();', 'size_t': 'size_t %s = (size_t)rd();'}[ct]
            out.append('  ' + rdx % a)
            names.append(a)
    if sh == 'xs':
        out.append('  %s r = %s(%s);' % (ret, iname, ', '.join(names)))
        out.append('  printf("%s %%d\\n", (int)r);' % n)
        out.append('}')
        return '\n'.join(out)
    if sh == 'fs':
        out.append('  float r = %s(%s);' % (iname, ', '.join(names)))
        out.append('  printf("%s %%u\\n", f2u(r));' % n)
        out.append('}')
        return '\n'.join(out)
    if sh == 'copy':
        out.append('  %s d; %s(&d, &v0);' % (dest['ctype'],n))
    elif 'vsmul' in iname:
        out.append('  %s d;' % dest['ctype'])
        out.append('  switch ((int)%s) {' % names[2])
        for k, rm in enumerate(['RNU','RNE','RDN','ROD']):
            out.append('case %d: d = %s(%s, %s, __RISCV_VXRM_%s, (size_t)vl); break;' % (k,iname,names[0],names[1],rm))
        out.append('default: exit(4); }')
    elif sh == 'vget':
        nf=int(re.search(r'x([234])',n)[1])
        out.append('  %s d;' % dest['ctype'])
        out.append('  switch ((int)%s) {' % names[1])
        for k in range(nf):out.append('case %d: d = %s(%s, %d); break;' % (k,iname,names[0],k))
        out.append('default: exit(4); }')
    elif sh == 'vset':
        out.append('  %s d;' % dest['ctype'])
        out.append('  switch ((int)%s) {' % names[1])
        for k in range(2):out.append('case %d: d = %s(%s, %d, %s); break;' % (k,iname,names[0],k,names[2]))
        out.append('default: exit(4); }')
    elif 'vnclip' in iname:       # (vs2, shift, vxrm, vl): vxrm must be a compile-time constant
        out.append('  %s d;' % dest['ctype'])
        out.append('  switch ((int)%s) {' % names[2])
        for k, nmx in enumerate(['RNU', 'RNE', 'RDN', 'ROD']):
            out.append('    case %d: d = %s(%s, %s, __RISCV_VXRM_%s, (size_t)vl); break;' % (k, iname, names[0], names[1], nmx))
        out.append('    default: d = %s(%s, %s, __RISCV_VXRM_RNU, (size_t)vl);' % (iname, names[0], names[1]))
        out.append('  }')
    else:
        out.append('  %s d = %s(%s);' % (dest['ctype'], iname, ', '.join(names)))
    out.append('  ' + c_store('d', dest['ctype'], 'OB'))
    out.append('  emit("%s", OB, %d, %s);' % (n, lane_fmt(dest['ctype']), lanes_expr(dest['ctype'])))
    out.append('}')
    return '\n'.join(out)


def gen_mem_c(n, spec, ret, ps, iname):
    sh = spec['shape']
    out = ['static void run_%s(void) {' % n]
    if sh == 'load':
        mp, sz, et = MEM[ps[1]['ctype']]
        dest = ps[0]['ctype']
        mel = ('int8_t' if ps[1]['ctype'] in ('signed char', 'int8_t') else 'uint8_t') if sz == 1 else {'float': 'float', 'int32_t': 'int32_t', 'int': 'int32_t', 'uint32_t': 'uint32_t'}[ps[1]['ctype']]
        out += ['  unsigned long long vl = rd(), k = rd(), n = rd();',
                '  static uint32_t MEMB[MAXN * 4]; fill(MEMB, %d, n);' % (8 * sz),
                '  %s d = %s((const %s*)((const char*)MEMB + k * %d), (size_t)vl);' % (dest, intrinsic_name(n), mel, sz),
                '  ' + c_store('d', dest, 'OB'), '  emit("%s", OB, %d, %s);' % (n, lane_fmt(dest), lanes_expr(dest)), '}']
        return '\n'.join(out)
    if sh == 'lseg6':
        out += ['  unsigned long long vl = rd(), k = rd(), n = rd();', '  static uint32_t MEMB[MAXN * 8]; fill(MEMB, 32, n);',
                '  vfloat32m1x6_t t = __riscv_vlseg6e32_v_f32m1x6((const float*)((const char*)MEMB + k * 4), (size_t)vl);']
        for kk in range(6):
            out.append('  { vfloat32m1_t c = __riscv_vget_v_f32m1x6_f32m1(t, %d); __riscv_vse32_v_f32m1((float*)OB + %d * LANES(32,m1), c, LANES(32,m1)); }' % (kk, kk))
        out += ['  emit("%s", OB, 32, 6 * LANES(32,m1));' % n, '}']
        return '\n'.join(out)
    if sh == 'gather':
        dest = ps[0]['ctype']
        out += ['  unsigned long long vl = rd(), k = rd(), n = rd();',
                '  static uint32_t MEMB[MAXN * 4]; fill(MEMB, 8, n);',
                '  fill(RB[0], 8, %s);' % lanes_expr(ps[2]['ctype']), '  ' + c_load('v0', ps[2]['ctype'], 'RB[0]'),
                '  %s d = %s((const uint8_t*)((const char*)MEMB + k), v0, (size_t)vl);' % (dest, intrinsic_name(n)),
                '  ' + c_store('d', dest, 'OB'), '  emit("%s", OB, 8, %s);' % (n, lanes_expr(dest)), '}']
        return '\n'.join(out)
    # store: memory buffer prefilled with a sentinel; register lanes given; prints the whole buffer (first m elements)
    reg = ps[1]['ctype']
    mp, sz, et = MEM[ps[0]['ctype']]
    mel = ('int8_t' if ps[0]['ctype'] in ('signed char', 'int8_t') else 'uint8_t') if sz == 1 else {'float': 'float', 'uint32_t': 'uint32_t', 'uint16_t': 'uint16_t', 'int32_t':'int32_t', 'int':'int32_t', 'uint64_t':'uint64_t'}[ps[0]['ctype']]
    out += ['  unsigned long long vl = rd(), m = rd();',
            '  fill(RB[0], %d, %s);' % (lane_fmt(reg), lanes_expr(reg)), '  ' + c_load('v0', reg, 'RB[0]'),
            '  static uint32_t MEMB[MAXN * 4]; memset(MEMB, 0xA5, sizeof MEMB);',
            '  %s((%s*)MEMB, v0, (size_t)vl);' % (intrinsic_name(n), mel),
            '  emit("%s", MEMB, %d, m);' % (n, 8 * sz), '}']
    return '\n'.join(out)


def gen_c():
    parts = [C_HEAD, copy_bodies()]
    names = sorted(n for n in OPS if n != 'qcp_assert')
    names = [n for n in names if (OPS[n]['shape'] != 'copy' or n in COPY_SOURCES) and (OPS[n]['shape'] != 'vget' or 'u32m2x' in n)]      # vget is exercised inside the lseg6 harness (tuples cannot be built otherwise)
    for n in names:
        parts.append(gen_op_c(n))
    parts.append('int main(void) {\n  char op[96];\n  while (scanf("%95s", op) == 1) {')
    for n in names:
        parts.append('    if (!strcmp(op, "%s")) { run_%s(); continue; }' % (n, n))
    parts.append('    fprintf(stderr, "unknown op %s\\n", op); return 2;\n  }\n  return 0;\n}')
    return '\n'.join(parts)


# ---------------------------------------------------------------------------------------------- cases
class Gen:
    def __init__(self, vlen, seed):
        self.vlen = vlen
        self.r = random.Random(seed * 1000003 + vlen)

    def f32(self, mode):
        r = self.r
        if mode == 0:
            return r.choice(SPECIAL_F32)
        if mode == 1:
            return r.getrandbits(32)
        if mode == 2:
            return (r.getrandbits(1) << 31) | (r.randrange(110, 150) << 23) | r.getrandbits(23)
        if mode == 3:     # near-integer / rounding ties / conversion boundaries
            v = r.choice([r.randrange(-3000, 3000) + r.choice([0, 0.5, -0.5, 0.25, 0.75]), r.choice([2.0**31, -2.0**31, 2.0**31 - 128, -2.0**31 - 256, 2.0**24, 2.0**24 + 2, 8388607.5, 1e10, -1e10, 0.5, 1.5, 2.5, -0.5, -1.5])])
            import struct
            return struct.unpack('<I', struct.pack('<f', v))[0]
        return r.choice(SPECIAL_F32)

    def lane(self, kind, sew, i, ncase, lane_idx, N):
        r = self.r
        if kind == 'f32':
            # cartesian coverage of the special pool for operand 0 / 1 plus random modes
            return None
        spec = SPECIAL_I.get(sew, SPECIAL_I[32])
        x = r.random()
        if x < 0.35:
            return r.choice(spec) & ((1 << sew) - 1)
        return r.getrandbits(sew)


# exhaustive 8-bit operations: name -> (number of scalar values, scalar value of index i)
EXH8 = {'qcp_p_vwmul_vx_i16m2': (256, lambda i: i - 128), 'qcp_p_vand_vx_i8m1': (256, lambda i: i - 128),
        'qcp_p_vsll_vx_i8m1': (40, lambda i: i)}


def ncases(N):
    return min(700, max(80, 40000 // N))


def make_cases(vlen, seed, only=None):
    g = Gen(vlen, seed)
    r = g.r
    cases = []
    P = len(SPECIAL_F32)
    for n in sorted(OPS):
        spec = OPS[n]
        sh = spec['shape']
        if only is not None and n not in only:
            continue
        if sh == 'copy' and n not in COPY_SOURCES:
            continue
        if sh == 'vget' and 'u32m2x' not in n:
            continue
        ret, nm, ps = parse_sig(SIGS[n])
        if sh == 'vsetvlmax':
            cases.append(dict(op=n, avl=0))
            continue
        if sh == 'lseg6':
            N6 = vlen // 32
            for c in range(700):
                vl = (c % (N6 + 1)) if c < N6 + 1 else r.randrange(0, N6 + 1)
                kidx = r.randrange(0, 6)
                nmem = kidx + 6 * vl + r.randrange(0, 5)
                cases.append(dict(op=n, vl=vl, k=kidx, N=N6, mem=[(g.f32(c % 5) if r.random() < 0.7 else r.getrandbits(32)) for _ in range(nmem)]))
            continue
        if sh == 'vsetvl':
            e, m = spec['sew'], spec['lmul']
            N = vlen * m // e
            avls = list(range(0, 4 * N + 8)) +[r.randrange(1, 8 * N) for _ in range(100)] + \
                   [1000, 4096, 1 << 20, 1 << 31, (1 << 32) - 1, 1 << 32, 1 << 40, 1 << 62, (1 << 63) - 1, 1 << 63, (1 << 64) - 1]
            for a in avls:
                cases.append(dict(op=n, avl=a))
            continue
        if sh in ('sstore','strided','sseg','undefined'):
            cases.extend(make_v16_mem_cases(n,spec,ps,vlen,g)); continue
        if sh in V17:
            cases.extend(make_v17_cases(n, spec, ps, vlen, g)); continue
        dest = ps[0] if ret == 'void' and ps[0]['ptr'] and is_reg(ps[0]['ctype']) else None
        # lane count: the destination (or the main source for stores/reductions)
        main = dest['ctype'] if dest else (ps[1]['ctype'] if sh == 'store' else ps[0]['ctype'])
        N = reg_info(main, vlen)[2]
        if sh == 'red' or sh == 'fred':
            N = reg_info(ps[1]['ctype'], vlen)[2]
        K = ncases(N)
        if n in EXH8:
            K = max(K, ((256 + N - 1) // N) * EXH8[n][0])
        for c in range(K):
            if sh == 'vsetvl':
                continue
            # vector length: sweep 0..N first, then random
            if sh in ('red', 'fred'):
                vl = (c % (N + 1)) if c < N + 1 else r.randrange(0, N + 1)
                if sh == 'fred':
                    vl = r.choice([1, 2, N - 1, N, N + 1, 2 * N - 1, 2 * N, 2 * N + 5, 3 * N + 7, r.randrange(1, 4 * N)] + [r.randrange(1, 3 * N)])
                vl = max(vl, 1)
            elif sh in ('xs', 'fs'):
                vl = 0
            elif sh in ('whole','vset','vget'):
                vl = 0
            else:
                vl = (c % (N + 1)) if c < N + 1 else r.randrange(0, N + 1)
            if n in EXH8 and c > N:
                vl = N
            case = dict(op=n, vl=vl, regs=[], scalars=[], N=N)
            fmode = c % 5
            if sh in ('load', 'gather', 'store'):
                mp, sz, et = MEM[ps[1]['ctype']] if sh == 'load' else (MEM[ps[0]['ctype']] if sh == 'store' else MEM['uint8_t'])
                if sh == 'load':
                    kidx = r.randrange(0, 6)
                    nmem = kidx + vl + r.randrange(0, 5)
                    elty = ps[1]['ctype']
                    if sz == 4 and elty in ('int32_t', 'int'):
                        mem = [((g.lane('i', 32, 0, 0, 0, 0) + 2**31) % 2**32) - 2**31 for _ in range(nmem)]
                    elif sz == 4:
                        mem = [(g.f32(fmode) if r.random() < 0.7 else r.getrandbits(32)) for _ in range(nmem)]
                    elif 'unsigned' in elty or 'uint8' in elty:
                        mem = [g.lane('i', 8, 0, 0, 0, 0) for _ in range(nmem)]
                    else:
                        mem = [(g.lane('i', 8, 0, 0, 0, 0) + 128) % 256 - 128 for _ in range(nmem)]
                    case.update(k=kidx, mem=mem)
                elif sh == 'gather':
                    kidx = r.randrange(0, 5)
                    nmem = kidx + 256 + r.randrange(0, 4)
                    mem = [r.getrandbits(8) for _ in range(nmem)]
                    idx = [r.choice([0, 255, 128, 127, r.getrandbits(8), r.getrandbits(8)]) for _ in range(N)]
                    case.update(k=kidx, mem=mem, regs=[idx])
                else:
                    m = vl + r.randrange(0, 6)
                    sew_r = {'float': 32, 'int8_t': 8, 'uint8_t': 8, 'uint32_t': 32, 'uint16_t':16, 'int32_t':32, 'int':32, 'uint64_t':64}[ps[0]['ctype']]
                    reg = [(g.f32(fmode) if sew_r == 32 else g.lane('i', sew_r, 0, 0, 0, 0)) for _ in range(N)]
                    case.update(m=m, regs=[reg])
                cases.append(case)
                continue
            for p in ps[(1 if dest else 0):]:
                if p['ptr'] and is_reg(p['ctype']):
                    ct = p['ctype']
                    Np = reg_info(ct, vlen)[2]
                    cell = reg_info(ct, vlen)[0]
                    sew = {'unsigned char': 8, 'unsigned short': 16, 'unsigned int': 32, 'unsigned long long': 64}[cell]
                    if ct in MASKS or ct.startswith('vbool'):
                        lanes = [r.randrange(2) for _ in range(Np)]
                    elif 'float' in ct:
                        if len(case['regs']) < 2:
                            idx0 = c * Np
                            lanes = []
                            for j in range(Np):
                                t = idx0 + j
                                lanes.append(SPECIAL_F32[t % P] if len(case['regs']) == 0 else SPECIAL_F32[(t // P + t) % P])
                            # mix in random patterns
                            lanes = [x if r.random() < 0.8 else g.f32(r.randrange(4)) for x in lanes]
                        else:
                            lanes = [g.f32(r.randrange(4)) for _ in range(Np)]
                    else:
                        lanes = [g.lane('i', sew, 0, 0, 0, 0) for _ in range(Np)]
                        if n == 'qcp_p_vrgather_vv_f32m2':
                            pass
                    if n == 'qcp_p_vrgather_vv_f32m2' and 'uint32' in ct:
                        lanes = [r.choice([0, 1, N - 1, N, N + 1, 0xffffffff, 0x80000000, r.randrange(0, 2 * N), r.randrange(0, N)]) for _ in range(Np)]
                    case['regs'].append(lanes)
                elif p is ps[-1] and p['ctype'] == 'size_t' and sh != 'vget':
                    pass
                else:
                    ct = p['ctype']
                    if ct == 'float':
                        case['scalars'].append(g.f32(r.randrange(4)))
                    elif ct == 'int':
                        case['scalars'].append(r.choice([0, 1, -1, 127, -128, 255, 2**31 - 1, -2**31, r.randrange(-2**31, 2**31), r.randrange(-300, 300)]))
                    elif ct == 'signed char':
                        case['scalars'].append(r.choice([0, 1, -1, 127, -128, -127, 126, 16, -16, r.randrange(-128, 128)]))
                    elif ct in ('short','unsigned short','unsigned char'):
                        bits=8 if ct=='unsigned char' else 16
                        val=r.choice(SPECIAL_I[bits]+[r.getrandbits(bits)])
                        if ct=='short' and val>=32768: val-=65536
                        case['scalars'].append(val)
                    elif ct == 'unsigned int':
                        case['scalars'].append(r.choice([0, 1, 0x80000000, 0xffffffff, 0x7fffffff, 0xff, r.getrandbits(32)]))
                    elif ct == 'size_t':
                        if n.startswith('qcp_p_vnclip'):
                            pass
                        case['scalars'].append(r.choice([0, 1, 5, 23, 31, 32, 33, 63, 64, 65, 100, r.randrange(0, 70)]))
                    else:
                        raise ValueError(ct)
            if n in EXH8:      # exhaustive over (lane value, scalar value) for the 8-bit operations
                per = (256 + N - 1) // N
                idx, sc_i = c % per, c // per
                case['regs'][0] = [(idx * N + j) % 256 for j in range(N)]
                case['scalars'] = [EXH8[n][1](sc_i)]
            if 'vnclip' in n:
                case['scalars'] = [(c // 4) % 70 if 'general' in spec['fn'] else 0, c % 4]     # shift 0, vxrm 0..3 (the contract's domain)
            if 'vsmul' in n: case['scalars'][-1]=c % 4
            if sh == 'mu': case['regs'][3]=list(case['regs'][1])
            if sh == 'vset': case['scalars']=[c%2]
            if n in ('qcp_p_vreinterpret_v_u32m8_u8m8', 'qcp_p_vreinterpret_v_u32m2_u8m2'):      # v1.7.0: byte-order discriminators, all-zero / all-one, one-hot bytes
                pat = c % 8
                if pat == 0: case['regs'][0] = [0] * len(case['regs'][0])
                elif pat == 1: case['regs'][0] = [0xFFFFFFFF] * len(case['regs'][0])
                elif pat == 2: case['regs'][0] = [0x01020304] * len(case['regs'][0])
                elif pat == 3: case['regs'][0] = [0x04030201 ^ (j << 28) for j in range(len(case['regs'][0]))]
                elif pat == 4: case['regs'][0] = [1 << (8 * (j % 4)) for j in range(len(case['regs'][0]))]
            if n in ('qcp_p_vreinterpret_v_u32m8_u8m8', 'qcp_p_vreinterpret_v_u32m2_u8m2'):      # v1.7.0: byte-order discriminators, all-zero / all-one, one-hot bytes
                pat = c % 8
                if pat == 0: case['regs'][0] = [0] * len(case['regs'][0])
                elif pat == 1: case['regs'][0] = [0xFFFFFFFF] * len(case['regs'][0])
                elif pat == 2: case['regs'][0] = [0x01020304] * len(case['regs'][0])
                elif pat == 3: case['regs'][0] = [0x04030201 ^ (j << 28) for j in range(len(case['regs'][0]))]
                elif pat == 4: case['regs'][0] = [1 << (8 * (j % 4)) for j in range(len(case['regs'][0]))]
            if sh == 'vget': case['scalars']=[c%int(re.search(r'x([234])',n)[1])]
            if sh == 'cmpself' and c % 2 == 1:
                case['regs'][1] = list(case['regs'][0])      # the contract's use: v compared with itself (the other half: distinct operands)
            if sh == 'tu':
                case['regs'][1] = list(case['regs'][0])      # contract: qcp_a0 == qcp_a1 (accumulate in place)
            cases.append(case)
    return cases


def SZ_OF_LOAD(n):
    ps = parse_sig(SIGS[n])[2]
    return 8 * MEM[ps[1]['ctype']][1]


def case_line(c):
    n = c['op']
    sh = OPS[n]['shape']
    if sh == 'vsetvl':
        return '%s %d' % (n, c['avl'])
    if sh == 'vsetvlmax':
        return n
    if sh in ('sstore','strided','sseg','undefined'): return v16_mem_line(c)
    if sh in V17: return v17_line(c)
    if sh == 'lseg6':
        return '%s %d %d %d %s' % (n, c['vl'], c['k'], len(c['mem']), ' '.join(str(x & 0xffffffff) for x in c['mem']))
    if sh == 'load':
        w = SZ_OF_LOAD(n)
        return '%s %d %d %d %s' % (n, c['vl'], c['k'], len(c['mem']), ' '.join(str(x & ((1 << w) - 1)) for x in c['mem']))
    if sh == 'gather':
        return '%s %d %d %d %s %s' % (n, c['vl'], c['k'], len(c['mem']), ' '.join(map(str, c['mem'])), ' '.join(map(str, c['regs'][0])))
    if sh == 'store':
        return '%s %d %d %s' % (n, c['vl'], c['m'], ' '.join(str(x & (0xffffffffffffffff if 'uint64_t' in SIGS[n] else 0xffffffff)) if x >= 0 else str(x & 0xff) for x in c['regs'][0]))
    ret, nm, ps = parse_sig(SIGS[n])
    dest = ps[0] if ret == 'void' and ps[0]['ptr'] and is_reg(ps[0]['ctype']) else None
    toks = [str(c['vl'])]
    ri = si = 0
    for p in ps[(1 if dest else 0):]:
        if p['ptr'] and is_reg(p['ctype']):
            toks += [str(x) for x in c['regs'][ri]]; ri += 1
        elif p is ps[-1] and p['ctype'] == 'size_t' and sh != 'vget':
            pass
        else:
            toks.append(str(c['scalars'][si])); si += 1
    return '%s %s' % (n, ' '.join(toks))


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'c':
        os.makedirs(sys.argv[2], exist_ok=True)
        open(os.path.join(sys.argv[2], 'rvv_dt.c'), 'w').write(gen_c())
    elif mode == 'cases':
        vlen, seed, out = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
        os.makedirs(out, exist_ok=True)
        cs = make_cases(vlen, seed)
        open(os.path.join(out, 'cases.txt'), 'w').write('\n'.join(case_line(c) for c in cs) + '\n')
        json.dump(cs, open(os.path.join(out, 'cases.json'), 'w'))
        print(len(cs), 'cases')
