#!/usr/bin/env python3
"""Generate and run Coq probes that evaluate each approved package's OWN x86 lane/list functions (vm_compute) on the
special-value grid of hw/hw_f32.c, writing scratch/probe/<pkg>.out as lines '<op> <a> <b> <c> <r>' (hex) so that
probe_cmp.py can compare them with the real hardware output."""
import os, subprocess, sys, re, json
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
SPEC = [0x00000000, 0x80000000, 0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC00000, 0x7F800001, 0xFF800001, 0x7FFFFFFF, 0xFFFFFFFF,
        0x7FC12345, 0xFFC12345, 0x7F812345, 0xFF812345, 0x7FA00000, 0xFFA00000, 0x00000001, 0x80000001, 0x007FFFFF, 0x807FFFFF,
        0x00400000, 0x80400000, 0x00800000, 0x80800000, 0x7F7FFFFF, 0xFF7FFFFF, 0x3F800000, 0xBF800000, 0x40000000, 0xC0000000,
        0x3F000000, 0x40400000, 0x4B000000, 0x4B800000, 0x3F7FFFFF, 0x3F800001]
IV = [0, 1, -1, 127, -128, 255, 16777216, 16777217, 16777219, 33554433, 2147483647, -2147483648, 1000000007, -1000000007]

R8 = lambda v: '(repeat %s 8)' % v
R4 = lambda v: '(repeat %s 4)' % v
# per package: (namespaces/imports, {op: 'Coq expression of a b c (lane 0 result)'}, namespaces for -Q)
def bin8(f): return 'Znth 0 (%s %s %s) 0' % (f, R8('a'), R8('b'))
def bin4(f): return 'Znth 0 (%s %s %s) 0' % (f, R4('a'), R4('b'))
def tri8(f): return 'Znth 0 (%s %s %s %s) 0' % (f, R8('a'), R8('b'), R8('c'))
def un8(f): return 'Znth 0 (%s %s) 0' % (f, R8('a'))

PK = {
 'W02': (['X86Lanes'], 'From X86Lanes Require Import LaneBase AvxLanes AvxLists.', {'mul': bin8('avx_mul_list')}),
 'W10': (['SigLanes'], 'From SigLanes Require Import LaneBase AvxLanes AvxLists.',
         {'add': bin8('avx_add_list'), 'sub': bin8('avx_sub_list'), 'mul': bin8('avx_mul_list'), 'div': bin8('avx_div_list'),
          'cmplt': bin8('avx_cmp_lt_os_list'), 'or': bin8('avx_or_list'), 'andnot': bin8('avx_andnot_list')}),
 'W24': (['X86Lanes'], 'From X86Lanes Require Import LaneBase AvxLanes AvxLists.', {'sqrt': 'Znth 0 (avx_sqrt_list %s) 0' % R8('a')}),
 'W27': (['X86Lanes'], 'From X86Lanes Require Import LaneBase AvxLanes AvxLists.',
         {'mul': bin8('avx_mul256_list'), 'mul128': bin4('avx_mul128_list'), 'add128': bin4('avx_add128_list'),
          'sub128': bin4('avx_sub128_list'), 'fmadd': tri8('avx_fmadd256_list'), 'fnmadd': tri8('avx_fnmadd256_list'),
          'sqrt': 'Znth 0 (avx_sqrt_list %s) 0' % R8('a')}),
 'W15': (['AvxX'], 'From AvxX Require Import LaneBase AvxLanes AvxLists.',
         {'and': bin8('avx_and_list'), 'or': bin8('avx_or_list')}),
 'W09': (['VektoAvx2'], 'From VektoAvx2 Require Import Lanes.',
         {'sub': bin8('xv_sub'), 'mul': bin8('xv_mul'), 'max': bin8('xv_max'), 'fmadd': tri8('xv_fmadd'), 'fmsub': tri8('xv_fmsub')}),
 'W16': (['VcvtLanes'], 'From VcvtLanes Require Import LaneBase LaneLists FpCompute AvxLanes.',
         {'mul': bin8('avx_mul_list')}),  # cvtepi32_ps: fp32_of_Z = fp32_of_real (IZR z) is not vm_computable (phase 2)
 'W21': (['RmaxF32', 'X86Lanes'], 'From X86Lanes Require Import AvxLists.',
         {'max': bin8('avx_max256_list'), 'max128': bin4('avx_max128_list')}),
 'W07': (['PreluSpec', 'X86Contracts'], 'From X86Contracts Require Import X86Lanes X86Lists.',
         {'add': bin8('x86_add_ps_list'), 'mul': bin8('x86_mul_ps_list'), 'min': bin8('x86_min_ps_list'),
          'max': bin8('x86_max_ps_list')}),
 'W08': (['IbSpec', 'IbSseLib'], 'From IbSseLib Require Import SseLanes.',
         {'add128': bin4('sse_add_lanes'), 'sub128': bin4('sse_sub_lanes'), 'mul128': bin4('sse_mul_lanes')}),
}


def gen(pk):
    nss, imp, ops = PK[pk]
    t = ['From Coq Require Import ZArith List.', 'From AUXLib Require Import ListLib.', 'Import ListNotations.', imp, 'Local Open Scope Z_scope.',
         'Definition SPEC : list Z := [%s].' % '; '.join(str(x) for x in SPEC),
         'Definition IV : list Z := [%s].' % '; '.join('(%d)' % x for x in IV),
         'Definition g1 (f : Z -> Z) : list Z := map f SPEC.',
         'Definition g2 (f : Z -> Z -> Z) : list Z := flat_map (fun a => map (fun b => f a b) SPEC) SPEC.',
         'Definition g3 (f : Z -> Z -> Z -> Z) : list Z := flat_map (fun a => flat_map (fun b => map (fun c => f a b c) SPEC) SPEC) SPEC.']
    for op, e in ops.items():
        t.append('Compute 900000001.')
        if op == 'cvtepi32_ps':
            t.append('Compute (map (fun a => %s) IV).' % e)
        elif 'c' in re.findall(r'\b[abc]\b', e) and ' c' in e or op in ('fmadd', 'fmsub', 'fnmadd'):
            for a0 in SPEC:
                t.append('Compute (flat_map (fun b => map (fun c => let a := %d in %s) SPEC) SPEC).' % (a0, e))
        elif op in ('sqrt',):
            t.append('Compute (g1 (fun a => %s)).' % e)
        else:
            t.append('Compute (g2 (fun a b => %s)).' % e)
    return '\n'.join(t) + '\n'


def run(pk):
    nss = PK[pk][0]
    d = os.path.join(HERE, 'scratch', 'probe')
    os.makedirs(d, exist_ok=True)
    f = os.path.join(d, pk + '.v')
    open(f, 'w').write(gen(pk))
    qs = []
    for ns in nss:
        qs += ['-Q', os.path.join(HERE, 'scratch', 'orig', pk, ns), ns]
    out = open(os.path.join(d, pk + '.raw'), 'w')
    r = subprocess.run([ENV] + FL + qs + [f], stdout=out, stderr=subprocess.STDOUT, timeout=3000)
    return pk, r.returncode


if __name__ == '__main__':
    which = sys.argv[1:] or list(PK)
    with ThreadPoolExecutor(8) as ex:
        for r in ex.map(run, which):
            print(*r)
