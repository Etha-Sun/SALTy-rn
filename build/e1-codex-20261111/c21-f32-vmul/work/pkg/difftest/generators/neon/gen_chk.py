#!/usr/bin/env python3
"""Turn the harness outputs of -O0 and -O2 into one Coq checking file per intrinsic (data + model evaluation by vm_compute).
usage: gen_chk.py <dt_O0.out> <dt_O2.out> <outdir>
Each Chk_<op>.v proves   forallb chk dt = true   where chk compares the NeonLib function with BOTH hardware outputs, bit for bit."""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from neon_table import *

def read(p):
    ops = collections.OrderedDict()
    lines = open(p).read().split('\n')
    assert lines[0] == 'FPCR 0', 'FPCR is not 0: ' + lines[0]
    for l in lines[1:]:
        if not l.strip(): continue
        a, b = l.split(' |')
        t = a.split()
        ops.setdefault(t[0], []).append((int(t[1]), [int(x) for x in t[2:]], [int(x) for x in b.split()]))
    return ops

def Z(l): return '[' + '; '.join(str(x) for x in l) + ']'

def rtinfo(a):
    p = a.split(':')
    if p[0] == 'R': return ('R', RT[p[1]][1], RT[p[1]][2], p[1])
    if p[0] == 'S': return ('S', 1, 32 if p[1] in ('f32', 'i32', 'u32') else 16 if p[1] in ('i16', 'u16') else 8, p[1])
    return ('I',)

SENT = {'f32': 1431655765, 's8': 85, 'u8': 85, 'i32': 1431655765, 'u32': 1431655765, 'u16': 85}
CONVIN = {'f32': '(map of32 L)', 's8': '(map s8 L)', 'u8': 'L', 'i32': '(map s32 L)', 'u32': 'L', 'u16': 'L'}
CONVOUT = {'f32': 'map bits32', 's8': 'map w8', 'u8': '(fun x => x)', 'u32': '(fun x => x)', 'i32': 'map w32', 'u16': '(fun x => x)'}

def model_ok(o):
    """Coq text of `ok imm i out : bool`"""
    nm = o['name']
    if o['kind'] == 'tupleset':
        return 'Definition ok (imm : Z) (i o : list Z) : bool := let X := firstn 4 i in let V := skipn 4 i in leqb o (n_tuple_set_uint32x2x2_t X V imm ++ V).'
    if o['kind'] == 'pure':
        infos = [rtinfo(a) for a in o['args']]
        lets, call, pos = [], [], 0
        for k, inf in enumerate(infos):
            if inf[0] == 'I': call.append('imm'); continue
            n = inf[1]
            lets.append('let a%d := firstn %d (skipn %d i) in' % (k, n, pos)); pos += n
            if inf[0] == 'R': call.append('a%d' % k)
            else: call.append('(of32 (hd 0 a%d))' % k if inf[3] == 'f32' else '(hd 0 a%d)' % k)
        model = '%s %s' % (o['coq'], ' '.join(call))
        rk, rv = o['ret'].split(':')
        if rk == 'R':
            n = RT[rv][1]; mdl = model; ret_n = n
        else:
            ret_n = 1
            mdl = '[%s]' % (model if rv == 'f32' else 'w%d (%s)' % (8 if rv in ('i8', 'u8') else 32 if rv in ('i32', 'u32') else 16, model))
        if o.get('rel'):
            a = ['a%d' % k for k in range(len(infos))]
            if nm in ('vmulq_f32', 'vmulq_f32'):
                rel = lambda r: 'relb_comm %s a0 a1 %s' % (o['coq'], r)
            elif nm == 'vfmaq_f32': rel = lambda r: 'relb_fma a0 a1 a2 %s' % r
            elif nm == 'vfmsq_f32': rel = lambda r: 'relb_fms a0 a1 a2 %s' % r
            elif nm in ('vfmaq_laneq_f32', 'vfmaq_lane_f32'): rel = lambda r: 'relb_fma_laneq a0 a1 a2 imm %s' % r
            elif nm == 'vmlaq_f32': rel = lambda r: 'relb_mla a0 a1 a2 %s' % r
            else: rel = lambda r: 'relb_mls a0 a1 a2 %s' % r
            if o.get('noswap'):
                body = ('leqb (firstn %d o) (%s) && %s' % (ret_n, mdl, rel('(skipn %d o)' % ret_n)))
            else:
                body = ('leqb (firstn %d o) (%s) && %s && %s' % (ret_n, mdl, rel('(firstn %d (skipn %d o))' % (ret_n, ret_n)), rel('(skipn %d o)' % (2 * ret_n))))
        elif o.get('rel') and False:
            pass
        elif o.get('swapcheck'):
            body = 'leqb (firstn %d o) (%s) && leqb (skipn %d o) (%s)' % (ret_n, mdl, ret_n, mdl)
        else:
            body = 'leqb o (%s)' % mdl
        return 'Definition ok (imm : Z) (i : list Z) (o : list Z) : bool :=\n  %s\n  %s.' % (' '.join(lets), body)
    mt = o['mt']
    if o['kind'] == 'load':
        N = o['N']
        win = 'win_get off %d %s' % (N, CONVIN[mt].replace('L', 'L'))
        return ('Definition ok (imm : Z) (i : list Z) (o : list Z) : bool :=\n  let off := hd 0 i in let L := tl i in\n  leqb o (%s (%s)).' %
                (o['coq'], 'win_get off %d %s' % (N, CONVIN[mt])))
    if o['kind'] == 'store':
        N = o['N']
        return ('Definition ok (imm : Z) (i : list Z) (o : list Z) : bool :=\n  let off := hd 0 i in let L := tl i in\n'
                '  leqb o (repeat %d (Z.to_nat off) ++ (%s) (%s L) ++ repeat %d (Z.to_nat (24 - off - %d))).' % (SENT[mt], CONVOUT[mt], o['coq'], SENT[mt], N))
    if o['kind'] == 'ldpart':
        X = 'of32 (nth (Z.to_nat k) L 0)' if o['mt'] == 'f32' else 'nth (Z.to_nat k) L 0'
        return ('Definition ok (imm : Z) (i : list Z) (o : list Z) : bool :=\n  let off := hd 0 i in let mask := hd 0 (tl i) in let L := firstn 16 (tl (tl i)) in\n'
                '  relb_ld1q%s_mix off (ngen 16 (fun k => if Z.testbit mask k then Some (%s) else None)) o.' % ('' if o['mt'] == 'f32' else '_u32', X))
    if o['kind'] == 'ldlane':
        return ('Definition ok (imm : Z) (i : list Z) (o : list Z) : bool :=\n  let off := hd 0 i in let L := firstn 16 (tl i) in let X := skipn 16 (tl i) in\n'
                '  leqb o (%s (win_get off %d %s) X imm).' % (o['coq'], 2 if nm == 'vld2_lane_u32' else 1, '(map of32 L)' if mt == 'f32' else 'L'))
    # lstore
    nb = o['nb']
    return ('Definition ok (imm : Z) (i : list Z) (o : list Z) : bool :=\n  let off := hd 0 i in let L := tl i in\n'
            '  leqb o (repeat %d (Z.to_nat off) ++ (%s) (%s L imm) ++ repeat %d (Z.to_nat (24 - off - %d))).' % (SENT[mt], CONVOUT[mt], o['coq'], SENT[mt], nb))

def expected_cases(o, nr=700):
    kind = o['kind']
    if kind == 'tupleset': return 2*(196+nr)
    if kind == 'pure':
        infos = [rtinfo(a) for a in o['args']]
        isf = any(a.startswith('R:') and RT[a.split(':')[1]][3] or a == 'S:f32' for a in o['args']) or o['ret'].startswith('R:') and RT[o['ret'][2:]][3]
        total = (50 if isf else 14)**2 + nr
        imms = [a for a in o['args'] if a.startswith('I:')]
        if imms:
            _, lo, hi = imms[0].split(':'); nimm = int(hi)-int(lo)+1
            total = max(120, total//nimm)*nimm
        return total*(2 if o.get('alias') else 1) + len(o.get('lit', []))
    if kind == 'load': return 300 + nr//4
    if kind == 'store': return 300 + nr//2
    if kind == 'ldpart': return 400 + nr//2
    if kind == 'ldlane': return (150 + nr//4)*o['lanes']
    return (100 + nr//4)*o['lanes']

def main(p0, p2, outdir):
    d0, d2 = read(p0), read(p2)
    os.makedirs(outdir, exist_ok=True)
    manifest = []
    for o in OPS:
        n = o['name']
        a, b = d0[n], d2[n]
        assert len(a) == len(b) == expected_cases(o), ('incomplete data', n, len(a), len(b), expected_cases(o))
        rows = []
        for x, y in zip(a, b):
            assert x[0] == y[0] and x[1] == y[1], 'input mismatch between O0 and O2 for ' + n
            rows.append('(%d, %s, %s, %s)' % (x[0], Z(x[1]), Z(x[2]), Z(y[2])))
        txt = ['(* GENERATED by gen/gen_chk.py -- differential test data (real AArch64 instructions via qemu-aarch64, -O0 and -O2) *)',
               'From Coq Require Import ZArith List Bool.', 'From SimpleC.SL Require Import FloatLib.', 'From NeonLib Require Import NeonLib.', 'Import ListNotations.', 'Local Open Scope Z_scope.', '',
               model_ok(o), '',
               'Definition dt : list (Z * list Z * list Z * list Z) := [', '  ' + ';\n  '.join(rows), '].', '',
               'Definition chk (t : Z * list Z * list Z * list Z) : bool := let \'(imm, i, o0, o2) := t in ok imm i o0 && ok imm i o2.',
               'Lemma all_ok : forallb chk dt = true.', 'Proof. vm_compute. reflexivity. Qed.', '',
               'Definition ncases : Z := %d.' % len(rows), 'Print Assumptions all_ok.']
        open(os.path.join(outdir, 'Chk_%s.v' % n), 'w').write('\n'.join(txt) + '\n')
        manifest.append((n, len(rows)))
    open(os.path.join(outdir, 'manifest.txt'), 'w').write('\n'.join('%s %d' % m for m in manifest) + '\n')
    print('wrote', len(manifest), 'files,', sum(m[1] for m in manifest), 'cases (each checked against -O0 and -O2)')

main(*sys.argv[1:4])
