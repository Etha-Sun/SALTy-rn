#!/usr/bin/env python3
"""Compare the packages' own contract functions (scratch/probe/<pkg>.raw) with the real hardware grid
(hw/out_<build>.txt).  Classes per row: EXACT / NAN-CLASS (both NaN, bits differ) / MISMATCH (anything else)."""
import re, sys, json, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from probe_gen import PK, SPEC, IV

isnan = lambda z: (z & 0x7F800000) == 0x7F800000 and (z & 0x7FFFFF) != 0
BUILD = sys.argv[1] if len(sys.argv) > 1 else 'gcc_O2'

hw = {}
for l in open('hw/out_%s.txt' % BUILD):
    p = l.split()
    hw[(p[0], int(p[1], 16), int(p[2], 16), int(p[3], 16))] = int(p[4], 16)

result = {}
examples = {}
for pk, (nss, imp, ops) in PK.items():
    raw = open('scratch/probe/%s.raw' % pk).read()
    segs = re.split(r'=\s*900000001\s*\n\s*:\s*Z', raw)[1:]
    if len(segs) != len(ops):
        print(pk, 'SEGMENTS', len(segs), 'ops', len(ops), raw[:200].replace('\n', ' '))
        continue
    for (op, e), seg in zip(ops.items(), segs):
        ms = re.findall(r'=\s*\[(.*?)\]\s*:', seg, re.S)
        if not ms:
            print(pk, op, 'NOPARSE', seg[:200])
            continue
        vals = [int(x) for m in ms for x in re.findall(r'-?\d+', m)]
        cnt = collections.Counter()
        ex = collections.defaultdict(list)
        if op == 'cvtepi32_ps':
            keys = [(op, v & 0xFFFFFFFF, 0, 0) for v in IV]
        elif op in ('fmadd', 'fmsub', 'fnmadd'):
            keys = [(op, a, b, c) for a in SPEC for b in SPEC for c in SPEC]
        elif op == 'sqrt':
            keys = [(op, a, b, 0) for a in SPEC for b in [0x7FC00000][:1]]
            keys = [(op, a, SPEC[0], 0) for a in SPEC]  # hw grid has b varying; use b = SPEC[0]? see below
        else:
            keys = [(op, a, b, 0) for a in SPEC for b in SPEC]
        if op == 'sqrt':
            # hardware sqrt rows are per (a,b) but ignore b: take b = first SPEC value (0)
            keys = [(op, a, SPEC[0], 0) for a in SPEC]
        if len(vals) != len(keys):
            print(pk, op, 'LEN', len(vals), len(keys))
            continue
        for k, v in zip(keys, vals):
            v &= 0xFFFFFFFF
            h = hw[k]
            if v == h: c = 'EXACT'
            elif isnan(v) and isnan(h): c = 'NAN-CLASS'
            else: c = 'MISMATCH'
            cnt[c] += 1
            if c != 'EXACT' and len(ex[c]) < 4: ex[c].append((['%08x' % x for x in k[1:]], '%08x' % h, '%08x' % v))
        result[(pk, op)] = dict(cnt)
        examples[(pk, op)] = dict(ex)
for (pk, op), c in sorted(result.items()):
    print('%-4s %-12s %s' % (pk, op, c))
    for cls, exs in examples[(pk, op)].items():
        for e in exs[:2]:
            print('        %-10s inputs=%s hw=%s contract=%s' % (cls, e[0], e[1], e[2]))
json.dump({'%s/%s' % k: v for k, v in result.items()}, open('logs/probe_cmp_%s.json' % BUILD, 'w'), indent=1)
