"""What NaN results do the real FMA intrinsics give, across gcc/clang -O0/-O2?  Tests the hypothesis
  result in {quiet(x) : x NaN among the operands (sign possibly flipped for fmsub/fnmadd)}  or 0xFFC00000 (no NaN operand)."""
import collections
isnan = lambda z: (z & 0x7F800000) == 0x7F800000 and (z & 0x7FFFFF) != 0
q = lambda z: z | 0x400000
builds = ['gcc_O0', 'gcc_O2', 'clang_O0', 'clang_O2']
D = {}
for b in builds:
    d = {}
    for l in open('hw/out_%s.txt' % b):
        p = l.split()
        if p[0] in ('fmadd', 'fmsub', 'fnmadd'):
            d[(p[0], int(p[1], 16), int(p[2], 16), int(p[3], 16))] = int(p[4], 16)
    D[b] = d
rep = collections.defaultdict(collections.Counter)
bad = collections.defaultdict(list)
for k in D['gcc_O2']:
    op, a, b, c = k
    ops = [a, b, c]
    nans = [x for x in ops if isnan(x)]
    for bn in builds:
        r = D[bn][k]
        if not isnan(r):
            continue
        if nans:
            allowed = set()
            for x in nans:
                allowed.add(q(x)); allowed.add(q(x) ^ 0x80000000)
            ok = r in allowed
            tag = 'nan-in'
        else:
            ok = (r == 0xFFC00000)
            tag = 'invalid-op'
        rep[(op, bn, tag)][ok] += 1
        if not ok and len(bad[(op, bn, tag)]) < 3:
            bad[(op, bn, tag)].append((hex(a), hex(b), hex(c), hex(r)))
for k in sorted(rep):
    print(k, dict(rep[k]), bad.get(k, ''))
# for which NaN operand wins (no sign flip)? first / second / third, per build, with exactly two NaN operands of different payload
print('--- priority when 2+ NaN operands with distinct payloads (fmadd)')
pri = collections.defaultdict(collections.Counter)
for k in D['gcc_O2']:
    op, a, b, c = k
    if op != 'fmadd':
        continue
    ops = [a, b, c]
    idx = [i for i, x in enumerate(ops) if isnan(x)]
    if len(idx) >= 2 and len(set(q(ops[i]) for i in idx)) == len(idx):
        for bn in builds:
            r = D[bn][k]
            w = [i for i in idx if q(ops[i]) == r]
            pri[(bn, tuple(idx))][tuple(w)] += 1
for k in sorted(pri):
    print(k, dict(pri[k]))
