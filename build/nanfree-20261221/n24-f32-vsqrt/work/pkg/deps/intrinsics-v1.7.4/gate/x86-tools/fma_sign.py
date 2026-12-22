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
res = collections.defaultdict(collections.Counter)
for k in D['gcc_O2']:
    op, a, b, c = k
    ops = [a, b, c]
    for bn in builds:
        r = D[bn][k]
        if not isnan(r):
            continue
        for i, x in enumerate(ops):
            if isnan(x) and r in (q(x), q(x) ^ 0x80000000):
                flip = (r != q(x))
                # only count when the NaN operand has distinct quiet payload from the others (unambiguous)
                others = [q(y) for j, y in enumerate(ops) if j != i and isnan(y)]
                if r not in others and (q(x) ^ 0x80000000) not in others:
                    res[(op, bn, 'operand%d' % i)]['flipped' if flip else 'kept'] += 1
for k in sorted(res):
    print(k, dict(res[k]))
