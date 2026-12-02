"""Check the SDM first-source NaN rule on the real add/sub/mul/div/sqrt results (all four builds)."""
import collections, math, struct
isnan = lambda z: (z & 0x7F800000) == 0x7F800000 and (z & 0x7FFFFF) != 0
q = lambda z: z | 0x400000
f = lambda z: struct.unpack('<f', struct.pack('<I', z))[0]
builds = ['gcc_O0', 'gcc_O2', 'clang_O0', 'clang_O2']
rep = collections.defaultdict(collections.Counter)
for bn in builds:
    for l in open('hw/out_%s.txt' % bn):
        p = l.split()
        op = p[0]
        if op not in ('add', 'sub', 'mul', 'div', 'add128', 'sub128', 'mul128'):
            continue
        a, b, r = int(p[1], 16), int(p[2], 16), int(p[4], 16)
        if isnan(a): exp = {q(a)}
        elif isnan(b): exp = {q(b)}
        else: exp = None
        if isnan(a) and isnan(b) and op in ('add', 'mul', 'add128', 'mul128'):
            exp = {q(a), q(b)}  # commutative: compiler may swap
        if exp is not None:
            rep[(bn, op, 'nan-in')][r in exp] += 1
        else:
            # no NaN input: NaN result only from invalid op -> default NaN 0xFFC00000
            if isnan(r):
                rep[(bn, op, 'invalid')][r == 0xFFC00000] += 1
for k in sorted(rep):
    print(k, dict(rep[k]))
