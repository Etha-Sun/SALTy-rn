import sys, collections
files = ['gcc_O0', 'gcc_O2', 'clang_O0', 'clang_O2']
D = {}
for f in files:
    d = {}
    for l in open('hw/out_%s.txt' % f):
        p = l.split()
        d[tuple(p[:4])] = p[4]
    D[f] = d
keys = list(D['gcc_O2'])
diff = collections.defaultdict(list)
for k in keys:
    vals = [D[f][k] for f in files]
    if len(set(vals)) > 1:
        diff[k[0]].append((k, vals))
print('builds:', files)
for op, rows in diff.items():
    print(op, len(rows), 'rows differ among builds')
    for k, v in rows[:6]:
        print('   ', k[1:], v)
