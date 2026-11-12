#!/usr/bin/env python3
# usage: check.py model.txt hw.txt results.txt   -- per-function comparison; exit 0 iff all identical
import sys
from collections import OrderedDict
m = open(sys.argv[1]).read().splitlines()
h = open(sys.argv[2]).read().splitlines()
names = OrderedDict()   # name -> [cases, bad, first mismatch]
if len(m) != len(h):
    print('line count differs: model %d hw %d' % (len(m), len(h)))
for a, b in zip(m, h):
    n = a.split()[0]
    r = names.setdefault(n, [0, 0, None])
    r[0] += 1
    if a != b:
        r[1] += 1
        if r[2] is None:
            r[2] = (a, b)
lines = []
ok = len(m) == len(h)
for n, (c, bad, first) in names.items():
    st = 'OK' if bad == 0 else 'BAD'
    lines.append('%-10s cases=%-6d mismatches=%-6d %s' % (n, c, bad, st))
    if bad:
        ok = False
        lines.append('   first model: ' + first[0])
        lines.append('   first hw   : ' + first[1])
lines.append('TOTAL cases=%d  %s' % (len(m), 'ALL OK' if ok else 'FAILED'))
open(sys.argv[3], 'w').write('\n'.join(lines) + '\n')
print('\n'.join(lines))
sys.exit(0 if ok else 1)
