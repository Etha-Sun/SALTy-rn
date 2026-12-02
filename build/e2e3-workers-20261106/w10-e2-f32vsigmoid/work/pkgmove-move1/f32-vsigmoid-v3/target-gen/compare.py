#!/usr/bin/env python3
"""compare.py A.bin B.bin  -> bit-exact except NaN~NaN; prints stats; exit 1 on mismatch."""
import numpy as np, sys
a = np.fromfile(sys.argv[1], dtype=np.uint32)
b = np.fromfile(sys.argv[2], dtype=np.uint32)
if a.size != b.size:
    print('SIZE MISMATCH', a.size, b.size); sys.exit(1)
fa, fb = a.view(np.float32), b.view(np.float32)
nan = np.isnan(fa) & np.isnan(fb)
eq = (a == b) | nan
bad = np.flatnonzero(~eq)
exact = int((a == b).sum()); nn = int((nan & (a != b)).sum())
print(f'n={a.size} bit-equal={exact} nan-vs-nan(bits differ)={nn} mismatch={bad.size}')
for i in bad[:10]:
    print('  idx', i, hex(a[i]), hex(b[i]), fa[i], fb[i])
sys.exit(1 if bad.size else 0)
