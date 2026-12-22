#!/usr/bin/env python3
"""writes pool.v: a deterministic pool of binary32 bit patterns for the finite check of W14's key-based rvv_fmax against the library's rv_fmax
(special values, neighbours of every exponent boundary, +-0/denormal edges, NaN payload variants, random).  usage: gen_pool.py <out.v>"""
import random, sys
r = random.Random(20261110)
pool = [0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x7fc00000, 0xffc00000, 0x7f800001, 0xff800001,
        0x7fa00000, 0x7fffffff, 0xffffffff, 0x00000001, 0x80000001, 0x007fffff, 0x807fffff, 0x00800000, 0x80800000, 0x7f7fffff, 0xff7fffff]
for e in list(range(0, 256, 2)) + [255, 127, 129]:
    for s in (0, 1):
        for m in (0, 1, 0x7fffff):
            pool.append((s << 31) | (e << 23) | m)
for _ in range(300):
    pool.append(r.getrandbits(32))
pool = sorted(set(pool))
open(sys.argv[1], 'w').write('From Coq Require Import ZArith List.\nImport ListNotations.\nLocal Open Scope Z_scope.\n'
                             'Definition xc_pool : list Z := [' + '; '.join(map(str, pool)) + '].\n')
print(len(pool))
