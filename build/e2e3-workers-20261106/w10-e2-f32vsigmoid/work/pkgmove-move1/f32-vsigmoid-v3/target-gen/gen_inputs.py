#!/usr/bin/env python3
"""Deterministic input sets for the sigmoid differential test (each file: 4096 float32 as raw bits)."""
import numpy as np, sys, os
out = sys.argv[1]
os.makedirs(out, exist_ok=True)
N = 4096
rng = np.random.default_rng(20261107)

def save(name, a):
    a = np.asarray(a, dtype=np.float32)
    assert a.size == N, (name, a.size)
    a.tofile(os.path.join(out, name + '.bin'))

def bits(u):
    return np.asarray(u, dtype=np.uint32).view(np.float32)

# 1. random bit patterns: every exponent, NaN, Inf, denormals, both signs
save('rand_bits', bits(rng.integers(0, 2**32, N, dtype=np.uint64).astype(np.uint32)))
# 2. uniform ranges
save('unif_20', rng.uniform(-20, 20, N))
save('unif_100', rng.uniform(-100, 100, N))
save('unif_small', rng.uniform(-1e-3, 1e-3, N))
# 3. log-uniform magnitude, random sign
mag = 10.0 ** rng.uniform(-45, 38, N)
save('loguni', mag * rng.choice([-1, 1], N))
# 4. neighbourhoods of the denorm cutoff 0x1.5D589Ep+6 and other thresholds, +/- few ulps
cut = np.float32(np.float64(0x15D589E) / 2**24 * 2**6 * 2**0)  # = 0x1.5D589Ep+6 (0x1.5D589E = 0x15D589E/2^24)
pts = []
for c in [cut, np.float32(17.328680), np.float32(88.0), np.float32(103.0), np.float32(104.0),
          np.float32(0.5), np.float32(1.0), np.float32(2.0), np.float32(1e-8), np.float32(87.0), np.float32(-cut)]:
    for s in (1, -1):
        v = np.float32(s) * np.float32(abs(c))
        u = v.view(np.uint32)
        for d in range(-24, 25):
            pts.append(np.uint32((int(u) + d) & 0xFFFFFFFF))
pts = bits(pts)
reps = int(np.ceil(N / pts.size))
save('thresholds', np.tile(pts, reps)[:N])
# 5. specials, repeated and shuffled
sp = bits([0x00000000, 0x80000000, 0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC00000, 0x7F800001, 0xFF800001,
           0x7FFFFFFF, 0xFFFFFFFF, 0x00000001, 0x80000001, 0x007FFFFF, 0x807FFFFF, 0x00800000, 0x80800000,
           0x7F7FFFFF, 0xFF7FFFFF, 0x3F800000, 0xBF800000, 0x3F000000, 0xBF000000, 0x42B00000, 0xC2B00000,
           0x42AEAC4F, 0xC2AEAC4F, 0x42AEAC50, 0xC2AEAC50])
sp = np.tile(sp, int(np.ceil(N / sp.size)))[:N].copy()
rng.shuffle(sp)
save('specials', sp)
# 6. mix of everything
mix = np.concatenate([rng.uniform(-30, 30, N // 4), mag[:N // 4] * rng.choice([-1, 1], N // 4),
                      bits(rng.integers(0, 2**32, N // 4, dtype=np.uint64).astype(np.uint32)), sp[:N // 4]])
save('mix', mix)
print('ok', sorted(os.listdir(out)))
