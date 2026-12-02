#!/usr/bin/env python3
"""Deterministic input arrays for the lane-function differential tests.
pool.bin = A,B,M (L u32 each).  Lanes 0..1599: all pairs of the 40 special patterns (A=s_i, B=s_j);
lanes 1600..L-1: random pairs / values (half arbitrary bit patterns, half biased exponents).
M (mask / third operand) is random, with its first 320 lanes forced to sign-bit boundary values."""
import numpy as np, sys
L = 3200
rng = np.random.default_rng(20261108)
spec = [0x00000000,0x80000000,0x7F800000,0xFF800000,0x7FC00000,0xFFC00000,0x7F800001,0xFF800001,0x7FFFFFFF,0xFFFFFFFF,
        0x00000001,0x80000001,0x007FFFFF,0x807FFFFF,0x00800000,0x80800000,0x7F7FFFFF,0xFF7FFFFF,0x3F800000,0xBF800000,
        0x3F000000,0xBF000000,0x4B400000,0xCB400000,0x4B3FFFFF,0x3F7FFFFF,0x3F800001,0x40000000,0xC0000000,0x42B00000,
        0xC2B00000,0xC2AEAC4F,0xC2AEAC50,0x4B000000,0x00400000,0x34000000,0x33800000,0x7F000000,0x7E800000,0x1F800000]
assert len(spec) == 40
A = np.zeros(L, np.uint32); B = np.zeros(L, np.uint32); M = np.zeros(L, np.uint32)
k = 0
for i in range(40):
    for j in range(40):
        A[k] = spec[i]; B[k] = spec[j]; k += 1
def rnd(n):
    half = n // 2
    r1 = rng.integers(0, 2**32, half, dtype=np.uint64).astype(np.uint32)
    e = rng.integers(100, 160, n - half, dtype=np.uint64)
    s = rng.integers(0, 2, n - half, dtype=np.uint64)
    m = rng.integers(0, 2**23, n - half, dtype=np.uint64)
    r2 = ((s << np.uint64(31)) | (e << np.uint64(23)) | m).astype(np.uint32)
    r = np.concatenate([r1, r2]); rng.shuffle(r); return r
n = L - 1600
A[1600:] = rnd(n); B[1600:] = rnd(n)
M[:] = rng.integers(0, 2**32, L, dtype=np.uint64).astype(np.uint32)
M[:80] = 0x80000000; M[80:160] = 0x7FFFFFFF; M[160:240] = 0xFFFFFFFF; M[240:320] = 0
np.concatenate([A, B, M]).tofile(sys.argv[1])
print('L =', L)
