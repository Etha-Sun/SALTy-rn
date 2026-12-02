# AvxModel.v differential test (evidence, not proof)

Method: `Defs.v` builds deterministic inputs (fixed-seed xorshift64 streams, boundary words, exhaustive byte
cases) and applies the named lane functions of `coq/AvxModel.v`; `Compute` prints (inputs, outputs) per case
(`model.txt`). `hw.c` reads the same cases, recomputes them with the real intrinsics (SSE4.1/AVX2) and prints
`hw.txt`; `check.py` compares per function (`results.txt`). Broadcast/cast/unpackhi are checked against the
contract shapes `[a0,a1,a0,a1]`, `[a0,a1]`, `[a1,b1]`.

Rerun: `bash difftest/run.sh` (from the avx2 dir or anywhere; exit 0 iff all identical; about 2-3 minutes).

Toolchain: gcc (Ubuntu 11.4.0-1ubuntu1~22.04.3) 11.4.0, `gcc -O1 -mavx2 -msse4.1 -Wall`; Coq 8.20.1.
