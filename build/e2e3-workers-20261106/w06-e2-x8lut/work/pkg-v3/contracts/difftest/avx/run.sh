#!/bin/bash
# Differential test of contracts/AvxModel.v lane functions vs real x86 intrinsics (gcc, native AVX2). Exit 0 iff all identical.
# usage: bash run.sh <work dir> [results.txt]     (re-executes itself under the local Coq environment)
T="$(cd "$(dirname "$0")" && pwd)"
PKG="$(cd "$T/../../.." && pwd)"
OUT="$(mkdir -p "$1" && cd "$1" && pwd)"
RES="${2:-$OUT/results.txt}"
if [ -z "$QCP_COQ_FLAGS" ]; then
  exec /srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh bash "$T/run.sh" "$OUT" "$RES"
fi
set -e
ulimit -s unlimited   # printing 30k-element lists needs a deep stack
FNS="xor sub8 subs8 set1_8 srli64 srli32x2 ext8 pshufb128 pshufb256 ldw bytes w2 w4 bcast cast unpackhi xor_l256 xor_l128 sub8_l256 sub8_l128 subs8_l256 subs8_l128 set1_l srli64_l srli32_l"
mkdir -p "$OUT/AvxL" "$OUT/DT" "$OUT/gen"
cp "$PKG/contracts/AvxModel.v" "$PKG/contracts/AvxLists.v" "$OUT/AvxL/"
cp "$T/Defs.v" "$OUT/DT/"
python3 "$T/coqrun.py" "$OUT/model_compile.txt" "$OUT/AvxL/AvxModel.v" AvxL="$OUT/AvxL"
python3 "$T/coqrun.py" "$OUT/lists_compile.txt" "$OUT/AvxL/AvxLists.v" AvxL="$OUT/AvxL"
python3 "$T/coqrun.py" "$OUT/defs_out.txt" "$OUT/DT/Defs.v" AvxL="$OUT/AvxL" DT="$OUT/DT"
for f in $FNS; do
  printf '%s\n' \
    'From Coq Require Import String.' \
    'From DT Require Import Defs.' \
    'From Coq Require Import ZArith List.' \
    'Import ListNotations.' \
    'Open Scope Z_scope.' \
    'Set Printing Width 1000000.' \
    'Set Printing Depth 1000000000.' \
    "Compute \"@@$f\"%string." \
    "Compute run_$f." > "$OUT/gen/Run_$f.v"
  python3 "$T/coqrun.py" "$OUT/gen/out_$f.txt" "$OUT/gen/Run_$f.v" AvxL="$OUT/AvxL" DT="$OUT/DT" &
done
fail=0
for p in $(jobs -p); do wait $p || fail=1; done
[ $fail = 0 ] || { echo "Coq evaluation failed"; exit 3; }
: > "$OUT/coq_out.txt"
for f in $FNS; do cat "$OUT/gen/out_$f.txt" >> "$OUT/coq_out.txt"; done
python3 "$T/mk_model.py" "$OUT/coq_out.txt" "$OUT/model.txt"
gcc -O1 -mavx2 -msse4.1 -Wall -o "$OUT/hw" "$T/hw.c"
grep -q avx2 /proc/cpuinfo
"$OUT/hw" "$OUT/model.txt" > "$OUT/hw.txt"
set +e
python3 "$T/check.py" "$OUT/model.txt" "$OUT/hw.txt" "$RES"
exit $?
