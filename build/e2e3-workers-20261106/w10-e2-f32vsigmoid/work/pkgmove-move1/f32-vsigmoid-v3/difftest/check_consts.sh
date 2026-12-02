#!/bin/bash
# Compares the constant bit patterns in SigmoidLanes.v with the C literals compiled by gcc (x86) and zig/clang (riscv64 via qemu).
. /srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w10-e2-f32vsigmoid/work/target-gen/env.sh
cd $W/f32-vsigmoid-v3/difftest
gcc -O0 consts.c -o consts_x86 && ./consts_x86 > consts.x86.txt || exit 1
$ZIG cc -target riscv64-linux-musl -mcpu=baseline_rv64+v -O0 -static consts.c -o consts_rv || exit 1
$QRV -cpu rv64,v=true,vlen=128,vext_spec=v1.0 ./consts_rv > consts.rv.txt || exit 1
python3 - <<'PY'
import re
coq = {}
for line in open('../proof/bridge/Lanes/SigmoidLanes.v'):
    m = re.match(r'Definition (c_\w+)\s*:\s*fp32 := of32 (\d+)\.', line)
    if m: coq[m.group(1)] = int(m.group(2))
def load(f): return {l.split()[0]: int(l.split()[1]) for l in open(f)}
x, r = load('consts.x86.txt'), load('consts.rv.txt')
bad = [k for k in x if coq.get(k) != x[k] or r.get(k) != x[k]]
print('constants:', len(x), 'coq:', len(coq), 'mismatches:', bad)
raise SystemExit(1 if bad or len(coq) != len(x) else 0)
PY
