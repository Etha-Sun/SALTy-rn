# source me: toolchain paths for the w32 worker
L=/srv/home/yuechunsun/tools/lean
W="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TOOLS=$L/research/sol-pipeline-comparison-20261030/tools
ZIG=$TOOLS/ziglang/zig
Q72=$TOOLS/qemu-riscv64-static
Q11=$TOOLS/qemu-11.1.3-dl/x/usr/bin/qemu-riscv64
QH72=$TOOLS/qemu-hexagon-static
QH11=$TOOLS/qemu-11.1.3-dl/x/usr/bin/qemu-hexagon
export ZIG_GLOBAL_CACHE_DIR=$W/.zigcache
export ZIG_LOCAL_CACHE_DIR=$W/.zigcache-l
RVVCC="$ZIG cc -target riscv64-linux-musl -mcpu=generic_rv64+m+a+f+d+c+v -O2 -ffp-contract=off -static"
HVXCC="$ZIG cc -target hexagon-linux-musl -mcpu=hexagonv67+hvxv66+hvx_length128b -O2 -static"
