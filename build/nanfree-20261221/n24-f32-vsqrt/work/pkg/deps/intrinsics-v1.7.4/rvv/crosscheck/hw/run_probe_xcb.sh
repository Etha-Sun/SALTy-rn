#!/bin/bash
# worker B: builds xcb_probe.c and runs it on qemu-riscv64 7.2 and 11.1.3 (VLEN 128/256/512); output -> $1 (default work/logs/xcB-hw-probe.txt)
HERE="$(cd "$(dirname "$0")" && pwd)"
W="$HERE/../../../.."
. "$W/tools/env.sh"
OUT="${1:-$W/logs/xcB-hw-probe.txt}"
mkdir -p "$W/scratch/xcb"
$RVVCC "$HERE/xcb_probe.c" -o "$W/scratch/xcb/xcb_probe" || exit 1
: > "$OUT"
for v in 128 256 512; do
  echo "== qemu 7.2 VLEN $v" >> "$OUT"; $Q72 -cpu rv64,v=true,vlen=$v,vext_spec=v1.0 "$W/scratch/xcb/xcb_probe" >> "$OUT" || exit 1
  echo "== qemu 11.1.3 VLEN $v" >> "$OUT"; $Q11 -cpu rv64,v=true,vlen=$v,vext_spec=v1.0 "$W/scratch/xcb/xcb_probe" >> "$OUT" || exit 1
done
echo ok
