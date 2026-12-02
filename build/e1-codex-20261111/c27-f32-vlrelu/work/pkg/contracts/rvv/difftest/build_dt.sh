#!/bin/bash
# usage: build_dt.sh <outdir>   (generates rvv_dt.c and builds the RISC-V binary)
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"
. "$HERE/../../../tools/env.sh"
mkdir -p "$1"
python3 -I "$HERE/gen_difftest.py" c "$1"
$RVVCC "$1/rvv_dt.c" -o "$1/rvv_dt"
