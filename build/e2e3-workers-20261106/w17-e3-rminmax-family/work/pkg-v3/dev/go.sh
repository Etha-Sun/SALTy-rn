#!/usr/bin/env bash
# usage: dev/go.sh <kernel> <run-number> [--update]   (regenerates the ledger, then runs the package check in an empty run dir)
W=/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w17-e3-rminmax-family/work/pkg-v3
cd "$W"
python3 dev/mkledger.py "$1" || exit 1
R="$W/scratch/run/$1-$2"
rm -rf "$R"
timeout 7200 /srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh python3 "$W/pkgs/$1/proof/check.py" --jobs 32 --run-dir "$R" $3 > "$W/logs/check-$1-$2.log" 2>&1
echo "rc=$?" >> "$W/logs/check-$1-$2.log"
