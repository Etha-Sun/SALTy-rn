#!/bin/bash
# usage: run_chk.sh <chk dir (with NeonLib.vo)> <jobs>
# Compiles every Chk_<op>.v of the directory (parallel, each coqc limited to 3600 s and 32 GiB); writes <op>.log; rc 0 iff all succeed.
set -u
D=$(cd "$(dirname "$0")" && pwd)
C=$1
J=${2:-32}
Q=$D/../../../tools/qcoqc.sh
cd "$C"
one() {
  f=$1; b=${f%.v}
  if timeout 3600 prlimit --as=34359738368 bash "$2" -Q . NeonLib "$f" > "$b.log" 2>&1; then echo "OK $b"; else echo "FAIL $b"; fi
}
export -f one
ls Chk_*.v | xargs -P "$J" -I{} bash -c "one {} $Q" > chk_summary.txt
grep -c '^OK' chk_summary.txt | sed 's/^/ok: /'
grep '^FAIL' chk_summary.txt && exit 1
exit 0
