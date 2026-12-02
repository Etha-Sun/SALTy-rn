#!/usr/bin/env bash
# wait until all given rc files exist, or any of c03/clib codex scope ends, or 4h
D=/srv/home/yuechunsun/tools/lean/build/newserver-check-20261129
end=$((SECONDS+14400))
while [ $SECONDS -lt $end ]; do
  ok=1; for k in "$@"; do [ -f $D/$k.rc ] || ok=0; done
  g=$(systemctl --user list-units --plain --no-legend 'e1c-*' | grep -c '^e1c-')
  [ $ok = 1 ] && { echo "rc-files done: $*"; exit 0; }
  :
  sleep 120
done; echo timeout
