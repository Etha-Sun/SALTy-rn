#!/usr/bin/env bash
# wake when <=2 of c19..c34 running, or GEMM supervisor service ended, or Codex used >=48%, or 3h passed
B=/srv/home/yuechunsun/tools/lean/build/e1-codex-20261111
end=$((SECONDS+10800))
while [ $SECONDS -lt $end ]; do
  n=$(systemctl --user list-units --plain --no-legend 'e1c-c*' | grep -o '^e1c-c[23][0-9]-[^ ]*' | wc -l)
  g=$(systemctl --user is-active e1sup-c03-gemm-msg46-128 2>/dev/null)
  q=$(python3 $B/codex_quota.py | python3 -c "import json,sys;print(int(json.load(sys.stdin)['used_percent']))")
  if [ "$n" -le 2 ] || [ "$g" != active ] || [ "$q" -ge 48 ]; then echo "batch-running=$n gemm=$g quota=$q"; exit 0; fi
  sleep 120
done
echo "timeout batch-running=$n gemm=$g quota=$q"
