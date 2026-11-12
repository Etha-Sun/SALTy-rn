#!/usr/bin/env bash
# Wait for Codex weekly reset, verify quota with a tiny probe, launch wave 1, then run the hard-stop guard.
cd "$(dirname "$0")"
export PATH=/home/yuechunsun/.nvm/versions/node/v24.15.0/bin:$PATH
T=$(date -u -d '2026-11-11 11:06:00' +%s); now=$(date +%s); [ $T -gt $now ] && sleep $((T-now))
for i in $(seq 1 24); do
  if (cd /tmp && timeout 180 codex exec -m gpt-6.1-sol -c model_reasoning_effort=low --skip-git-repo-check "Reply with exactly: OK" 2>&1 | grep -q "^OK"); then echo "probe ok $(date -u +%H:%M)"; break; fi
  echo "probe failed $(date -u +%H:%M)"; sleep 600
done
echo "$(date +%s)" > QUOTA_EPOCH
python3 codex_quota.py
for spec in "c01-qd8-qc4w-gemm medium" "c02-dwconv-minmax medium" "c03-gemm-igemm high" "c04-conv-hwc2chw high" "c05-maxpool high" "c07-argmaxpool high"; do
  set -- $spec; nohup ./launch-codex.sh $1 --effort $2 > $1/launch.out 2>&1 &
  echo "launched $1 ($2) $(date -u +%H:%M)"; sleep 20
done
# hard-stop guard: never let weekly usage pass ~50%
while true; do
  u=$(python3 codex_quota.py | python3 -c "import json,sys;d=json.load(sys.stdin);print(d['used_percent'] if d['file_mtime']>$(cat QUOTA_EPOCH) else -1)")
  if python3 -c "import sys;sys.exit(0 if float('$u')>=49 else 1)"; then
    echo "HARD STOP at used=$u $(date -u +%H:%M)" | tee HARD-STOP.txt
    for s in $(systemctl --user list-units 'e1c-*' --no-legend --plain | grep -o 'e1c-[^ ]*scope'); do systemctl --user stop $s; done
    break
  fi
  sleep 180
done
