#!/usr/bin/env bash
# User rule (11-29): continue while Codex remaining >=15% (user 11-30); at used>=85% gracefully stop all e1 Codex units.
B=/srv/home/yuechunsun/tools/lean/build/e1-codex-20261111
while true; do
  u=$(python3 $B/codex_quota.py 2>/dev/null | tail -1 | python3 -c 'import sys,json;print(int(json.load(sys.stdin)["used_percent"]))' 2>/dev/null)
  if [ -n "$u" ] && [ "$u" -ge 85 ]; then
    date -u +"%FT%TZ used=$u stopping" >> $B/QUOTA-GUARD.log
    systemctl --user list-units --no-legend 'e1resume-*' 'e1launch-*' | awk '{print $1}' | xargs -r systemctl --user stop
    exit 0
  fi
  sleep 300
done
