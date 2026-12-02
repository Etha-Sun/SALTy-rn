#!/usr/bin/env bash
# usage: nsv-resume.sh <worker-dir-name> <message-file> [effort]   (resume latest thread, subscription auth)
B=/srv/home/yuechunsun/tools/lean/build/e1-codex-20261111
n=$1; msg=$2; eff=${3:-medium}
t=$(grep -h -o '"thread_id":"[^"]*"' $B/$n/runs/run*/events.jsonl | tail -1 | cut -d'"' -f4)
export PATH=$HOME/.local/bin:$HOME/.local/opt/node/bin:$PATH E1_AUTH=sub EFFORT=$eff
exec bash $B/launch-codex.sh $B/$n --resume "$t" --message-file "$msg" --effort $eff
