#!/usr/bin/env bash
# usage: nsv-launch.sh <worker-dir-name> [effort] [message-file]   (fresh thread, subscription auth)
B=/srv/home/yuechunsun/tools/lean/build/e1-codex-20261111
n=$1; eff=${2:-medium}; msg=${3:-}
export PATH=$HOME/.local/bin:$HOME/.local/opt/node/bin:$PATH E1_AUTH=sub EFFORT=$eff
if [ -n "$msg" ]; then exec bash $B/launch-codex.sh $B/$n --message-file $msg --effort $eff; else exec bash $B/launch-codex.sh $B/$n --effort $eff; fi
