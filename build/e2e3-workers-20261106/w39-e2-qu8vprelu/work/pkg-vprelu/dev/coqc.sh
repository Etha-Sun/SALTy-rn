#!/usr/bin/env bash
# usage: coqc.sh [-Q dir ns]... file.v   (QCP coq flags, finite memory limit; callers add `timeout`)
exec prlimit --as=34359738368 /srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh python3 -I ${VEKTO_W:?}/dev/coqc_wrap.py "$@"
