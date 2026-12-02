#!/usr/bin/env bash
# Launch or resume one Codex (sol) E1 worker.  Usage: launch-codex.sh <worker-dir> [--resume <thread-id> --message-file <f>] [--effort low|medium|high]
set -euo pipefail
export PATH=/home/yuechunsun/.nvm/versions/node/v24.15.0/bin:$PATH
ROOT=$(cd "$(dirname "$0")" && pwd)
W=$(cd "$1" && pwd); shift
RESUME=""; MSG="$W/BRIEF.md"; EFF="${EFFORT:-medium}"
while [ $# -gt 0 ]; do case "$1" in
  --resume) RESUME="$2"; shift 2;; --message-file) MSG="$(cd "$(dirname "$2")" && pwd)/$(basename "$2")"; shift 2;;
  --effort) EFF="$2"; shift 2;; *) echo "bad arg $1" >&2; exit 2;; esac; done
if [ -n "$RESUME" ] && [ "${E1_AUTH:-api}" != sub ] && [ "${E1_TIER:-flex}" = flex ]; then
  f=$(ls ~/.codex/sessions/2026/*/*/rollout-*"$RESUME".jsonl 2>/dev/null | head -1 || true)
  if [ -n "$f" ] && grep -q '"service_tier":"default"' "$f" && ! grep -q '"service_tier":"flex"' "$f"; then
    echo "REFUSE: thread $RESUME runs at default (standard-price) tier; start a fresh flex thread instead" >&2; exit 3; fi
fi
n=$(find "$W/runs" -mindepth 1 -maxdepth 1 -name "run*" 2>/dev/null | wc -l || true)
RUN=$(printf '%s/runs/run%02d' "$W" $((n+1))); mkdir -p "$RUN" "$W/work"
PROMPT="请先完整读取并遵守这条消息：$MSG（它引用的 ../E1-COMMON.zh-CN.md 也必须读）。你的工作目录是 $W/work。"
python3 -I - "$RUN/meta.json" "$(basename "$W")" "$EFF" "$RESUME" "$MSG" <<'PY'
import json,sys,time,hashlib
o,n,e,r,m=sys.argv[1:]; json.dump({'worker':n,'model':'gpt-6.1-sol','effort':e,'resume':r or None,'prompt_file':m,
 'prompt_sha256':hashlib.sha256(open(m,'rb').read()).hexdigest(),'auth':__import__('os').environ.get('E1_AUTH','api'),'started_utc':time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime())},open(o,'w'),indent=1)
PY
if [ "${E1_AUTH:-api}" = sub ]; then export CODEX_HOME=$HOME/.codex-sub; TIER=(); else TIER=(-c service_tier="${E1_TIER:-flex}"); fi
COMMON=(-m gpt-6.1-sol -c model_reasoning_effort="$EFF" "${TIER[@]}" --sandbox workspace-write --skip-git-repo-check --json -o "$RUN/last.txt")
unit="e1c-$(basename "$W")-$(basename "$RUN")"
set +e
if [ -n "$RESUME" ]; then
  systemd-run --user --scope --slice=vekto.slice -p MemoryMax=256G --unit="$unit" codex exec "${COMMON[@]}" -C "$W/work" resume "$RESUME" "$PROMPT" > "$RUN/events.jsonl" 2> "$RUN/stderr.log"
else
  systemd-run --user --scope --slice=vekto.slice -p MemoryMax=256G --unit="$unit" codex exec "${COMMON[@]}" -C "$W/work" "$PROMPT" > "$RUN/events.jsonl" 2> "$RUN/stderr.log"
fi
rc=$?
python3 -I - "$RUN/meta.json" "$rc" <<'PY'
import json,sys,time
p,rc=sys.argv[1:]; m=json.load(open(p)); m['exit_code']=int(rc); m['ended_utc']=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()); json.dump(m,open(p,'w'),indent=1)
PY
