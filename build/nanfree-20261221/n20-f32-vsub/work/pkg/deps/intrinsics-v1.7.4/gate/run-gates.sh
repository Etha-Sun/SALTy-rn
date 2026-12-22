#!/bin/bash
# usage: run-gates.sh <package dir> <EMPTY run root> [repo root]
# Full library gate of intrinsics-v1.7.0: assembles the gate workspaces from the package (gate/mkws.sh) and runs, in parallel,
#   x86     : ws/x86ws/lib/x86/check.py            (x86 register/memory intrinsics, cross-check of the approved packages)
#   common  : ws/x86ws/lib/common/check.py         (v1.6.x common gate, unchanged; pins the system libm)
#   common170: ws/x86ws/lib/common/check_v170.py   (v1.7.0 additions: unaligned_load_u64, memcpy)
#   common171: ws/x86ws/lib/common/check_v171.py   (v1.7.1 addition: qcp_conv_u64_s64)
#   rvvhvx  : ws/rvvws/lib/check.py                (RVV VLEN 128/256/512 + HVX v67/v73)
# Every gate needs an EMPTY run dir; nothing is read from earlier outputs.  Exit code 0 iff all four exit with 0.
# Each command line is also recorded in <run root>/commands.txt and in the status.json of the respective gate.
set -u
PKG=$(readlink -f "$1"); RUN=$(readlink -f "$2"); REPO=${3:-/srv/home/yuechunsun/tools/lean}
if [ -e "$RUN" ] && [ -n "$(ls -A "$RUN" 2>/dev/null)" ]; then echo "run root must be empty: $RUN"; exit 2; fi
mkdir -p "$RUN/logs"
"$PKG/gate/mkws.sh" "$PKG" "$RUN/ws" > "$RUN/logs/mkws.log" 2>&1 || { echo "mkws failed"; exit 2; }
WS="$RUN/ws"
{
echo "python3 $WS/x86ws/lib/x86/check.py --jobs 32 --run-dir $RUN/x86"
echo "python3 $WS/x86ws/lib/common/check.py --jobs 32 --repo-root $REPO --run-dir $RUN/common"
echo "python3 $WS/x86ws/lib/common/check_v170.py --jobs 32 --repo-root $REPO --run-dir $RUN/common170"
echo "python3 $WS/x86ws/lib/common/check_v171.py --jobs 32 --repo-root $REPO --run-dir $RUN/common171"
echo "python3 $WS/rvvws/lib/check.py --jobs 32 --run-dir $RUN/rvvhvx"
} > "$RUN/commands.txt"
python3 "$WS/x86ws/lib/x86/check.py" --jobs 32 --run-dir "$RUN/x86" > "$RUN/logs/x86.log" 2>&1 & P1=$!
python3 "$WS/x86ws/lib/common/check.py" --jobs 32 --repo-root "$REPO" --run-dir "$RUN/common" > "$RUN/logs/common.log" 2>&1 & P2=$!
python3 "$WS/x86ws/lib/common/check_v170.py" --jobs 32 --repo-root "$REPO" --run-dir "$RUN/common170" > "$RUN/logs/common170.log" 2>&1 & P3=$!
python3 "$WS/x86ws/lib/common/check_v171.py" --jobs 32 --repo-root "$REPO" --run-dir "$RUN/common171" > "$RUN/logs/common171.log" 2>&1 & P5=$!
python3 "$WS/rvvws/lib/check.py" --jobs 32 --run-dir "$RUN/rvvhvx" > "$RUN/logs/rvvhvx.log" 2>&1 & P4=$!
wait $P1; R1=$?
wait $P2; R2=$?
wait $P3; R3=$?
wait $P4; R4=$?
wait $P5; R5=$?
echo "x86=$R1 common=$R2 common170=$R3 common171=$R5 rvvhvx=$R4" | tee "$RUN/rc.txt"
[ "$R1" = 0 ] && [ "$R2" = 0 ] && [ "$R3" = 0 ] && [ "$R4" = 0 ] && [ "$R5" = 0 ]
