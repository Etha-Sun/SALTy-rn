#!/bin/bash
# usage: wrap_qcp.sh <outdir> : contract self-consistency unit (gen_wrappers.py) -> QCP goals -> coqc type-check of every goal file
# usage: wrap_qcp.sh <outdir> [<dir with the compiled NeonLib.vo, default <outdir>/../lib>]
# v1.4: the unit includes the library strategy file strategies/neon_array.strategies (zero-length undef tail), whose soundness proof is compiled here.
set -e
D=$(cd "$(dirname "$0")" && pwd)
L=$D/..
G=$D/../../../gen
OUT=$1
LIBDIR=$(cd "${2:-$OUT/../lib}" && pwd)
QC=$D/../../../tools/qcoqc.sh
QCPBIN=/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh
mkdir -p "$OUT/qcp" "$OUT/coq" "$OUT/strat" "$OUT/strat_out"
cp $L/strategies/neon_array_def.h $L/strategies/neon_array.strategies "$OUT/strat/"
cp $L/strategies/neon_array_strategy_proof.v "$OUT/strat_out/"
timeout 600 /srv/home/yuechunsun/tools/lean/.local/qcp/QCP-V2.1.4/linux-binary/StrategyCheck --arch=64 --endian=little --no-exec-info --input-file=$OUT/strat/neon_array.strategies --coq-output-dir=$OUT/strat_out --coq-logic-path=neon_array > "$OUT/strategy_check.log" 2>&1
(cd "$OUT/strat_out" && bash $QC -Q . neon_array -Q $LIBDIR NeonLib neon_array_strategy_goal.v && bash $QC -Q . neon_array -Q $LIBDIR NeonLib neon_array_strategy_proof.v)
python3 $G/gen_wrappers.py $L/neon_contracts.h "$OUT/wrap.c"
cp "$OUT/strat/neon_array.strategies" "$OUT/strat/neon_array_def.h" "$OUT/"
gcc -E -P -CC -nostdinc -I $L "$OUT/wrap.c" -o "$OUT/flat.c"
timeout 3000 $QCPBIN qcp --arch=64 --endian=little --no-float-finite-vc --no-exec-info \
  --input-file="$OUT/flat.c" --coq-output-dir="$OUT/qcp" --coq-logic-path=NeonWrap -slp "$OUT/strat" neon_array > "$OUT/qcp.log" 2>&1
tail -1 "$OUT/qcp.log"
ls "$OUT/qcp"
