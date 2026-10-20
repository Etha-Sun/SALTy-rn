# round v6 完整依赖复验准备

此目录只读复用冻结的 `f16-round/round-main-handoff-v6`，没有修改该候选、普通C、
公开spec或模型。proof SHA为 `e0361b5baf5d97dda40a4158af7f0aaea6a22138fb59f1df0da810d6e64b354a`。
实际fresh零fuzz重建保留5609预处理tokens和原公开spec。模型为独立
`sqrt/model-native32-direct`，锁中3418实际文件逐项核对；不冒称原v6精确模型资格。

`callgraph-with-indirect-audit/review.json` 为显式化ghost C的诊断副本的Clang AST
调用图，仅供scope审查。equivalent可达79个有body函数，两个入口按原配置内联，
其余77个是最低可达scope。历史full另查两个未被调用的codec helper，因此推荐
完整scope为79函数：47个ghost helper、31个普通辅助本体、1个完整equivalent。
所有property均保留；不只选择main49个已成功目标。

```sh
python3 experiments/kernel-wave3/audit/round-closure/prepare.py --build HOST
python3 experiments/kernel-wave3/audit/round-closure/run.py --build HOST --name HOST-closure --scope closure --budget 1800 --par 128
python3 experiments/kernel-wave3/audit/round-closure/run.py --build HOST --name HOST-globals --scope globals --budget 300 --par 32
python3 experiments/kernel-wave3/audit/round-closure/run.py --build HOST --name HOST-controls --scope controls --budget 300 --par 16
```

`--scope main` 是完整equivalent，另有helpers/stores/最低reachable诊断。`--print-goals`
可导出完整公式；默认减少打印开销。受限执行环境可用外层bwrap并加
`--already-in-bwrap`。每goal最多30s/1024MiB，行政timeout杀整个process group。
runner前后核对源、完整冻结case、实际3418模型文件，保存argv/raw/unique goal IDs；
控制负例预期失败，不将它们当缺口。scope命令已用 `--prepare-only` 实际准备，
`diagnostics/round-v6-command-preflight` 明确checks_run=false；尚未执行新solver。

已知root独立证据仅main选中49、sep body3、join body9、global14、controls预期4/6。
这些局部数不能相加推出整核。历史原模型1500/1674中的174pending也不是当前快照
的新失败集合；历史main本身855项，尚需当前完整main/所有body的实际raw后才能
精确列当前pending。详见 `review.json` 和 `historical-debt.json`。

原公开equal目标借助 `unary_value` 的机器magic-add/sub及位拼接定义。这里不新增
数学round-to-nearest-even的定理承诺，但全部原native FP/bit连接仍必须证明。
原public contract明确有terminates true，完整scope保留其终止、loop variants、
RTE、frame和callpre。后端既有alignment/indirect-call RTE支持边界、inline statement
contract跳过情况仍应在实际日志中审查，不能称为覆盖所有C未定义行为。
