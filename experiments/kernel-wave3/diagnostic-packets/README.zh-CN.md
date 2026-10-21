这里保存给 LLM 阅读的 WP 诊断材料，不是新的整核证明清单。

`../collect_goal.py` 按 raw report 中唯一的 goal ID 选目标，再用逻辑文件、行号、establishment/preservation 和命名合同筛选 `-wp-print` 的公式。源码窗口识别 `#line`。如果公式或源码定位不唯一，材料会明确标记；仍需核对命名性质，不能只凭行号认定对应。

暂未实现内存SSA名到C变量的完整双向映射、自动传递依赖图或反例C重放；当前由真实公式、源码窗口与模型片段辅助核对。

每份材料包含：

- `evidence.json`：实际 raw goal、工具输入 hash、运行参数和结果。
- `sequent.txt`、`source.json`：WP 真正使用的公式与对应源码窗口。
- `model-snippets.json`：选定模型定义、实际文件 hash，以及是否匹配运行模型锁。
- `execution-diagnostics.json`：原始运行中的 OOM、Failure、权限等反馈。属于整次运行，不能自动归因给所选目标。
- `collector.py`、`invocation.json`：生成器快照及精确调用。
- `analysis.json`：单独保存根因假设和下一项可证伪检查；不把 LLM 判断当作原始证据。

可从仓库根目录运行，输出目录必须是新的：

```sh
python3 experiments/kernel-wave3/collect_goal.py \
  --report RAW.json --log WP_PRINT.log --goal EXACT_GOAL_ID \
  --sources ANNOTATED_DIRECTORY --model-lock MODEL_LOCK.json \
  --model-file MODEL_SOURCE --symbol SYMBOL \
  --command COMMAND.json --status STATUS.json --out NEW_DIRECTORY
```

当前可用例子：`vcmul-entry-v3/` 和 `sqrt-join-left-v2/` 都是唯一 raw ID、唯一打印公式、一个逻辑源码窗口；选定模型文件 hash 与运行锁一致。更早的 `vcmul-entry/`、`vcmul-entry-v2/` 没有区分建立/保持，只能定位到两份候选公式，是保留的原型失败，不应当用作精确对应。

vcmul 的实际发现：旧 raw 中三个目标只有 `failed`，开启 `-wp-debug 1 -wp-print` 后，明确看到两个求解器都 `out of memory`。1GiB/30s 是资源失败；4GiB/60s 的后续运行仍未证成。不能据此前者宣称程序有反例，或后者宣称地址关系不可证明。`vcmul/replay_entry_debug_v2.py` 固定 annotated cwd，避免预处理行号解析随 cwd 变化；v1 的那次运行及其警告原样保留。

`../trace_smt.py` 可以在不修改导出 SMT 的情况下，以时间、内存和 trace 大小三重预算运行 Z3。实际 `vcmul-entry-v3/z3-trace01/` 在 4.496s 达到 128MiB trace 上限、收到 SIGXFSZ，没有 SMT 结论。截断日志包含 75,284 个 `[instance]`、316,676 个 `[new-match]` 事件；两个 trace ID 占绝大多数 new-match 行。这里只统计原始事件及 ID，不声称已经映射到某个 ACSL 量词。完整大 trace 保留于被排除的本机 `.build/diagnostic-traces/`，Git 中保留原 SMT、命令、hash、事件计数、首尾片段与限制说明。

工具方法来自 [WP 33 手册](https://www.frama-c.com/download/frama-c-wp-manual.pdf) 的生成目标、探针/反例和 session 章节，以及 [SMTscope 官方说明](https://github.com/viperproject/smt-scope) 的 Z3 trace 参数。我们实际跑了 Z3 trace，但尚未验证 SMTscope GUI 导入，也没有把 Why3 `--check-ce` 接到当前 C/WP 执行。现有实验仍用 `-wp-cache none`；增量缓存尚未准入。

定位模型缺口时，先制作小公式或反模型实验；定位不变量/合同缺失时，继续检查新增 cut、辅助函数本体及每个调用前提。局部绿色数量不能代替完整依赖链闭合。

新增的 `../symbol_view.ml` 是只读 WP hook，直接遍历选定 goal 的真实 `Term.Fun`，输出 `Lang.name_of_lfun`、参数个数和实际 external link。`../run_symbol_view.py` 在独立目录编译 hook，关闭 prover、重建目标并核对源码与模型锁，保存 JSON 与原始 JSONL。没有新增公理、定义、tactic 或 term rewrite；这些是生成目标的身份信息，不是新的证明结果。

实际例子 `sqrt-prefix-symbols03/` 读取了 180 处函数项，归并为 28 个签名；`repr_decode32` 的内部名和 link 相同，`fp_sqrt32` 的 link 则为 `sqrt_f32`。这解释了仅依据打印名编写策略会匹配失败。ACSL/generated 函数的最终 Why3 名可能继续被转换，工具只报告实际可读取的标识，不猜测完整 SMT 映射。对逻辑定义内部的函数、未选分支和 tactic 生成子目标也不声称完整覆盖。

同次还读取 `VC_Annot.deps` 与 assumption step 的实际依赖元数据，存于 `dependencies-actual.json`。它能列出局部结果依赖了哪些断言、合同或不变量，以及本次已生成的关联 goal ID。关联列表为空常意味着对应 body/property 没有被选择，不能解释成已经证明；这仍不是完整传递调用闭包。手工依赖审查继续保留。

可用 `collect_goal.py --symbol-view SYMBOL_VIEW_DIRECTORY` 将这些信息加入单目标材料；收集器要求 goal、源码与模型锁相符。运行例子：

```sh
python3 experiments/kernel-wave3/run_symbol_view.py \
  --command experiments/kernel-wave3/sqrt/diagnostics/prefix-preserve-v33/command.json \
  --goal bytes_extensions_acsl-bits_equivalent_loop_invariant_sqrt_last_prefix_preserved \
  --out NEW_DIRECTORY
```

`--functions`、`--properties` 可以限制只读诊断范围；匿名自动生成的 raw property 名未必是合法 ACSL selector，必要时使用 WP 的 `@requires` 等类别并按精确 raw ID 二次筛选。空目标集必须拒绝。

同一个SMT的两项后续启发式对照见 `vcmul/smt-modes01/`：关闭E-matching或限制实例数，均在30s输出timeout，无sat/unsat/unknown结论行。公式与全部断言未改；两个进程退出0也不表示证明成功。trace的 `k!648`、`k!662` 与导出 included_trans/separated_trans 的结束行及绑定参数一致，已记录为待核实来源假设，不据此删除模型定律。

实际新增诊断（2026-10-21 UTC）：

- `round-reencode-symbols01`：只选真实helper目标，1.357s读出5个actual Term.Fun与完整假设；原强nonNaN inverse仍未证。
- `round-magic-abs-symbols01`：显示剩余目标是`of_f32(L_unary_abs(vmagic))`而不是位掩码算术。按实际内部名展开`L_unary_abs`后，新私有magic接口及真实caller在同scope17/17，两次7秒左右；旧通用inverse不冒称已证。
- `round-full-frame-symbols01`：11.355s直接导出完整main某个assigns目标，发现目标仅为两个`included`的析取，而上下文带大量逐lane浮点事实和输入地址。正在单独检查sound删除无关假设后的策略，不据超时断言模型缺口。
- `round-reencode-smt01/02`：Z3 4.12.5中整数↔BV桥2.202s、纯BV→FP逆映射0.022s，混合公式默认10s timeout。最小QF式先solve-eqs再fpa2bv可0.245s unsat；原WP导出保留全部assert的同策略却unknown，删去102个外部assert的更强诊断仍timeout。因此未接入新prover/driver，也未将缩减公式结果回填WP raw。CVC5对直接`fp.to_ieee_bv`语法报parse error；这种诊断不能算SAT/UNSAT结论。

变换次序依据[Z3官方tactics说明](https://microsoft.github.io/z3guide/docs/strategies/summary/)，混合理论开销见[官方bitvector说明](https://microsoft.github.io/z3guide/docs/theories/Bitvectors/)。这些资料提供候选方法，实际任务结果以原始文件为准。

WP的raw ID应从实际导出读取，不宜按源label拼接：本环境默认filename截断60字符，名称碰撞后会追加序号。sqrt的`...dag_thirtyone_same_2`实际来自hi31，而非新增数学后件。精确symbol hook可避开仅凭源码行号/截断名称定位的歧义。
