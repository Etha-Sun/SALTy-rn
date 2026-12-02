# W41 报告（第十三轮）：规则工具 v1.23.10（R58 修正，w36 T18）

**结论：完成。** R58 在 HVX 流程下的 `MACRO` 拒绝已修复，真实原因和 w36 的猜测不同（见下）。R58 现在接受 `do`、花括号、`while (C);` 都是主文件普通文本的 do-while，不管循环体里有多少宏；宏展开产生的 `do { S } while (0)`（例如 `XNN_UNREACHABLE`）原样保留；宏展开产生的其他 do-while 仍以 `MACRO` 拒绝。缺省（不加 `--do-while-normalise`）输出与 v1.23.9 逐字节相同。按要求没有合并，等你审后合并。

基线：仓库现在的 `tools/rvv_ptr_lower/` 已是 v1.23.9（`rvv_ptr_lower.py` sha256 `33da0926…`，你已合并并更新了 `acceptance-pins.json`）；本轮 diff 针对它，`acceptance-pins.json` 我没有动（与仓库一致），合并后请把其中 `rvv_ptr_lower.py`、`rule_tests_v122.py` 的 sha256 更新为下面的值。

**交付：** `work/rvv_ptr_lower/`、`work/tool-v1.23.10.diff`（相对仓库当前 `tools/rvv_ptr_lower/`，已验证 `patch -p1` 应用后与工作副本逐文件相同，改动 3 个文件）、`REPORT.md`。

**sha256**
- `rvv_ptr_lower.py`：`3d7bff1571b1f8bd6f0c09b9a4ba752b0e333e9ce48dda85ab977a6b3d3ce656`
- `rule_tests_v122.py`：`4369aaeeec36dcc24d075d755b5b1e400b0566e477a2be9201347d8157f76be1`
- `README.zh-CN.md`：`8e2699a3430b16856836d4713b644182e8a24ab7bd055d7ca7430a29753d7e84`
- `tool-v1.23.10.diff`：`4bdc6fbc825f60952fe790cd58cc6e85781c20c7404af8faf32bfb25403f01bd`

## 真实原因

被拒绝的不是第 40 行的循环，而是同一函数里另一个 `DoStmt`：第 160 行的 `XNN_UNREACHABLE;`，它在 `common.h:214` 展开成 `do { __builtin_unreachable(); } while (0)`。证据（`scripts/dbg_r58.py` 包装 `Lowerer.span`）：失败的是 `span("do-while statement")`，节点范围的两个端点都是 `spellingLoc = common.h:214/216`、`expansionLoc = 主文件第 160 行 col 11 tokLen 15（XNN_UNREACHABLE）`。R58 的 `visit` 对所有 `DoStmt` 一视同仁；它用的 `Lowerer(text, main_file)` 不带 HVX 配置（`low.hvx` 为假），`span` 走"端点必须是主文件普通位置"的分支，于是整个文件以 `MACRO: do-while statement needing rewrite is inside a macro expansion or another file` 拒绝。

所以：`edge()`/`span()` 的 hvx 分支没有被用到（`edge` 里没有失败），w36 的"体内宏把端点拖进展开"的猜测不成立——体内的 `XNN_FALLTHROUGH`/`XNN_UNPREDICTABLE`/`assert` 不产生 `DoStmt`。这也解释了为什么 `--isa x86 --preprocessed` 流程不受影响（宏已被展开成普通文本，R58 看到的是主文件里的 `do { __builtin_unreachable(); } while (0)`，由 R39 处理）。同一原因还挡住了另外 4 个 RVV 目标（见"回归"）。

## 修改（`rvv_ptr_lower.py`，一处）

在 `r58` 的 `handle` 开头：如果该 `DoStmt` 的 `do` 起点或 `)` 终点不是主文件普通文本（`low.plain` 为假），且条件脱糖后是整数字面量 `0`（复用 R39 已有的 `_zero_literal`，去括号和隐式转换），则直接返回，不改写，不记事件，`visit` 继续访问子节点。否则走原有逻辑，宏展开产生的循环仍在 `low.span` 以 `MACRO` 拒绝。版本串 `1.23.10`。README 末尾增加 `## v1.23.10` 一节（含真实原因、规则行、与 w36 补丁的比较）。

**语义依据：** C11 6.8.5.2，`do S while (0)` 的循环体恰好执行一次，条件求值为假，没有回边（`continue` 只是跳到条件求值后退出）。R58 存在的理由是 QCP 在带回边的 do-while 的第二遍符号执行里崩溃；这种一次性循环没有回边，不改写不引入任何语义变化。w36 的证据（`manual-rewrites/01-do-while.md`）：只改写第 40 行的循环、保留 `XNN_UNREACHABLE` 的包装后，QCP 整核 `Successfully finished symbolic execution`。

**需要你确认的一点：** 你要求"宏展开产生的循环仍然拒绝"，我保留了这一点，但对 `while (0)` 做了例外，因为目标里的 `XNN_UNREACHABLE` 本身就是宏展开的 do-while，不留这个例外就无法同时满足"接受目标"和"拒绝宏循环"。例外只限条件为字面量 0；若你希望所有宏产物都拒绝，则目标上只能走 R39 之外的新规则（例如展开 `XNN_UNREACHABLE`），我不建议。

R39 先于 R58：普通文本或函数式宏包装的 `do { S } while (0)` 由 R39 改成 `{ S }`（体内有 break/continue 则 R39 拒绝），所以到 R58 的"宏产生的 while (0)"只剩 R39 没展开的情形（如对象式宏 `XNN_UNREACHABLE`）。

## 与 w36 人工补丁（`01-do-while.patch`）的比较（`scripts/r58_vs_patch.py`、`r58_modcomment.py`，输出 `probe/r58hvx/`）

对冻结目标 `x64-transposec-16x16-reuse-switch-hvx.c`（`--isa hvx --lp64-view --hvx-typed-uvector --do-while-normalise`）：rc=0，131 条改写（不加 R58 为 128）。R58 相对不加 R58 的输出恰好引入两处改动：`do {` → `while (1) {`；`} while (block_width != 0);` → `if (!(block_width != 0)) break;  /* R58: moved from the do-while condition */` 加 `}`。

- `01-do-while.patch` 应用到不加 R58 的工具输出上，得到的文件与 w36 的 `patched.lowered.c` **逐字节相同**（sha256 `32f9848b…c1056`）。
- 工具 R58 输出与它**不是逐字节相同**（`1a451677…d339d`）：唯一差别是工具在 `break;` 之后带了 R58 文档规定的尾注释 `/* R58: moved from the do-while condition */`；去掉该注释和行尾空白后两者完全相同（`r58_modcomment.py`：True）。代码记号序列相同。注释不改变被证程序。

## 验收

1. **夹具：** `python3 -I scripts/run_shards.py v10`（4 片并行）：179+178+178+178 = **713/713**（上轮 702，新增 11 个；`logs/tests-v10-*.log`）。新增：
   - 正例（4，hvx/x86/neon/rvv）：体内有宏包装的 `do { __builtin_unreachable(); } while (0)`、函数式宏、属性宏、`assert`；只有主文件普通文本的循环被改写，`UNREACHABLE` 的 `#define` 与使用保持原样，宿主 gcc 执行一致。
   - 缺省不加开关（hvx）：无 R58 事件，两个循环都在。
   - 对象式宏产生的 `do { n = n * 2 + 1; } while (0)` 原样保留，旁边的普通 do-while 被改写（hvx 与 x86 各 1）。
   - 负例（4，`reject:MACRO`）：函数式宏 `LOOP(c)` 的 `c` 为 `n > 0`（hvx）、`while (1)`（hvx）、`while (1 - 1)`（hvx，不是字面量）、对象式宏条件 `n > 0`（x86）。原有负例"the loop comes from a macro"保留。
2. **缺省字节回归：** 对仓库 v1.23.9（`orig_tool`）：180 个已记录输入 **180/180 逐字节相同**（其中 29 个两版同样拒绝）。
3. **每个已有 opt-in 开关的回归**（`scripts/regress_all_flags.py regress-v10`，两个工具都带同样的开关；`--both-flags` 是本轮给 `regress.py` 加的选项）：`--alpha-rename-shadowed`、`--brace-case-body`、`--drop-vector-self-assign`、`--drop-always-inline`、`--drop-fallthrough-attr`、`--local-aligned-sidefile`、`--unsigned-intptr-arith`、`--u64-conv-provider`、`--trust-intrinsic-vocabulary`、`--lp64-view`、`--hvx-typed-uvector` 各单独一次，以及全部开关一起一次：**每次 180/180 逐字节相同**。说明：`--lp64-view`、`--hvx-typed-uvector` 和"全部开关"这三次里 170 多个非 hvx 输入两版都在开关检查处拒绝，对它们是空检查；另外对 10 个 hvx 输入单独做了 `--lp64-view --hvx-typed-uvector`（`regress-v10/hvx-triple-nodw`）：**10/10 相同**。
4. **`--do-while-normalise`：180 个里 6 个不同，全部是预期的行为变化**（旧版以 `MACRO` 拒绝，新版接受）：
   - 4 个 RVV 目标新接受：`w05/rvv/x32transpose`（输出与缺省输出相同，它的 do-while 都是宏产物，原样保留）、`w36 …/x16-transposec-vlx4-rvv`、`x64-transposec-vlx4-rvv`、`x8-transposec-vlx4-rvv`（相对缺省输出只有 R58 的两处改动，其余文件相同）。这说明 w36 的 RVV 目标也被同一问题挡着；
   - 2 个 HVX 输入只带 `--do-while-normalise`（没带 `--hvx-typed-uvector`）时 R58 已通过，改在第 44 行以 `VECEXPR` 拒绝（旧版是 `MACRO`）；加全 hvx 开关组合（`--do-while-normalise --lp64-view --hvx-typed-uvector`，`regress-v10/hvx-triple`）后 10 个 hvx 输入 8 个相同、2 个（`x64-transposec-16x16-reuse-switch-hvx`、`targets-draft/x16-transposec-64x64-reuse-switch-hvx`）从拒绝变成接受，相对不加 `--do-while-normalise` 的输出只多 R58 的两处改动，`qcp_hvx_ptr_ops*.h` 不变（`scripts/inspect_dw.py`、`inspect_hvx_triple.py`）。
5. **变异：** 新增 4 个（`scripts/mutants.py` 序号 98–101）：所有宏产物 do-while 都跳过 → 被抓（`while (1)` 负例）；任意整数字面量条件的宏产物都跳过 → 被抓；跳过逻辑从不生效（回到旧行为）→ 被抓（正例 6 个失败）；普通文本的字面量 0 do-while 也跳过 → **存活，是等价变异**：普通文本的 `do { } while (0)` 到不了 R58（`scripts/plain0_probe.py`：x86/hvx、带不带 `--preprocessed`，无 break 的由 R39 改成块，有 break 的由 R39 以 `R39` 拒绝），所以"宏产物"这个判断在实际流程里是冗余的，保留它只是让规则本身自洽。原有 5 个 R58 变异重跑仍全部被抓。累计 104 个变异（其余 99 个代码未变，未重跑）。过程中的改动：最初的两个"函数式宏包装"夹具里 R39 先把它们展开了，到不了 R58，已改成对象式宏；宏体内的 `n++`、带 `break` 的包装会先被 R16/R39 拒绝，已避开。

## 其他

- 过程中发现 R58 重复定义了 `_zero_literal`（后定义覆盖 R39 用的前一个），已删掉自己写的那个，复用原有的。
- 使用方：目标仍需 `--do-while-normalise`；该开关新增的接受面（宏产物 `while (0)` 不再使整个文件被拒）只影响此前被 `MACRO` 拒绝的输入，输出形式与 R58 文档一致。w36 的人工改写补丁（`01-do-while.patch`）此后可由工具输出替代，QCP 崩溃证据保留在 w36 的 `manual-rewrites/01-do-while.md`；`check.py` 里把原来的"工具输出 + 补丁"换成带 `--do-while-normalise` 的工具输出即可（被证程序多一条 `/* R58: … */` 注释）。
- 没有用 `--update*`，没有改仓库其他文件，没有 git 提交，后台任务都在本轮内跑完（无遗留进程）。
