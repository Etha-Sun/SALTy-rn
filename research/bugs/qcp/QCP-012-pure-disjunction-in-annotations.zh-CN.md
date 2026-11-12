# QCP-012：注解里的纯析取（`||`）处理不完整：Assert/Inv 中报“every entailment post branch inconsistent”，Require 中只取第一支

> 下文路径以 `W=build/e2e3-workers-20261106` 为前缀。本条合并了几个 worker 关于 `||` 的观察。它们是否同一个原因，**没有验证**。

- **版本：** QCP 2.1.4。
- **类别：** **完备性/可用性**（正确的注解无法通过）。目前没有发现可靠性问题。

## 现象

1. **Assert/Inv 中的纯 `||`（W26）：** 例如 `BW == 1 || 4*BH <= OS`。QCP 把它展开成多个分支，然后报：
   ```
   fatal error: Symbolic execution failed: every entailment post branch at line 168 became inconsistent after solving. The annotation or postcondition has no branch compatible with the current symbolic state.
   ```
   日志：`$W/w26-e3-transposec/work/scratch/d1/ot_r1/qcp.log` 第 51 行（输入 `scratch/d1/t_r1.c`）、`scratch/d1/o9a/qcp.log` 第 51 行（输入 `u9a.c`）、`scratch/real/osse_nm/qcp.log` 第 53 行。**说明：** 这几份日志能证明报错存在；“原因是 `||`”是 W26 自己的归因，本次整理没有逐个核对这些输入。
2. **Require 中的析取只取第一支（W26 G-T6）：** 合同 Require 写成 `(F==1 && full(a3,T3)) || (F==0 && undef_full(a3))`，或者整个 Require 写成顶层 `||`，QCP 都只取第一个分支（`0 == 1`）（`$W/w26-e3-transposec/work/REPORT.md` 第 167 行）。对应的复现没有单独保存（证据未找到）。
3. **Require 中含 `||` 的纯断言之后，任何 `@pre` 都失败（W26）：** REPORT 第 110 行。复现：证据未找到。
4. **其他 worker 的相关记录**（`$W/PROOF-GUIDE.zh-CN.md` 第 107–109 行）：
   - 被调函数 Require 里有纯 `||` 时，调用点的 VC 不完整（W02）；
   - 一个 Assert 只能有一个析取；循环 Inv 里放析取会被拒绝（W06、W10）。
   
   W10 的一份日志 `$W/w10-e2-f32vsigmoid/work/scratch/xp2/op3/q.log` 报的是 `The number of now assertions and loop inv pre assertions does not match.`（`unit.c:240:24`）。这次探针（`mkop3.py`）在循环后加了一个按 batch 取值分情形的 Assert。这条报错是否就是“Inv 里的析取被拒”，本次整理没有确认。

## 影响

正确的规格或不变式写不进去，只能改写成等价形式，没有发现误报。

## 绕法

- 把析取包成 Coq 函数的等式，例如 `xt_strideok(BW,BH,OS) == 1`。这个函数机械可证与原析取等价；kernel 的 Require 仍保留原来的 `||`（W26 REPORT 第 182 行）。
- 用幽灵 With 变量代替 Require 里的析取（W26 REPORT 第 110 行）。
- 不需要规则工具。

## 发现者

W26（x32-transposec）：`$W/w26-e3-transposec/work/REPORT.md` 第 110、167、182、193 行。另有 W02、W06、W10 的记录，汇总在 PROOF-GUIDE。

## 状态

包内已有绕法；第 2、3 项没有保存的复现。**未向 QCP 作者报告。**
