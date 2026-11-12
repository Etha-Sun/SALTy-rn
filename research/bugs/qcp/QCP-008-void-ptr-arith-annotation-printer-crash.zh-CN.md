# QCP-008：注解里对 `void*` 做指针算术时，VC 打印器报 `unsupported sizeof type 0` 并退出

> 下文路径以 `W=build/e2e3-workers-20261106` 为前缀。这一条不在本次整理的原始任务清单里，是查阅 W26 报告时发现的。

- **版本：** QCP 2.1.4。
- **类别：** **崩溃**（fatal error，非段错误）。

## 现象

注解中对 `void*` 指针写偏移（如 `a0 + k`，`a0` 为 `void*`）时，QCP 报：

```
fatal error: unsupported sizeof type 0 at /opt/atlassian/pipelines/agent/build/SymExec/CoqPrint/CoqSacEntailmentPrinter.c 1121104:31
```

这条报错来自 VC 打印器（`CoqSacEntailmentPrinter.c`）。

## 触发条件 / 最小复现

- `$W/w26-e3-transposec/work/scratch/d1/toy3.c`（另有 `toy3b.c`、`toy3_body.c`），日志 `scratch/d1/otoy3/qcp.log` 第 46 行。
- `scratch/d1/r3.out` 第 2 行是同一个报错。
- 诊断单元 `scratch/d1/u10b.c` 第 73 行的注释说明了改写原因。

GNU C 对 `void*` 的算术按 1 字节计算；ISO C 不允许对 `void*` 做算术。注解里应该采用哪种语义，QCP 文档里没有说明（证据未找到）。不论哪种，打印器直接退出都不是合理的行为。

## 影响

崩溃，阻塞 VC 生成，没有误报风险。

## 绕法

用幽灵字节地址代替 `void*` 偏移：引入 With 变量 `A`，在 Require 里写 `a0 == A`，偏移写成整数运算。不需要规则工具。

## 发现者

W26（x32-transposec）：`$W/w26-e3-transposec/work/REPORT.md` 第 113 行（“QCP 行为”第 5 条）。

## 状态

已绕开。**未向 QCP 作者报告。**
