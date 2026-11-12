# QCP-007：函数中途的 `Assert` 漏列仍存活的局部变量时，QCP 段错误，而不是报告蕴含无法证明

> 下文路径以 `W=build/e2e3-workers-20261106` 为前缀。

- **版本：** QCP 2.1.4。
- **类别：** **崩溃**。按规范行为，这里应该报告“蕴含无法证明”或给出一条不可证的 VC，实际却是 SIGSEGV。

## 现象

`/*@ Assert ... */` 会替换整个内存状态。如果作用域里先前声明的局部变量（例如 NEON 向量结构体 `va01234567`、`vout01234567` 等）的资源没有写进 Assert，QCP 会在运行很长时间后段错误（rc=139）。按 W25 的观察，崩溃发生在离开作用域、丢弃局部变量的那一步蕴含处。QCP 不给出可读的错误。

## 触发条件 / 最小复现

没有缩到小例子。证据是 W25（qs8-vadd NEON）真实单元上的二分探针，都在 `$W/w25-e3-qs8vadd/work/scratch/q/` 下，每个目录有 `kernel.c` 和 `rc*.txt`：

| 目录 | 内容 | 结果 |
|---|---|---|
| `tail2`、`tail3`、`tail4` | 尾部单元，else 分支里有 Assert | 都是 rc=139（983–1626 s） |
| `full2` | 整核 | rc=139（8793 s） |
| `tail6`（`mktail6.py`） | tail4 的 else 分支只留 Assert 和 `batch = 0` | rc=139（1273 s） |
| `tail7`（`mktail7.py`） | 与 tail6 相同，只删掉那条 Assert | **rc=0**（497 s） |
| `tail5`（`mktail5.py`） | 去掉整个 else 分支 | rc=0 |
| `u3` | 在 Assert/Inv 里把其他局部变量逐字段写成 `undef_data_at(&(v.sN))`（`kernel.c` 中共 112 处） | **rc=0**（13775 s） |

`tail6` 和 `tail7` 只差一条 Assert，前者崩溃、后者通过。这条 Assert（见 `diff tail6/kernel.c tail7/kernel.c`）列出了堆资源和部分向量局部变量，没有列出全部存活的局部变量。“补全局部变量就能通过”的结论来自 `u3`。但 `u3` 与 `full2` 之间是否只差这些 `undef_data_at`，本次整理**没有逐行核对**。

W25 的 REPORT.md 里**没有**这条发现的文字记录。上面的归因（“漏列存活局部变量”）出自监督者的 memory 记录 `vekto-qcp-assert-locals-crash.md`，以及 W26 在 `manual-rewrites/01-02-bh-selfassign.md` 中的转述。W25 先后排除过的其他假设（do-while、栈大小、内存、strategy 上限）在 `scratch/q/` 里有对应的脚本（`runqcp_prog_stk*.sh`、`runqcp_mem.sh`、`runqcp_prog_lim*.sh`）。

## 影响

崩溃，并且要运行几十分钟到数小时之后才出现，代价很大。错误信息无法定位问题，容易被误判成 [QCP-006](QCP-006-do-while-inner-for-if-segfault.zh-CN.md) 一类的崩溃。

## 绕法

Assert/Inv 里写出每个存活局部变量的每个字段：有值的写 `store(...)`，没有值的写 `undef_data_at(&(x.sN))`。注意，`undef_data_at` 会弱化已知信息。`$W/PROOF-GUIDE.zh-CN.md` 第 108 行也记录了“Assert 必须列出所有局部变量（W10）”。不需要规则工具。

## 发现者

W25（qs8-vadd），工作目录 `$W/w25-e3-qs8vadd/work/scratch/q/`。文字记录见上（REPORT.md 中没有）。

## 状态

已知绕法；没有最小复现。**未向 QCP 作者报告。**
